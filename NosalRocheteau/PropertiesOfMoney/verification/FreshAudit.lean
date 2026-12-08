import NREnvironment.Examples
import NREnvironment.Env
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF
import NRMoneyInEquilibrium.TakeItOrLeaveIt
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import NRMoneyInEquilibrium.SteadyState
import Mathlib.Analysis.SpecificLimits.Basic
import NRMoneyInEquilibrium.Example419
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Indivisible money with a currency shortage: the reservation rule

Nosal and Rocheteau (2011), Chapter 5 "Properties of Money", Section 5.1.1 "Currency Shortage",
eqs. (5.1)–(5.9), pp. 102–107.

Money is indivisible, a fraction `M < 1` of buyers holds one unit, and a matched buyer draws a
preference shock `ε ∼ F` with support in `ℝ₊`; his utility is `ε u(q)`. With a take-it-or-leave-it
offer he buys `q = c⁻¹(φ)` and trades iff `ε ≥ ε_R(φ) = φ / u∘c⁻¹(φ)`.

`F` is a probability measure `μ` on `ℝ` (the structure `ShockDist`: probability, `ε ≥ 0` a.s., a
finite mean `ε^e > 0`); its cdf is Mathlib's `ProbabilityTheory.cdf μ`. The book's
`∫_{x}^∞ (ε − x) dF(ε)` is the set integral over `Set.Ici x`, equal to `∫ (ε − x)⁺ dμ`
(`tailInt`).

Main results:
* (T5.1) `ε_R(φ)` is strictly increasing (`epsR_strictMonoOn`), continuous and tends to `0` at
  `0⁺`; a buyer trades iff `ε ≥ ε_R(φ)` (`surplus_nonneg_iff`).
* (5.6)–(5.7) (`ε = 1`): the unique `φ > 0` is `c(q̂(σ/(r+σ)))`, strictly increasing in `σ`,
  strictly decreasing in `r`, and the same for every money supply `M` (`existsUnique_eq57`,
  `phi57_strictMonoOn_sigma`, `phi57_strictAntiOn_r`, `isSS_indep_M`).
* (T5.3) (5.5) ⇔ (5.8) ⇔ (5.9), the last by the layer-cake formula
  `∫_x^∞ (ε − x) dF = ∫_x^∞ (1 − F)` (`eq55_iff_eq58`, `tailInt_eq_layercake`).
* (T5.4) (5.9) has a unique root `ε_R > 0` (`existsUnique_eq58`), strictly increasing in `σ` and
  strictly decreasing in `r`; the right side of (5.9) falls from `σ ε^e` to `0`
  (`tailInt_zero`, `tendsto_tailInt_atTop`). Then `φ` solves (5.5) iff `ε_R(φ) = ε_R`, `φ` is
  unique and has the same comparative statics.
* (T5.5) The planner trades in every match with `ε > 0` (`ε_R* = 0`) and the ε-indexed efficient
  quantity `q*_ε` maximises `ε u − c`, satisfies `ε u'(q*_ε) = c'(q*_ε)` and is increasing in `ε`
  (`qstarEps_isMaxOn`, `qstarEps_foc`, `qstarEps_strictMonoOn`); in equilibrium there is no trade
  for `ε < ε_R`, too much trade at `ε_R` and up to `ε̃ = c'(q)/u'(q)`, too little trade beyond
  (`no_trade_inefficiency`, `too_much_trade_at_epsR`, `qstarEps_lt_iff`, `lt_qstarEps_iff`);
  welfare is strictly increasing in `M` (`welfare_strictMonoOn`).

Correction. The book takes the existence of a monetary equilibrium for granted once `ε_R` is
found. A `φ > 0` solving (5.5) exists iff `c(q) = ε_R u(q)` has a positive root
(`exists_eq55_iff`), which holds for every `ε_R` iff `c/u` is unbounded (`AllRoots`, true for
`u = 2√q`, `c = q`: `sqrtLinear_allRoots`). Under the standing assumptions alone it can fail:
with `u = q + 2√q`, `c = 2q` (`c/u < 2`), `ε ≡ 4` and `r = σ = 1`, no `φ > 0` solves (5.5)
(`no_monetary_eq_counterexample`).
-/

namespace NosalRocheteau.PropertiesOfMoney.Reservation

open MeasureTheory Filter Topology ProbabilityTheory NosalRocheteau.Environment
open NosalRocheteau.Environment.Prefs

/-! ### The reservation rule `ε_R(φ)` (T5.1) -/

namespace Rule

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 103: the composite `u∘c⁻¹(φ)`, the utility of the quantity a
seller produces for one unit of money worth `φ`. -/
noncomputable def ucinv (φ : ℝ) : ℝ := P.u (P.cinv φ)

/-- Nosal and Rocheteau (2011), p. 103: the reservation shock `ε_R(φ) = φ / u∘c⁻¹(φ)`. -/
noncomputable def epsR (φ : ℝ) : ℝ := φ / ucinv P φ

variable {P}

/-- Nosal and Rocheteau (2011), p. 103: `u∘c⁻¹(φ) > 0` for `φ > 0`. -/
theorem ucinv_pos {φ : ℝ} (hφ : 0 < φ) : 0 < ucinv P φ := P.u_pos (P.cinv_pos hφ)

/-- Nosal and Rocheteau (2011), p. 103: `u∘c⁻¹(0) = 0`. -/
theorem ucinv_zero : ucinv P 0 = 0 := by simp [ucinv, P.cinv_zero, P.u_zero]

/-- Nosal and Rocheteau (2011), p. 103: `ε_R(φ) > 0` for `φ > 0`. -/
theorem epsR_pos {φ : ℝ} (hφ : 0 < φ) : 0 < epsR P φ := div_pos hφ (ucinv_pos hφ)

/-- Nosal and Rocheteau (2011), p. 103: `ε_R(φ) = c(q)/u(q)` with `q = c⁻¹(φ)`. -/
theorem epsR_eq_c_div_u {φ : ℝ} (hφ : 0 ≤ φ) :
    epsR P φ = P.c (P.cinv φ) / P.u (P.cinv φ) := by
  rw [epsR, ucinv, P.c_cinv hφ]

/-- Nosal and Rocheteau (2011), p. 103: `φ = ε_R(φ) · u∘c⁻¹(φ)`. -/
theorem epsR_mul_ucinv {φ : ℝ} (hφ : 0 < φ) : epsR P φ * ucinv P φ = φ := by
  rw [epsR, div_mul_cancel₀ φ (ucinv_pos hφ).ne']

/-- Nosal and Rocheteau (2011), p. 102: the seller accepts `(q, 1)` iff `c(q) ≤ φ`, so the largest
quantity a buyer can obtain for his unit of money is `q = c⁻¹(φ)`. -/
theorem isGreatest_offer {φ : ℝ} (hφ : 0 ≤ φ) :
    IsGreatest {q | 0 ≤ q ∧ P.c q ≤ φ} (P.cinv φ) := by
  refine ⟨⟨P.cinv_nonneg φ, (P.c_cinv hφ).le⟩, fun q ⟨hq, hcq⟩ => ?_⟩
  rw [← P.cinv_c hq]
  exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq)) (Set.mem_Ici.mpr hφ) hcq

/-- Nosal and Rocheteau (2011), p. 103 (T5.1): since `u∘c⁻¹` is strictly concave with
`u∘c⁻¹(0) = 0`, the reservation shock `ε_R(φ) = φ / u∘c⁻¹(φ)` is strictly increasing. -/
theorem epsR_strictMonoOn : StrictMonoOn (epsR P) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have h := strictConcave_div_lt_div P.u_cinv_strictConcaveOn ucinv_zero hx hxy
  have hgx := ucinv_pos (P := P) hx
  have hgy := ucinv_pos (P := P) hy
  change ucinv P y / y < ucinv P x / x at h
  rw [epsR, epsR, div_lt_div_iff₀ hgx hgy]
  rw [div_lt_div_iff₀ hy hx] at h
  linarith

/-- Nosal and Rocheteau (2011), p. 103: `ε_R` is continuous on `(0, ∞)`. -/
theorem epsR_continuousOn : ContinuousOn (epsR P) (Set.Ioi 0) := by
  have hg : ContinuousOn (ucinv P) (Set.Ioi 0) :=
    (P.u_continuousOn.comp P.cinv_continuousOn (fun y hy => Set.mem_Ici.mpr
      (P.cinv_nonneg y))).mono Set.Ioi_subset_Ici_self
  exact continuousOn_id.div hg (fun φ hφ => (ucinv_pos hφ).ne')

/-- Nosal and Rocheteau (2011), p. 103 (Inada): `ε_R(φ) → 0` as `φ → 0⁺`. -/
theorem tendsto_epsR_zero : Tendsto (epsR P) (𝓝[>] 0) (𝓝 0) := by
  refine (P.tendsto_u_cinv_div.inv_tendsto_atTop).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
  simp only [Pi.inv_apply, epsR, ucinv, inv_div]

/-- Nosal and Rocheteau (2011), p. 103: a buyer with shock `ε` makes the offer `(c⁻¹(φ), 1)` iff
`ε u∘c⁻¹(φ) − φ ≥ 0`, i.e. iff `ε ≥ ε_R(φ)`. -/
theorem surplus_nonneg_iff {φ ε : ℝ} (hφ : 0 < φ) :
    0 ≤ ε * ucinv P φ - φ ↔ epsR P φ ≤ ε := by
  rw [sub_nonneg, epsR, div_le_iff₀ (ucinv_pos hφ)]

/-- Nosal and Rocheteau (2011), p. 103: `ε_R(φ) = x` iff `q = c⁻¹(φ)` is a root of
`c(q) = x u(q)`. -/
theorem epsR_eq_iff {φ x : ℝ} (hφ : 0 < φ) :
    epsR P φ = x ↔ P.c (P.cinv φ) = x * P.u (P.cinv φ) := by
  rw [epsR_eq_c_div_u hφ.le, P.c_eq_mul_u_iff (P.cinv_pos hφ)]

/-- Nosal and Rocheteau (2011), p. 103: `ε_R(c(q)) = c(q)/u(q)` for `q ≥ 0`. -/
theorem epsR_c {q : ℝ} (hq : 0 ≤ q) : epsR P (P.c q) = P.c q / P.u q := by
  rw [epsR_eq_c_div_u (P.c_nonneg hq), P.cinv_c hq]

end Rule

open NosalRocheteau.PropertiesOfMoney.Reservation.Rule

/-! ### The special case `ε = 1`: (5.6)–(5.7) -/

namespace Degenerate

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), eq. (5.1)–(5.2), p. 102: the value of money `φ = βV₁` with
`V₀ = 0` and `V₁ = σ{u∘c⁻¹(φ) − φ} + βV₁` (eq. (5.4) with `ε ≡ 1`) gives (5.6),
`rφ = σ{u∘c⁻¹(φ) − φ}`. -/
def Eq56 (r σ φ : ℝ) : Prop := r * φ = σ * (ucinv P φ - φ)

/-- Nosal and Rocheteau (2011), eq. (5.7), p. 103: `φ = σ/(r+σ) · u∘c⁻¹(φ)`. -/
def Eq57 (r σ φ : ℝ) : Prop := φ = σ / (r + σ) * ucinv P φ

/-- Nosal and Rocheteau (2011), eq. (5.7), p. 103: the solution `φ = c(q̂(σ/(r+σ)))`. -/
noncomputable def phi57 (r σ : ℝ) : ℝ := P.c (P.qhat (σ / (r + σ)))

variable {P}

/-- Nosal and Rocheteau (2011), eqs. (5.6)–(5.7), p. 103: (5.6) and (5.7) are equivalent. -/
theorem eq56_iff_eq57 {r σ φ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ) : Eq56 P r σ φ ↔ Eq57 P r σ φ := by
  unfold Eq56 Eq57
  rw [div_mul_eq_mul_div, eq_div_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 103: for `φ > 0`, (5.7) holds iff `c⁻¹(φ) = q̂(σ/(r+σ))`. -/
theorem eq57_iff {r σ φ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hφ : 0 < φ) :
    Eq57 P r σ φ ↔ φ = phi57 P r σ := by
  have hk := Env.sigma_div_pos hr.le hσ
  have hroot := P.exists_root_of_le_one hk (Env.sigma_div_lt_one hr hσ).le
  have hq := P.cinv_pos hφ
  unfold Eq57 phi57
  constructor
  · intro h
    have he : P.c (P.cinv φ) = σ / (r + σ) * P.u (P.cinv φ) := by
      rw [P.c_cinv hφ.le]; exact h
    rw [← P.eq_qhat hq he, P.c_cinv hφ.le]
  · intro h
    obtain ⟨hpos, he⟩ := P.qhat_spec hroot
    have hcq : P.cinv φ = P.qhat (σ / (r + σ)) := by rw [h, P.cinv_c hpos.le]
    rw [ucinv, hcq, ← he, ← h]

/-- Nosal and Rocheteau (2011), p. 103: "there exists a unique `φ > 0` that satisfies (5.7)". -/
theorem existsUnique_eq57 {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    ∃! φ, 0 < φ ∧ Eq57 P r σ φ := by
  have hk := Env.sigma_div_pos hr.le hσ
  have hroot := P.exists_root_of_le_one hk (Env.sigma_div_lt_one hr hσ).le
  have hpos : 0 < phi57 P r σ := P.c_pos (P.qhat_spec hroot).1
  refine ⟨phi57 P r σ, ⟨hpos, (eq57_iff hr hσ hpos).mpr rfl⟩, fun φ ⟨hφ, h⟩ => ?_⟩
  exact (eq57_iff hr hσ hφ).mp h

/-- Nosal and Rocheteau (2011), p. 103: `∂φ/∂σ > 0` in (5.7). -/
theorem phi57_strictMonoOn_sigma {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (phi57 P r) (Set.Ioi 0) := by
  intro σ₁ (h₁ : 0 < σ₁) σ₂ (h₂ : 0 < σ₂) hlt
  have hk := Env.sigma_div_strictMonoOn hr h₁ h₂ hlt
  have hroot₂ := P.exists_root_of_le_one (Env.sigma_div_pos hr.le h₂)
    (Env.sigma_div_lt_one hr h₂).le
  obtain ⟨hroot₁, hq⟩ := P.qhat_strictMono (Env.sigma_div_pos hr.le h₁) hk hroot₂
  exact P.c_strictMonoOn (Set.mem_Ici.mpr (P.qhat_spec hroot₁).1.le)
    (Set.mem_Ici.mpr (P.qhat_spec hroot₂).1.le) hq

/-- Nosal and Rocheteau (2011), p. 103: `∂φ/∂r < 0` in (5.7). -/
theorem phi57_strictAntiOn_r {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (fun r => phi57 P r σ) (Set.Ioi 0) := by
  intro r₁ (h₁ : 0 < r₁) r₂ (h₂ : 0 < r₂) hlt
  have hk := Env.sigma_div_strictAntiOn hσ (Set.mem_Ici.mpr h₁.le) (Set.mem_Ici.mpr h₂.le) hlt
  have hroot₁ := P.exists_root_of_le_one (Env.sigma_div_pos h₁.le hσ)
    (Env.sigma_div_lt_one h₁ hσ).le
  obtain ⟨hroot₂, hq⟩ := P.qhat_strictMono (Env.sigma_div_pos h₂.le hσ) hk hroot₁
  exact P.c_strictMonoOn (Set.mem_Ici.mpr (P.qhat_spec hroot₂).1.le)
    (Set.mem_Ici.mpr (P.qhat_spec hroot₁).1.le) hq

end Degenerate

/-! ### The distribution of preference shocks and the tail integral -/

namespace Shock

variable (μ : Measure ℝ)

/-- Nosal and Rocheteau (2011), p. 101 and p. 104: the distribution `F` of the preference shock
`ε`, a probability measure with support in `ℝ₊` and finite mean `ε^e > 0`. -/
structure ShockDist where
  isProb : IsProbabilityMeasure μ
  nonneg : ∀ᵐ ε ∂μ, 0 ≤ ε
  integrable : Integrable (fun ε => ε) μ
  mean_pos : 0 < ∫ ε, ε ∂μ

/-- Nosal and Rocheteau (2011), eq. (5.8), p. 104: the expected excess `∫_x^∞ (ε − x) dF(ε)`,
written as `∫ (ε − x)⁺ dF`. -/
noncomputable def tailInt (x : ℝ) : ℝ := ∫ ε, max (ε - x) 0 ∂μ

variable {μ}

/-- Nosal and Rocheteau (2011), eq. (5.8), p. 104: `(ε − x)⁺` is integrable. -/
theorem integrable_posPart (F : ShockDist μ) (x : ℝ) :
    Integrable (fun ε => max (ε - x) 0) μ := by
  have := F.isProb
  exact (F.integrable.sub (integrable_const x)).sup (integrable_const 0)

/-- Nosal and Rocheteau (2011), eq. (5.8), p. 104: `∫ (ε − x)⁺ dF = ∫_x^∞ (ε − x) dF(ε)`. -/
theorem tailInt_eq_setIntegral (x : ℝ) :
    tailInt μ x = ∫ ε in Set.Ici x, (ε - x) ∂μ := by
  rw [← integral_indicator measurableSet_Ici, tailInt]
  congr 1
  funext ε
  by_cases h : x ≤ ε
  · simp [Set.indicator, h]
  · simp [Set.indicator, h, max_eq_right (by linarith [not_le.mp h] : ε - x ≤ 0)]

/-- Nosal and Rocheteau (2011), eq. (5.9), p. 104: `∫_x^∞ (ε − x) dF ≥ 0`. -/
theorem tailInt_nonneg (x : ℝ) : 0 ≤ tailInt μ x :=
  integral_nonneg fun _ => le_max_right _ _

/-- Nosal and Rocheteau (2011), eq. (5.9), p. 104: the right side of (5.9) is nonincreasing in
`ε_R`. -/
theorem tailInt_antitone (F : ShockDist μ) : Antitone (tailInt μ) := fun x y hxy =>
  integral_mono (integrable_posPart F y) (integrable_posPart F x)
    fun ε => max_le_max (by linarith) le_rfl

/-- Nosal and Rocheteau (2011), p. 104: at `ε_R = 0` the right side of (5.9) is `σ ε^e`:
`∫_0^∞ ε dF = ε^e`. -/
theorem tailInt_zero (F : ShockDist μ) : tailInt μ 0 = ∫ ε, ε ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [F.nonneg] with ε hε
  simp [max_eq_left hε]

/-- Nosal and Rocheteau (2011), p. 104: `∫_x^∞ (ε − x) dF ≤ ε^e` for `x ≥ 0`. -/
theorem tailInt_le_mean (F : ShockDist μ) {x : ℝ} (hx : 0 ≤ x) :
    tailInt μ x ≤ ∫ ε, ε ∂μ := by
  rw [← tailInt_zero F]; exact tailInt_antitone F hx

/-- Nosal and Rocheteau (2011), p. 104: `∫_x^∞ (ε − x) dF ≤ ∫_y^∞ (ε − y) dF + (y − x)` for
`x ≤ y`. -/
theorem tailInt_le_add (F : ShockDist μ) {x y : ℝ} (hxy : x ≤ y) :
    tailInt μ x ≤ tailInt μ y + (y - x) := by
  have := F.isProb
  have h : tailInt μ x ≤ ∫ ε, (max (ε - y) 0 + (y - x)) ∂μ :=
    integral_mono (integrable_posPart F x) ((integrable_posPart F y).add (integrable_const _))
      fun ε => max_le (by linarith [le_max_left (ε - y) 0]) (by linarith [le_max_right (ε - y) 0])
  rw [integral_add (integrable_posPart F y) (integrable_const _), integral_const,
    probReal_univ, one_smul] at h
  exact h

/-- Nosal and Rocheteau (2011), p. 104 (Figure 5.2): the right side of (5.9) is continuous in
`ε_R` (indeed 1-Lipschitz). -/
theorem tailInt_continuous (F : ShockDist μ) : Continuous (tailInt μ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with h | h
  · have h1 := tailInt_le_add F h
    have h2 := tailInt_antitone F h
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := tailInt_le_add F h
    have h2 := tailInt_antitone F h
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- Nosal and Rocheteau (2011), p. 104 (Figure 5.2): the right side of (5.9) tends to `0` as
`ε_R → ∞`. -/
theorem tendsto_tailInt_atTop (F : ShockDist μ) : Tendsto (tailInt μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x => ∫ ε, max (ε - x) 0 ∂μ) atTop (𝓝 (∫ _ε, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ε => |ε|)
      (Eventually.of_forall fun x => (integrable_posPart F x).aestronglyMeasurable) ?_
      F.integrable.abs ?_
    · filter_upwards [eventually_ge_atTop 0] with x hx
      refine Eventually.of_forall fun ε => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self ε]) (abs_nonneg ε)
    · refine Eventually.of_forall fun ε => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ε] with x hx
      rw [max_eq_right (by linarith)]
  rw [integral_zero] at hlim
  exact hlim

/-- Nosal and Rocheteau (2011), eq. (5.9), p. 104 ("integrating the right side of (5.8) by
parts"): the layer-cake identity `∫_x^∞ (ε − x) dF(ε) = ∫_x^∞ [1 − F(ε)] dε`. -/
theorem tailInt_eq_layercake (F : ShockDist μ) (x : ℝ) :
    tailInt μ x = ∫ t in Set.Ioi x, (1 - cdf μ t) := by
  have := F.isProb
  rw [tailInt, Integrable.integral_eq_integral_meas_lt (integrable_posPart F x)
    (Eventually.of_forall fun _ => le_max_right _ _)]
  have h1 : Set.EqOn (fun t => μ.real {a | t < max (a - x) 0}) (fun t => 1 - cdf μ (x + t))
      (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    have hset : {a | t < max (a - x) 0} = (Set.Iic (x + t))ᶜ := by
      ext a
      simp only [Set.mem_ofPred_eq, lt_max_iff, Set.mem_compl_iff, Set.mem_Iic, not_le]
      constructor
      · rintro (h | h) <;> linarith
      · intro h; left; linarith
    simp only
    rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (Set.indicator (Set.Ioi x) fun t => 1 - cdf μ t) x]
  congr 1
  funext t
  by_cases ht : 0 < t
  · have hxt : x < x + t := by linarith
    simp [Set.indicator, ht, hxt]
  · have hxt : ¬ x < x + t := by linarith [not_lt.mp ht]
    simp [Set.indicator, ht, hxt]

/-- Nosal and Rocheteau (2011), p. 104: the point mass at `ε = 1` (the special case of (5.6)) is a
shock distribution. -/
theorem diracOne : ShockDist (Measure.dirac (1 : ℝ)) where
  isProb := inferInstance
  nonneg := (ae_dirac_iff measurableSet_Ici).mpr zero_le_one
  integrable := integrable_dirac (by simp)
  mean_pos := by rw [integral_dirac]; exact one_pos

/-- Nosal and Rocheteau (2011), p. 104: for a point mass at `a`, `∫_x^∞ (ε − x) dF = (a − x)⁺`. -/
theorem tailInt_dirac (a x : ℝ) : tailInt (Measure.dirac a) x = max (a - x) 0 := by
  rw [tailInt, integral_dirac]

end Shock

open NosalRocheteau.PropertiesOfMoney.Reservation.Shock

/-! ### The value of money: (5.5), (5.8), (5.9) (T5.3, T5.4) -/

namespace Value

variable (P : DMPrefs) (μ : Measure ℝ)

/-- Nosal and Rocheteau (2011), eq. (5.5), p. 103: `rφ = σ ∫_{ε_R(φ)}^∞ [ε u∘c⁻¹(φ) − φ] dF(ε)`. -/
def Eq55 (r σ φ : ℝ) : Prop :=
  r * φ = σ * ∫ ε in Set.Ici (epsR P φ), (ε * ucinv P φ - φ) ∂μ

/-- Nosal and Rocheteau (2011), eq. (5.8), p. 104: `r ε_R = σ ∫_{ε_R}^∞ (ε − ε_R) dF(ε)`. -/
def Eq58 (r σ x : ℝ) : Prop := r * x = σ * ∫ ε in Set.Ici x, (ε - x) ∂μ

/-- Nosal and Rocheteau (2011), eq. (5.9), p. 104: `r ε_R = σ ∫_{ε_R}^∞ [1 − F(ε)] dε`. -/
def Eq59 (r σ x : ℝ) : Prop := r * x = σ * ∫ t in Set.Ioi x, (1 - cdf μ t)

/-- Nosal and Rocheteau (2011), p. 104: the reservation utility, the positive root of (5.8) when
one exists (and `0` otherwise). -/
noncomputable def resUtil (r σ : ℝ) : ℝ := by
  classical exact if h : ∃ x, 0 < x ∧ Eq58 μ r σ x then h.choose else 0

/-- Nosal and Rocheteau (2011), p. 104: the value of money `φ = c(q̂(ε_R))`, whose reservation
shock is `ε_R` (when `c(q) = ε_R u(q)` has a positive root). -/
noncomputable def phi55 (r σ : ℝ) : ℝ := P.c (P.qhat (resUtil μ r σ))

/-- Nosal and Rocheteau (2011), p. 104 (correction): every `k > 0` is the ratio `c(q)/u(q)` at
some `q > 0`, i.e. `c/u` is unbounded; then every reservation shock is `ε_R(φ)` for some `φ`. -/
def AllRoots : Prop := ∀ k : ℝ, 0 < k → ∃ q, 0 < q ∧ P.c q = k * P.u q

/-- Nosal and Rocheteau (2011), p. 102: the monetary steady state with money supply `M ∈ (0, 1)`:
a fraction `M` of buyers holds one unit, and the value of money `φ > 0` solves (5.5). -/
def IsSS (r σ M φ : ℝ) : Prop := 0 < M ∧ M < 1 ∧ 0 < φ ∧ Eq55 P μ r σ φ

variable {P μ}

/-- Nosal and Rocheteau (2011), eq. (5.8), p. 104: (5.8) in terms of `∫ (ε − x)⁺ dF`. -/
theorem eq58_iff_tailInt {r σ x : ℝ} : Eq58 μ r σ x ↔ r * x = σ * tailInt μ x := by
  rw [Eq58, tailInt_eq_setIntegral]

/-- Nosal and Rocheteau (2011), eqs. (5.5) and (5.8), p. 104 (T5.3): dividing (5.5) by
`u∘c⁻¹(φ)` gives (5.8) at `ε_R = ε_R(φ)`; for `φ > 0` they are equivalent. -/
theorem eq55_iff_eq58 {r σ φ : ℝ} (hφ : 0 < φ) : Eq55 P μ r σ φ ↔ Eq58 μ r σ (epsR P φ) := by
  have hg := ucinv_pos (P := P) hφ
  have hx := epsR_mul_ucinv (P := P) hφ
  have hfun : (fun ε => ε * ucinv P φ - φ) = fun ε => ucinv P φ * (ε - epsR P φ) := by
    funext ε; linear_combination hx
  have hrφ : r * φ = (r * epsR P φ) * ucinv P φ := by rw [mul_assoc, hx]
  unfold Eq55 Eq58
  rw [hfun, integral_const_mul, hrφ]
  set I := ∫ ε in Set.Ici (epsR P φ), (ε - epsR P φ) ∂μ
  constructor
  · intro h
    have h' : (r * epsR P φ) * ucinv P φ = (σ * I) * ucinv P φ := by linarith
    exact mul_right_cancel₀ hg.ne' h'
  · intro h
    rw [h]; ring

/-- Nosal and Rocheteau (2011), eqs. (5.8)–(5.9), p. 104 (T5.3): (5.8) and (5.9) are equivalent
(integration by parts). -/
theorem eq58_iff_eq59 (F : ShockDist μ) {r σ x : ℝ} : Eq58 μ r σ x ↔ Eq59 μ r σ x := by
  rw [Eq58, Eq59, ← tailInt_eq_setIntegral, tailInt_eq_layercake F]

/-- Nosal and Rocheteau (2011), p. 104 (T5.4): "there is a unique `ε_R > 0` that solves (5.9)":
the left side rises from `0` to `∞`, the right side falls from `σ ε^e` to `0`. -/
theorem existsUnique_eq58 (F : ShockDist μ) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    ∃! x, 0 < x ∧ Eq58 μ r σ x := by
  simp_rw [eq58_iff_tailInt]
  set m := ∫ ε, ε ∂μ
  have hm := F.mean_pos
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Set.Icc 0 (σ * m / r), r * x - σ * tailInt μ x = 0 := by
    have hX : 0 ≤ σ * m / r := by positivity
    have hcont : ContinuousOn (fun x => r * x - σ * tailInt μ x) (Set.Icc 0 (σ * m / r)) :=
      ((continuous_const.mul continuous_id).sub
        (continuous_const.mul (tailInt_continuous F))).continuousOn
    refine intermediate_value_Icc hX hcont ⟨?_, ?_⟩
    · simp only [mul_zero, zero_sub, tailInt_zero F]
      have : 0 < σ * m := by positivity
      linarith
    · have h1 := tailInt_le_mean F hX
      have h2 : r * (σ * m / r) = σ * m := by field_simp
      change 0 ≤ r * (σ * m / r) - σ * tailInt μ (σ * m / r)
      rw [h2]
      nlinarith
  have hxpos : 0 < x := by
    rcases hx.1.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, zero_sub, tailInt_zero F, neg_eq_zero] at hx0
      exact absurd hx0 (by positivity)
  refine ⟨x, ⟨hxpos, by linarith⟩, fun y ⟨hy, hyeq⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := tailInt_antitone F h.le
    nlinarith
  · have := tailInt_antitone F h.le
    nlinarith

/-- Nosal and Rocheteau (2011), p. 104: `ε_R > 0` solves (5.8). -/
theorem resUtil_spec (F : ShockDist μ) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    0 < resUtil μ r σ ∧ Eq58 μ r σ (resUtil μ r σ) := by
  have h := (existsUnique_eq58 F hr hσ).exists
  unfold resUtil
  split_ifs
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), p. 104: every positive root of (5.8) is `ε_R`. -/
theorem eq_resUtil (F : ShockDist μ) {r σ x : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hx : 0 < x)
    (h : Eq58 μ r σ x) : x = resUtil μ r σ :=
  (existsUnique_eq58 F hr hσ).unique ⟨hx, h⟩ (resUtil_spec F hr hσ)

/-- Nosal and Rocheteau (2011), p. 104: `∂ε_R/∂σ > 0`. -/
theorem resUtil_strictMonoOn_sigma (F : ShockDist μ) {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (resUtil μ r) (Set.Ioi 0) := by
  intro σ₁ (h₁ : 0 < σ₁) σ₂ (h₂ : 0 < σ₂) hlt
  obtain ⟨hx₁, e₁⟩ := resUtil_spec F hr h₁
  obtain ⟨hx₂, e₂⟩ := resUtil_spec F hr h₂
  rw [eq58_iff_tailInt] at e₁ e₂
  by_contra hle
  have hle' := not_lt.mp hle
  have hT := tailInt_antitone F hle'
  have hT2 : 0 < tailInt μ (resUtil μ r σ₂) := by
    by_contra h0
    have : tailInt μ (resUtil μ r σ₂) = 0 := le_antisymm (not_lt.mp h0) (tailInt_nonneg _)
    rw [this, mul_zero] at e₂
    nlinarith
  nlinarith

/-- Nosal and Rocheteau (2011), p. 104: `∂ε_R/∂r < 0`. -/
theorem resUtil_strictAntiOn_r (F : ShockDist μ) {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (fun r => resUtil μ r σ) (Set.Ioi 0) := by
  intro r₁ (h₁ : 0 < r₁) r₂ (h₂ : 0 < r₂) hlt
  obtain ⟨hx₁, e₁⟩ := resUtil_spec F h₁ hσ
  obtain ⟨hx₂, e₂⟩ := resUtil_spec F h₂ hσ
  rw [eq58_iff_tailInt] at e₁ e₂
  simp only
  by_contra hle
  have hle' := not_lt.mp hle
  have hT := tailInt_antitone F hle'
  nlinarith

/-- Nosal and Rocheteau (2011), p. 104: for `φ > 0`, `φ` solves (5.5) iff `ε_R(φ) = ε_R`. -/
theorem eq55_iff_epsR_eq (F : ShockDist μ) {r σ φ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hφ : 0 < φ) :
    Eq55 P μ r σ φ ↔ epsR P φ = resUtil μ r σ := by
  rw [eq55_iff_eq58 hφ]
  constructor
  · exact eq_resUtil F hr hσ (epsR_pos hφ)
  · intro h; rw [h]; exact (resUtil_spec F hr hσ).2

/-- Nosal and Rocheteau (2011), p. 104: a solution `φ > 0` of (5.5) is unique (`ε_R` is strictly
increasing). -/
theorem eq55_unique (F : ShockDist μ) {r σ φ₁ φ₂ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (h₁ : 0 < φ₁)
    (h₂ : 0 < φ₂) (e₁ : Eq55 P μ r σ φ₁) (e₂ : Eq55 P μ r σ φ₂) : φ₁ = φ₂ := by
  rw [eq55_iff_epsR_eq F hr hσ h₁] at e₁
  rw [eq55_iff_epsR_eq F hr hσ h₂] at e₂
  exact epsR_strictMonoOn.injOn h₁ h₂ (e₁.trans e₂.symm)

/-- Nosal and Rocheteau (2011), p. 104 (correction): a monetary equilibrium `φ > 0` of (5.5)
exists iff `c(q) = ε_R u(q)` has a positive root. -/
theorem exists_eq55_iff (F : ShockDist μ) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    (∃ φ, 0 < φ ∧ Eq55 P μ r σ φ) ↔ ∃ q, 0 < q ∧ P.c q = resUtil μ r σ * P.u q := by
  constructor
  · rintro ⟨φ, hφ, h⟩
    rw [eq55_iff_epsR_eq F hr hσ hφ, epsR_eq_iff hφ] at h
    exact ⟨P.cinv φ, P.cinv_pos hφ, h⟩
  · rintro ⟨q, hq, h⟩
    refine ⟨P.c q, P.c_pos hq, ?_⟩
    rw [eq55_iff_epsR_eq F hr hσ (P.c_pos hq), epsR_c hq.le, ← P.c_eq_mul_u_iff hq]
    exact h

/-- Nosal and Rocheteau (2011), p. 104: when `c(q) = ε_R u(q)` has a positive root, `φ =
c(q̂(ε_R))` is the unique monetary equilibrium. -/
theorem phi55_spec (F : ShockDist μ) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (h : ∃ q, 0 < q ∧ P.c q = resUtil μ r σ * P.u q) :
    0 < phi55 P μ r σ ∧ Eq55 P μ r σ (phi55 P μ r σ) := by
  obtain ⟨hpos, he⟩ := P.qhat_spec h
  refine ⟨P.c_pos hpos, ?_⟩
  rw [phi55, eq55_iff_epsR_eq F hr hσ (P.c_pos hpos), epsR_c hpos.le, ← P.c_eq_mul_u_iff hpos]
  exact he

/-- Nosal and Rocheteau (2011), pp. 103–104: under `AllRoots`, (5.5) has a unique solution
`φ > 0`. -/
theorem existsUnique_eq55 (F : ShockDist μ) (hA : AllRoots P) {r σ : ℝ} (hr : 0 < r)
    (hσ : 0 < σ) : ∃! φ, 0 < φ ∧ Eq55 P μ r σ φ :=
  ⟨phi55 P μ r σ, phi55_spec F hr hσ (hA _ (resUtil_spec F hr hσ).1),
    fun _ ⟨hφ, h⟩ => eq55_unique F hr hσ hφ (phi55_spec F hr hσ (hA _ (resUtil_spec F hr hσ).1)).1
      h (phi55_spec F hr hσ (hA _ (resUtil_spec F hr hσ).1)).2⟩

/-- Nosal and Rocheteau (2011), p. 104: "consequently `∂φ/∂σ > 0`" (under `AllRoots`). -/
theorem phi55_strictMonoOn_sigma (F : ShockDist μ) (hA : AllRoots P) {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (phi55 P μ r) (Set.Ioi 0) := by
  intro σ₁ (h₁ : 0 < σ₁) σ₂ (h₂ : 0 < σ₂) hlt
  have hx := resUtil_strictMonoOn_sigma F hr h₁ h₂ hlt
  have hr₂ := hA _ (resUtil_spec F hr h₂).1
  obtain ⟨hr₁, hq⟩ := P.qhat_strictMono (resUtil_spec F hr h₁).1 hx hr₂
  exact P.c_strictMonoOn (Set.mem_Ici.mpr (P.qhat_spec hr₁).1.le)
    (Set.mem_Ici.mpr (P.qhat_spec hr₂).1.le) hq

/-- Nosal and Rocheteau (2011), p. 104: "consequently `∂φ/∂r < 0`" (under `AllRoots`). -/
theorem phi55_strictAntiOn_r (F : ShockDist μ) (hA : AllRoots P) {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (fun r => phi55 P μ r σ) (Set.Ioi 0) := by
  intro r₁ (h₁ : 0 < r₁) r₂ (h₂ : 0 < r₂) hlt
  have hx := resUtil_strictAntiOn_r F hσ h₁ h₂ hlt
  have hr₁ := hA _ (resUtil_spec F h₁ hσ).1
  obtain ⟨hr₂, hq⟩ := P.qhat_strictMono (resUtil_spec F h₂ hσ).1 hx hr₁
  exact P.c_strictMonoOn (Set.mem_Ici.mpr (P.qhat_spec hr₂).1.le)
    (Set.mem_Ici.mpr (P.qhat_spec hr₁).1.le) hq

/-- Nosal and Rocheteau (2011), p. 103: with `ε ≡ 1` the reservation utility is `σ/(r+σ)`. -/
theorem resUtil_diracOne {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    resUtil (Measure.dirac (1 : ℝ)) r σ = σ / (r + σ) := by
  refine (eq_resUtil diracOne hr hσ (Env.sigma_div_pos hr.le hσ) ?_).symm
  rw [eq58_iff_tailInt, tailInt_dirac, max_eq_left (by
    linarith [Env.sigma_div_lt_one hr hσ])]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), pp. 103–104: with `ε ≡ 1` the general solution of (5.5) is the
solution `c(q̂(σ/(r+σ)))` of (5.7). -/
theorem phi55_diracOne {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    phi55 P (Measure.dirac (1 : ℝ)) r σ = Degenerate.phi57 P r σ := by
  rw [phi55, resUtil_diracOne hr hσ, Degenerate.phi57]

/-- Nosal and Rocheteau (2011), pp. 103–104: with `ε ≡ 1` and `φ > 0`, (5.5) is (5.6). -/
theorem eq55_diracOne_iff {r σ φ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hφ : 0 < φ) :
    Eq55 P (Measure.dirac (1 : ℝ)) r σ φ ↔ Degenerate.Eq56 P r σ φ := by
  rw [eq55_iff_epsR_eq diracOne hr hσ hφ, resUtil_diracOne hr hσ, Degenerate.eq56_iff_eq57 hr.le hσ,
    Degenerate.eq57_iff hr hσ hφ, epsR_eq_iff hφ, Degenerate.phi57]
  have hroot := P.exists_root_of_le_one (Env.sigma_div_pos hr.le hσ)
    (Env.sigma_div_lt_one hr hσ).le
  constructor
  · intro h
    rw [← P.eq_qhat (P.cinv_pos hφ) h, P.c_cinv hφ.le]
  · intro h
    rw [h, P.cinv_c (P.qhat_spec hroot).1.le]
    exact (P.qhat_spec hroot).2

/-- Nosal and Rocheteau (2011), p. 103: "`φ` is independent of the quantity of money `M`". -/
theorem isSS_indep_M {r σ M₁ M₂ φ : ℝ} (h₁ : M₁ ∈ Set.Ioo 0 1) (h₂ : M₂ ∈ Set.Ioo 0 1) :
    IsSS P μ r σ M₁ φ ↔ IsSS P μ r σ M₂ φ := by
  unfold IsSS
  exact ⟨fun h => ⟨h₂.1, h₂.2, h.2.2⟩, fun h => ⟨h₁.1, h₁.2, h.2.2⟩⟩

end Value

open NosalRocheteau.PropertiesOfMoney.Reservation.Value

/-! ### Efficiency, the ε-indexed efficient quantity and the inefficiencies (T5.5) -/

namespace Planner

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 105: `ε > 0` and `c(q) = ε u(q)` has a positive root, so that
the preferences `(ε u, c)` satisfy the standing assumptions (always true under `AllRoots`). -/
def HasRoot (ε : ℝ) : Prop := 0 < ε ∧ ∃ q, 0 < q ∧ P.c q = ε * P.u q

/-- Nosal and Rocheteau (2011), p. 101: the match-specific preferences `(ε u, c)` of a buyer with
shock `ε`; they satisfy the standing assumptions when `HasRoot P ε`. -/
noncomputable def epsPrefs (ε : ℝ) (h : HasRoot P ε) : DMPrefs where
  u q := ε * P.u q
  c := P.c
  u_zero := by simp [P.u_zero]
  c_zero := P.c_zero
  u_strictMonoOn := fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (P.u_strictMonoOn hx hy hxy) h.1
  u_strictConcaveOn := Examples.strictConcaveOn_const_mul h.1 P.u_strictConcaveOn
  c_strictMonoOn := P.c_strictMonoOn
  c_convexOn := P.c_convexOn
  u_continuousOn := continuousOn_const.mul P.u_continuousOn
  c_continuousOn := P.c_continuousOn
  u_inada := (P.u_inada.const_mul_atTop h.1).congr' (Eventually.of_forall fun q => by
    simp only; ring)
  exists_crossing := h.2

/-- Nosal and Rocheteau (2011), p. 105: the efficient quantity `q*_ε` in a match with shock `ε`
(maximiser of `ε u(q) − c(q)`; `0` when `HasRoot P ε` fails). -/
noncomputable def qstarEps (ε : ℝ) : ℝ := by
  classical exact if h : HasRoot P ε then (epsPrefs P ε h).qstar else 0

/-- Nosal and Rocheteau (2011), p. 105: `ε̃(φ) = c'(c⁻¹(φ))/u'(c⁻¹(φ))`, the shock at which the
equilibrium quantity `c⁻¹(φ)` is efficient. -/
noncomputable def epsTilde (φ : ℝ) : ℝ := deriv P.c (P.cinv φ) / deriv P.u (P.cinv φ)

variable {P}

/-- Nosal and Rocheteau (2011), p. 105: `q*_ε` is the efficient quantity of `(ε u, c)`. -/
theorem qstarEps_eq {ε : ℝ} (h : HasRoot P ε) : qstarEps P ε = (epsPrefs P ε h).qstar := by
  unfold qstarEps
  split_ifs
  rfl

/-- Nosal and Rocheteau (2011), p. 105: `q*_ε > 0`. -/
theorem qstarEps_pos {ε : ℝ} (h : HasRoot P ε) : 0 < qstarEps P ε := by
  rw [qstarEps_eq h]; exact (epsPrefs P ε h).qstar_pos

/-- Nosal and Rocheteau (2011), p. 105: `q*_ε` maximises the match surplus `ε u(q) − c(q)`. -/
theorem qstarEps_isMaxOn {ε : ℝ} (h : HasRoot P ε) :
    IsMaxOn (fun q => ε * P.u q - P.c q) (Set.Ici 0) (qstarEps P ε) := by
  rw [qstarEps_eq h]; exact (epsPrefs P ε h).qstar_isMaxOn

/-- Nosal and Rocheteau (2011), p. 105: `q*_ε` is the only maximiser of `ε u − c`. -/
theorem eq_qstarEps {ε q : ℝ} (h : HasRoot P ε) (hq : 0 ≤ q)
    (hmax : IsMaxOn (fun q => ε * P.u q - P.c q) (Set.Ici 0) q) : q = qstarEps P ε := by
  rw [qstarEps_eq h]; exact (epsPrefs P ε h).qstar_unique hq hmax

/-- Nosal and Rocheteau (2011), p. 105: the efficient match surplus `ε u(q*_ε) − c(q*_ε)` is
positive. -/
theorem planner_surplus_pos {ε : ℝ} (h : HasRoot P ε) :
    0 < ε * P.u (qstarEps P ε) - P.c (qstarEps P ε) := by
  rw [qstarEps_eq h]; exact (epsPrefs P ε h).surplus_qstar_pos

/-- Nosal and Rocheteau (2011), p. 105: `ε_R* = 0`: for `ε ≥ 0` some trade has positive surplus
iff `ε > 0`, so the planner trades in every match with `ε > 0` and in no match with `ε = 0`. -/
theorem planner_trades_iff {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ q, 0 < q ∧ 0 < ε * P.u q - P.c q) ↔ 0 < ε := by
  constructor
  · rintro ⟨q, hq, hs⟩
    rcases hε.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul, zero_sub, neg_pos] at hs
      exact absurd hs (not_lt.mpr (P.c_pos hq).le)
  · intro h
    obtain ⟨q, hq, hlt⟩ := P.exists_c_lt_mul_u h
    exact ⟨q, hq, by linarith⟩

/-- Nosal and Rocheteau (2011), p. 105: under `AllRoots`, `HasRoot P ε` for every `ε > 0`. -/
theorem hasRoot_of_allRoots (hA : AllRoots P) {ε : ℝ} (hε : 0 < ε) : HasRoot P ε :=
  ⟨hε, hA ε hε⟩

/-- Nosal and Rocheteau (2011), p. 105 (Figure 5.3): `q*_ε` is nondecreasing in `ε`. -/
theorem qstarEps_mono {ε₁ ε₂ : ℝ} (h₁ : HasRoot P ε₁) (h₂ : HasRoot P ε₂) (hle : ε₁ ≤ ε₂) :
    qstarEps P ε₁ ≤ qstarEps P ε₂ := by
  rcases hle.lt_or_eq with hlt | heq
  · have o₁ := qstarEps_isMaxOn h₁ (Set.mem_Ici.mpr (qstarEps_pos h₂).le)
    have o₂ := qstarEps_isMaxOn h₂ (Set.mem_Ici.mpr (qstarEps_pos h₁).le)
    simp only [Set.mem_ofPred_eq] at o₁ o₂
    by_contra hgt
    have hu := P.u_strictMonoOn (Set.mem_Ici.mpr (qstarEps_pos h₂).le)
      (Set.mem_Ici.mpr (qstarEps_pos h₁).le) (not_le.mp hgt)
    nlinarith
  · subst heq; exact le_rfl

/-- Nosal and Rocheteau (2011), p. 105: with `DMPrefs.Smooth`, `(ε u, c)` is smooth. -/
theorem epsPrefs_smooth (hS : P.Smooth) {ε : ℝ} (h : HasRoot P ε) : (epsPrefs P ε h).Smooth where
  u_differentiableAt q hq := (hS.u_differentiableAt q hq).const_mul ε
  c_differentiableAt := hS.c_differentiableAt
  deriv_u_tendsto := by
    change Tendsto (deriv fun q => ε * P.u q) _ _
    rw [deriv_const_mul_field']
    exact hS.deriv_u_tendsto.const_mul_atTop h.1

/-- Nosal and Rocheteau (2011), p. 105: the planner's first-order condition
`ε u'(q*_ε) = c'(q*_ε)` characterises `q*_ε`. -/
theorem qstarEps_foc (hS : P.Smooth) {ε q : ℝ} (h : HasRoot P ε) (hq : 0 < q) :
    ε * deriv P.u q = deriv P.c q ↔ q = qstarEps P ε := by
  rw [qstarEps_eq h, ← (epsPrefs_smooth hS h).deriv_eq_iff hq]
  change ε * deriv P.u q = deriv P.c q ↔ deriv (fun q => ε * P.u q) q = deriv P.c q
  rw [deriv_const_mul_field]

/-- Nosal and Rocheteau (2011), p. 105 (Figure 5.3): with `DMPrefs.Smooth`, `q*_ε` is strictly
increasing in `ε`. -/
theorem qstarEps_strictMonoOn (hS : P.Smooth) {ε₁ ε₂ : ℝ} (h₁ : HasRoot P ε₁) (h₂ : HasRoot P ε₂)
    (hlt : ε₁ < ε₂) : qstarEps P ε₁ < qstarEps P ε₂ := by
  refine lt_of_le_of_ne (qstarEps_mono h₁ h₂ hlt.le) fun heq => ?_
  have hq := qstarEps_pos h₁
  have f₁ := (qstarEps_foc hS h₁ hq).mpr rfl
  have f₂ := (qstarEps_foc hS h₂ hq).mpr heq
  have hu := hS.deriv_u_pos hq
  nlinarith

/-- Nosal and Rocheteau (2011), p. 105: the sign of `ε u'(q) − c'(q)` at `q > 0` locates `q*_ε`:
it is negative iff `q*_ε < q`. -/
theorem foc_neg_iff (hS : P.Smooth) {ε q : ℝ} (h : HasRoot P ε) (hq : 0 < q) :
    ε * deriv P.u q - deriv P.c q < 0 ↔ qstarEps P ε < q := by
  set Q := epsPrefs P ε h
  have hd : HasDerivAt Q.surplus (ε * deriv P.u q - deriv P.c q) q := by
    have h1 := ((hS.u_differentiableAt q hq).hasDerivAt.const_mul ε).sub
      (hS.c_differentiableAt q hq).hasDerivAt
    exact h1
  have hconc := Q.surplus_strictConcaveOn.concaveOn
  have hqs : qstarEps P ε = Q.qstar := qstarEps_eq h
  rw [hqs]
  constructor
  · intro hneg
    by_contra hle
    rcases (not_lt.mp hle).lt_or_eq with hlt | heq
    · have hs := hconc.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hq.le)
        (Set.mem_Ici.mpr Q.qstar_pos.le) hlt hd
      rw [slope_def_field] at hs
      have hsl : Q.surplus q < Q.surplus Q.qstar := Q.surplus_lt_qstar hq.le hlt.ne
      have : 0 < (Q.surplus Q.qstar - Q.surplus q) / (Q.qstar - q) :=
        div_pos (by linarith) (by linarith)
      linarith
    · have := (epsPrefs_smooth hS h).deriv_u_qstar
      change deriv (fun q => ε * P.u q) Q.qstar = deriv P.c Q.qstar at this
      rw [deriv_const_mul_field, ← heq] at this
      linarith
  · intro hlt
    have hs := hconc.le_slope_of_hasDerivAt (Set.mem_Ici.mpr Q.qstar_pos.le)
      (Set.mem_Ici.mpr hq.le) hlt hd
    rw [slope_def_field] at hs
    have hsl : Q.surplus q < Q.surplus Q.qstar := Q.surplus_lt_qstar hq.le hlt.ne'
    have : (Q.surplus q - Q.surplus Q.qstar) / (q - Q.qstar) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith

/-- Nosal and Rocheteau (2011), p. 105: the sign of `ε u'(q) − c'(q)` at `q > 0` locates `q*_ε`:
it is positive iff `q < q*_ε`. -/
theorem foc_pos_iff (hS : P.Smooth) {ε q : ℝ} (h : HasRoot P ε) (hq : 0 < q) :
    0 < ε * deriv P.u q - deriv P.c q ↔ q < qstarEps P ε := by
  have hn := foc_neg_iff hS h hq
  have he := qstarEps_foc hS h hq
  constructor
  · intro hpos
    rcases lt_trichotomy q (qstarEps P ε) with hlt | heq | hgt
    · exact hlt
    · have := he.mpr heq; linarith
    · have := hn.mpr hgt; linarith
  · intro hlt
    rcases lt_trichotomy (ε * deriv P.u q - deriv P.c q) 0 with hneg | hz | hp
    · exact absurd (hn.mp hneg) (not_lt.mpr hlt.le)
    · have := he.mp (by linarith); linarith
    · exact hp

/-- Nosal and Rocheteau (2011), pp. 105–106 (inefficiency 2, "no trade"): a buyer with
`0 < ε < ε_R(φ)` does not trade although a trade with positive surplus exists. -/
theorem no_trade_inefficiency {φ ε : ℝ} (hφ : 0 < φ) (hε : 0 < ε) (hlt : ε < epsR P φ) :
    ε * ucinv P φ - φ < 0 ∧ ∃ q, 0 < q ∧ 0 < ε * P.u q - P.c q := by
  refine ⟨?_, (planner_trades_iff hε.le).mpr hε⟩
  by_contra hge
  exact absurd ((surplus_nonneg_iff hφ).mp (not_lt.mp hge)) (not_le.mpr hlt)

/-- Nosal and Rocheteau (2011), p. 105 (inefficiency 3, "too much trade"): at `ε = ε_R(φ)`,
`ε_R u(q) − c(q) = 0` for the traded `q = c⁻¹(φ)`, while `ε_R u(q*_{ε_R}) − c(q*_{ε_R}) > 0` and
`q*_{ε_R} < q`. -/
theorem too_much_trade_at_epsR {φ : ℝ} (hφ : 0 < φ) :
    HasRoot P (epsR P φ) ∧ epsR P φ * P.u (P.cinv φ) - P.c (P.cinv φ) = 0 ∧
      0 < epsR P φ * P.u (qstarEps P (epsR P φ)) - P.c (qstarEps P (epsR P φ)) ∧
      qstarEps P (epsR P φ) < P.cinv φ := by
  have he : P.c (P.cinv φ) = epsR P φ * P.u (P.cinv φ) := (epsR_eq_iff hφ).mp rfl
  have hR : HasRoot P (epsR P φ) := ⟨epsR_pos hφ, P.cinv φ, P.cinv_pos hφ, he⟩
  refine ⟨hR, by linarith, planner_surplus_pos hR, ?_⟩
  set Q := epsPrefs P (epsR P φ) hR
  have hbar : P.cinv φ = Q.qbar := Q.qbar_unique (P.cinv_pos hφ) he
  rw [qstarEps_eq hR, hbar]
  exact Q.qstar_lt_qbar

/-- Nosal and Rocheteau (2011), pp. 105–106 (Figure 5.3): for `ε` with a root, the equilibrium
quantity `c⁻¹(φ)` exceeds `q*_ε` ("too much trade") iff `ε < ε̃(φ)`. -/
theorem qstarEps_lt_iff (hS : P.Smooth) {φ ε : ℝ} (hφ : 0 < φ) (h : HasRoot P ε) :
    qstarEps P ε < P.cinv φ ↔ ε < epsTilde P φ := by
  have hq := P.cinv_pos hφ
  have hu := hS.deriv_u_pos hq
  rw [← foc_neg_iff hS h hq, epsTilde, lt_div_iff₀ hu, sub_neg]

/-- Nosal and Rocheteau (2011), p. 105 (inefficiency 4, "too little trade"): for `ε` with a root,
`c⁻¹(φ) < q*_ε` iff `ε > ε̃(φ)`. -/
theorem lt_qstarEps_iff (hS : P.Smooth) {φ ε : ℝ} (hφ : 0 < φ) (h : HasRoot P ε) :
    P.cinv φ < qstarEps P ε ↔ epsTilde P φ < ε := by
  have hq := P.cinv_pos hφ
  have hu := hS.deriv_u_pos hq
  rw [← foc_pos_iff hS h hq, epsTilde, div_lt_iff₀ hu, sub_pos]

/-- Nosal and Rocheteau (2011), p. 106 (Figure 5.3): the too-much-trade region is nonempty:
`ε_R(φ) < ε̃(φ)`. -/
theorem epsR_lt_epsTilde (hS : P.Smooth) {φ : ℝ} (hφ : 0 < φ) : epsR P φ < epsTilde P φ := by
  obtain ⟨hR, -, -, hlt⟩ := too_much_trade_at_epsR (P := P) hφ
  exact (qstarEps_lt_iff hS hφ hR).mp hlt

end Planner

/-! ### Welfare -/

namespace Welfare

variable (P : DMPrefs) (μ : Measure ℝ)

/-- Nosal and Rocheteau (2011), p. 104: social welfare
`W = σ(1 − β)⁻¹ M ∫_{ε_R}^∞ [ε u(q_ε) − c(q_ε)] dF(ε)`, with `q_ε = c⁻¹(φ)` and `ε_R = ε_R(φ)`. -/
noncomputable def welfare (β σ M φ : ℝ) : ℝ :=
  σ * (1 - β)⁻¹ * M * ∫ ε in Set.Ici (epsR P φ), (ε * P.u (P.cinv φ) - P.c (P.cinv φ)) ∂μ

variable {P μ}

/-- Nosal and Rocheteau (2011), p. 104: at a solution of (5.5), `W = M rφ / (1 − β)`. -/
theorem welfare_eq {r β σ M φ : ℝ} (hφ : 0 < φ) (h : Eq55 P μ r σ φ) :
    welfare P μ β σ M φ = M * (r * φ) / (1 - β) := by
  unfold welfare
  rw [P.c_cinv hφ.le]
  unfold Eq55 ucinv at h
  rw [h]
  ring

/-- Nosal and Rocheteau (2011), p. 104: "an increase in `M` raises welfare": with `φ > 0` solving
(5.5) (which does not depend on `M`), `W` is strictly increasing in `M ∈ (0, 1)`. -/
theorem welfare_strictMonoOn {r β σ φ : ℝ} (hr : 0 < r) (hβ : β < 1) (hφ : 0 < φ)
    (h : Eq55 P μ r σ φ) : StrictMonoOn (fun M => welfare P μ β σ M φ) (Set.Ioo 0 1) := by
  intro M₁ _ M₂ _ hlt
  simp only [welfare_eq hφ h]
  have hb : 0 < 1 - β := by linarith
  have hrφ : 0 < r * φ := mul_pos hr hφ
  exact div_lt_div_of_pos_right (by nlinarith) hb

end Welfare

/-! ### Instances and the counterexample -/

namespace Instances

open NosalRocheteau.Environment.Examples NosalRocheteau.PropertiesOfMoney.Reservation.Planner

/-- Nosal and Rocheteau (2011), p. 104: with `u = 2√q`, `c = q`, `c/u = √q/2` is unbounded, so
every `k > 0` is `c(q)/u(q)` at `q = 4k²` (`AllRoots`). -/
theorem sqrtLinear_allRoots : AllRoots sqrtLinear := by
  intro k hk
  refine ⟨4 * k ^ 2, by positivity, ?_⟩
  change 4 * k ^ 2 = k * (2 * Real.sqrt (4 * k ^ 2))
  rw [show 4 * k ^ 2 = (2 * k) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

/-- Nosal and Rocheteau (2011), p. 105: with `u = 2√q`, `c = q`, `q*_ε = ε²`. -/
theorem sqrtLinear_qstarEps {ε : ℝ} (hε : 0 < ε) : qstarEps sqrtLinear ε = ε ^ 2 := by
  refine (eq_qstarEps (hasRoot_of_allRoots sqrtLinear_allRoots hε) (by positivity)
    (fun q (hq : 0 ≤ q) => ?_)).symm
  change ε * (2 * Real.sqrt q) - q ≤ ε * (2 * Real.sqrt (ε ^ 2)) - ε ^ 2
  rw [Real.sqrt_sq hε.le]
  have := Real.sq_sqrt hq
  nlinarith [sq_nonneg (Real.sqrt q - ε)]

/-- Nosal and Rocheteau (2011), p. 104 (counterexample preferences): `u(q) = q + 2√q`,
`c(q) = 2q` satisfy the standing assumptions, but `c/u < 2` is bounded. -/
noncomputable def boundedPrefs : DMPrefs where
  u q := q + 2 * Real.sqrt q
  c q := 2 * q
  u_zero := by simp
  c_zero := by simp
  u_strictMonoOn := by
    intro x (hx : 0 ≤ x) y _ hxy
    have := Real.sqrt_le_sqrt hxy.le
    simp only
    linarith
  u_strictConcaveOn := (concaveOn_id (convex_Ici 0)).add_strictConcaveOn
    (strictConcaveOn_const_mul two_pos Real.strictConcaveOn_sqrt)
  c_strictMonoOn := fun _ _ _ _ h => by simp only; linarith
  c_convexOn := convexOn_const_mul two_pos (convexOn_id (convex_Ici 0))
  u_continuousOn := (continuous_id.add (continuous_const.mul Real.continuous_sqrt)).continuousOn
  c_continuousOn := (continuous_const.mul continuous_id).continuousOn
  u_inada := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).add_atTop
      ((tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_nhdsGT).const_mul_atTop two_pos)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have hs := Real.sqrt_pos.mpr hq
    have hqq := Real.mul_self_sqrt hq.le
    simp only [Function.comp_apply]
    field_simp
    linarith
  exists_crossing := ⟨4, by norm_num, by
    change 2 * (4 : ℝ) = 4 + 2 * Real.sqrt 4
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num⟩

/-- Nosal and Rocheteau (2011), p. 104 (counterexample): for `boundedPrefs`, `ε_R(φ) < 2` for
every `φ > 0`. -/
theorem boundedPrefs_epsR_lt_two {φ : ℝ} (hφ : 0 < φ) : epsR boundedPrefs φ < 2 := by
  rw [epsR_eq_c_div_u hφ.le]
  have hq := boundedPrefs.cinv_pos hφ
  have hu := boundedPrefs.u_pos hq
  rw [div_lt_iff₀ hu]
  change 2 * boundedPrefs.cinv φ < 2 * (boundedPrefs.cinv φ + 2 * Real.sqrt (boundedPrefs.cinv φ))
  have := Real.sqrt_pos.mpr hq
  linarith

/-- Nosal and Rocheteau (2011), p. 104 (correction, counterexample to the implicit existence
claim): with `u = q + 2√q`, `c = 2q`, `ε ≡ 4` and `r = σ = 1`, the reservation equation (5.8) has
the unique root `ε_R = 2`, but no `φ > 0` solves (5.5): there is no monetary equilibrium. -/
theorem no_monetary_eq_counterexample :
    Eq58 (Measure.dirac (4 : ℝ)) 1 1 2 ∧
      ¬ ∃ φ, 0 < φ ∧ Eq55 boundedPrefs (Measure.dirac (4 : ℝ)) 1 1 φ := by
  refine ⟨?_, ?_⟩
  · rw [eq58_iff_tailInt, tailInt_dirac]; norm_num
  · rintro ⟨φ, hφ, h⟩
    rw [eq55_iff_eq58 hφ, eq58_iff_tailInt, tailInt_dirac] at h
    have hlt := boundedPrefs_epsR_lt_two hφ
    have hpos := epsR_pos (P := boundedPrefs) hφ
    rw [max_eq_left (by linarith)] at h
    linarith

end Instances

end NosalRocheteau.PropertiesOfMoney.Reservation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Indivisible money and lotteries

Nosal and Rocheteau (2011), Chapter 5 "Properties of Money", Section 5.1.2 "Indivisible Money and
Lotteries", eqs. (5.10)–(5.14), pp. 107–109.

A buyer with one indivisible unit of money offers `(q_ε, ς_ε)`: the seller produces `q_ε` and
receives the unit with probability `ς_ε`. The offer problem (5.10) is the take-it-or-leave-it
problem of Ch 4 for the preferences `(ε u, c)` (`Planner.epsPrefs`) with real balances `φ`, so its
solution is `q_ε = min(q*_ε, c⁻¹(φ))`, `ς_ε = c(q_ε)/φ` (`lottery_isMaxOn`, `lottery_unique`):
buyers trade in every match and never too much (`lotQ_pos`, `lotQ_le_qstarEps`).

The match surplus `S(ε, φ) = ε u(q_ε) − c(q_ε)` is nondecreasing in `ε`, nondecreasing and concave
in `φ`; its expectation `L(φ) = ∫ S(ε, φ) dF(ε)` is the right side of (5.12). Throughout,
`AllRoots P` (every `k > 0` is a value of `c/u`, true for `u = 2√q`, `c = q`) makes `q*_ε` exist
for every `ε > 0`.

Main results: (5.11) ⇔ (5.12) (`eq511_iff_eq512`); the split (5.13) at the satiation set
`{ε : c(q*_ε) ≤ φ}`, a lower set of shocks (`L_eq_split`, `isLowerSet_satiated`); `L` is
nondecreasing, concave and continuous, with `L(φ)/φ → ∞` at `0⁺` (`L_monotoneOn`, `L_concaveOn`,
`L_continuousOn`, `tendsto_L_div`); (5.13) has a unique solution `φ > 0` (`existsUnique_eq512`);
and with `ε ≡ 1`, (5.14) holds and `q = q*` iff `c(q*) ≤ σ/(r+σ) u(q*)` (`eq514_iff`,
`lotQ_eq_qstar_iff`).

Correction. The book says the right side of (5.13) is strictly increasing in `φ`. It is
nondecreasing and concave (which is all the uniqueness argument needs) but not strictly
increasing when the support of `F` is bounded: with `ε ≡ 1`, `u = 2√q`, `c = q` it is constant
for `φ ≥ c(q*) = 1`, as Figure 5.4 itself shows (`L_not_strictMono`).
-/

namespace NosalRocheteau.PropertiesOfMoney.Lotteries

open MeasureTheory Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.PropertiesOfMoney.Reservation
open NosalRocheteau.PropertiesOfMoney.Reservation.Rule
open NosalRocheteau.PropertiesOfMoney.Reservation.Shock
open NosalRocheteau.PropertiesOfMoney.Reservation.Value
open NosalRocheteau.PropertiesOfMoney.Reservation.Planner

/-! ### The lottery offer (5.10) -/

namespace Offer

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 107: the quantity of the lottery offer,
`q_ε = min(q*_ε, c⁻¹(φ))`. -/
noncomputable def lotQ (ε φ : ℝ) : ℝ := min (qstarEps P ε) (P.cinv φ)

/-- Nosal and Rocheteau (2011), p. 107: the probability of transferring the unit of money,
`ς_ε = c(q_ε)/φ`. -/
noncomputable def lotProb (ε φ : ℝ) : ℝ := P.c (lotQ P ε φ) / φ

/-- Nosal and Rocheteau (2011), eq. (5.10), p. 107: the constraints of the lottery offer
`(q, ς)`: `q ≥ 0`, `−c(q) + ςφ = 0`, `0 ≤ ς ≤ 1`. -/
def LotFeasible (φ : ℝ) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ P.c p.1 = p.2 * φ

/-- Nosal and Rocheteau (2011), eq. (5.10), p. 107: the buyer's expected surplus
`ε u(q) − ςφ`. -/
def lotObj (ε φ : ℝ) (p : ℝ × ℝ) : ℝ := ε * P.u p.1 - p.2 * φ

variable {P}

/-- Nosal and Rocheteau (2011), p. 107: the inverse cost of `(ε u, c)` is `c⁻¹`. -/
theorem epsPrefs_cinv {ε : ℝ} (h : HasRoot P ε) : (epsPrefs P ε h).cinv = P.cinv := rfl

/-- Nosal and Rocheteau (2011), p. 107: `q_ε` is the take-it-or-leave-it quantity of `(ε u, c)`
at real balances `φ`. -/
theorem lotQ_eq_tq {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 ≤ φ) :
    lotQ P ε φ = tq (epsPrefs P ε h) φ := by
  rw [tq_eq_min hφ, epsPrefs_cinv, lotQ, qstarEps_eq h]

/-- Nosal and Rocheteau (2011), eq. (5.10), p. 107: `(q_ε, ς_ε)` solves the lottery offer problem
(5.10). -/
theorem lottery_isMaxOn {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 < φ) :
    LotFeasible P φ (lotQ P ε φ, lotProb P ε φ) ∧
      IsMaxOn (lotObj P ε φ) {p | LotFeasible P φ p} (lotQ P ε φ, lotProb P ε φ) := by
  set Q := epsPrefs P ε h
  obtain ⟨hfe, hmax⟩ := tioli_isMaxOn (P := Q) hφ.le
  rw [← lotQ_eq_tq h hφ.le] at hfe hmax
  have hc : P.c (lotQ P ε φ) = lotProb P ε φ * φ := by
    rw [lotProb, div_mul_cancel₀ _ hφ.ne']
  refine ⟨⟨hfe.1, div_nonneg (P.c_nonneg hfe.1) hφ.le,
    (div_le_one hφ).mpr hfe.2.2, hc⟩, fun p hp => ?_⟩
  obtain ⟨hq, hs0, hs1, hcp⟩ := hp
  have hfeas : Feasible (P := Q) φ (p.1, p.2 * φ) :=
    ⟨hq, hcp.le, by nlinarith⟩
  have := hmax hfeas
  simp only [Set.mem_ofPred_eq] at this
  change ε * P.u p.1 - p.2 * φ ≤ ε * P.u (lotQ P ε φ) - lotProb P ε φ * φ
  rw [← hc]
  exact this

/-- Nosal and Rocheteau (2011), eq. (5.10), p. 107: the solution of (5.10) is unique. -/
theorem lottery_unique {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 < φ) {p : ℝ × ℝ}
    (hp : LotFeasible P φ p) (hge : lotObj P ε φ (lotQ P ε φ, lotProb P ε φ) ≤ lotObj P ε φ p) :
    p = (lotQ P ε φ, lotProb P ε φ) := by
  set Q := epsPrefs P ε h
  obtain ⟨hq, hs0, hs1, hcp⟩ := hp
  have hc : P.c (lotQ P ε φ) = lotProb P ε φ * φ := by
    rw [lotProb, div_mul_cancel₀ _ hφ.ne']
  have hfeas : Feasible (P := Q) φ (p.1, p.2 * φ) := ⟨hq, hcp.le, by nlinarith⟩
  have key := tioli_unique (P := Q) hφ.le hfeas (by
    rw [← lotQ_eq_tq h hφ.le]
    change ε * P.u (lotQ P ε φ) - P.c (lotQ P ε φ) ≤ ε * P.u p.1 - p.2 * φ
    rw [hc]
    exact hge)
  rw [← lotQ_eq_tq h hφ.le] at key
  simp only [Prod.mk.injEq] at key
  ext
  · exact key.1
  · change p.2 = P.c (lotQ P ε φ) / φ
    rw [eq_div_iff hφ.ne']
    exact key.2

/-- Nosal and Rocheteau (2011), p. 107: if `c(q*_ε) ≤ φ`, then `q_ε = q*_ε` and
`ς_ε = c(q*_ε)/φ`. -/
theorem lotQ_of_le {ε φ : ℝ} (h : HasRoot P ε) (hle : P.c (qstarEps P ε) ≤ φ) :
    lotQ P ε φ = qstarEps P ε ∧ lotProb P ε φ = P.c (qstarEps P ε) / φ := by
  have hq : qstarEps P ε ≤ P.cinv φ := by
    rw [← P.cinv_c (qstarEps_pos h).le]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg (qstarEps_pos h).le))
      (Set.mem_Ici.mpr ((P.c_nonneg (qstarEps_pos h).le).trans hle)) hle
  have he : lotQ P ε φ = qstarEps P ε := min_eq_left hq
  exact ⟨he, by rw [lotProb, he]⟩

/-- Nosal and Rocheteau (2011), p. 107: if `c(q*_ε) > φ`, then `q_ε = c⁻¹(φ)` and `ς_ε = 1`. -/
theorem lotQ_of_lt {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 < φ) (hlt : φ < P.c (qstarEps P ε)) :
    lotQ P ε φ = P.cinv φ ∧ lotProb P ε φ = 1 := by
  have hq : P.cinv φ < qstarEps P ε := (P.cinv_lt_iff hφ.le (qstarEps_pos h).le).mpr hlt
  have he : lotQ P ε φ = P.cinv φ := min_eq_right hq.le
  exact ⟨he, by rw [lotProb, he, P.c_cinv hφ.le, div_self hφ.ne']⟩

/-- Nosal and Rocheteau (2011), p. 107: with lotteries buyers trade in all matches (`ε_R = 0`). -/
theorem lotQ_pos {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 < φ) : 0 < lotQ P ε φ :=
  lt_min (qstarEps_pos h) (P.cinv_pos hφ)

/-- Nosal and Rocheteau (2011), p. 107: with lotteries buyers never trade too much,
`q_ε ≤ q*_ε`. -/
theorem lotQ_le_qstarEps (ε φ : ℝ) : lotQ P ε φ ≤ qstarEps P ε := min_le_left _ _

end Offer

open NosalRocheteau.PropertiesOfMoney.Lotteries.Offer

/-! ### The match surplus and its expectation -/

namespace Surplus

variable (P : DMPrefs) (μ : Measure ℝ)

/-- Nosal and Rocheteau (2011), eq. (5.12), p. 108: the match surplus
`S(ε, φ) = ε u(q_ε) − c(q_ε)`. -/
noncomputable def lotS (ε φ : ℝ) : ℝ := ε * P.u (lotQ P ε φ) - P.c (lotQ P ε φ)

/-- Nosal and Rocheteau (2011), eq. (5.12), p. 108: the expected match surplus
`L(φ) = ∫_0^∞ [ε u(q_ε) − c(q_ε)] dF(ε)`. -/
noncomputable def L (φ : ℝ) : ℝ := ∫ ε, lotS P ε φ ∂μ

variable {P μ}

/-- Nosal and Rocheteau (2011), p. 105: `q*_ε = 0` when `HasRoot P ε` fails (e.g. `ε ≤ 0`). -/
theorem qstarEps_of_not {ε : ℝ} (h : ¬ HasRoot P ε) : qstarEps P ε = 0 := by
  unfold qstarEps
  split_ifs
  rfl

/-- Nosal and Rocheteau (2011), p. 105: `q*_ε ≥ 0`. -/
theorem qstarEps_nonneg (ε : ℝ) : 0 ≤ qstarEps P ε := by
  by_cases h : HasRoot P ε
  · exact (qstarEps_pos h).le
  · rw [qstarEps_of_not h]

/-- Nosal and Rocheteau (2011), p. 107: `q_ε ≥ 0`. -/
theorem lotQ_nonneg (ε φ : ℝ) : 0 ≤ lotQ P ε φ :=
  le_min (qstarEps_nonneg ε) (P.cinv_nonneg φ)

/-- Nosal and Rocheteau (2011), p. 108: for `ε ≤ 0` the match surplus is `0`. -/
theorem lotS_of_nonpos {ε φ : ℝ} (hε : ε ≤ 0) : lotS P ε φ = 0 := by
  have h0 : qstarEps P ε = 0 := qstarEps_of_not fun h => absurd h.1 (not_lt.mpr hε)
  have hq : lotQ P ε φ = 0 := by rw [lotQ, h0]; exact min_eq_left (P.cinv_nonneg φ)
  rw [lotS, hq, P.u_zero, P.c_zero]; ring

/-- Nosal and Rocheteau (2011), p. 108: the match surplus is the take-it-or-leave-it surplus of
`(ε u, c)` at real balances `φ ≥ 0`. -/
theorem lotS_eq_tS {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 ≤ φ) :
    lotS P ε φ = tS (epsPrefs P ε h) φ := by
  rw [tS_eq_surplus, ← lotQ_eq_tq h hφ]; rfl

/-- Nosal and Rocheteau (2011), p. 108: for `ε > 0` with a root, the offer `(c⁻¹(φ), 1)` is
feasible, so `S(ε, φ) ≥ ε u∘c⁻¹(φ) − φ`. -/
theorem lotS_ge_of_hasRoot {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 ≤ φ) :
    ε * ucinv P φ - φ ≤ lotS P ε φ := by
  set Q := epsPrefs P ε h
  have hmax := (tioli_isMaxOn (P := Q) hφ).2
    (show Feasible (P := Q) φ (P.cinv φ, φ) from ⟨P.cinv_nonneg φ, (P.c_cinv hφ).le, le_rfl⟩)
  simp only [Set.mem_ofPred_eq] at hmax
  rw [lotS, lotQ_eq_tq h hφ]
  exact hmax

/-- Nosal and Rocheteau (2011), p. 108: `S(ε, φ) ≥ 0` for `φ ≥ 0`. -/
theorem lotS_nonneg (ε : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : 0 ≤ lotS P ε φ := by
  by_cases h : HasRoot P ε
  · set Q := epsPrefs P ε h
    have hmax := (tioli_isMaxOn (P := Q) hφ).2
      (show Feasible (P := Q) φ (0, 0) from ⟨le_rfl, by change P.c 0 ≤ 0; rw [P.c_zero], hφ⟩)
    simp only [Set.mem_ofPred_eq] at hmax
    rw [lotS, lotQ_eq_tq h hφ]
    change Q.u 0 - 0 ≤ ε * P.u (tq Q φ) - P.c (tq Q φ) at hmax
    rw [Q.u_zero] at hmax
    linarith
  · have h0 : qstarEps P ε = 0 := qstarEps_of_not h
    have hq : lotQ P ε φ = 0 := by rw [lotQ, h0]; exact min_eq_left (P.cinv_nonneg φ)
    rw [lotS, hq, P.u_zero, P.c_zero]; simp

/-- Nosal and Rocheteau (2011), p. 108: `S(ε, φ) ≤ ε u∘c⁻¹(φ)` for `ε ≥ 0`. -/
theorem lotS_le {ε φ : ℝ} (hε : 0 ≤ ε) : lotS P ε φ ≤ ε * ucinv P φ := by
  have hq0 : 0 ≤ lotQ P ε φ := lotQ_nonneg ε φ
  have hu : P.u (lotQ P ε φ) ≤ ucinv P φ :=
    P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq0) (Set.mem_Ici.mpr (P.cinv_nonneg φ))
      (min_le_right _ _)
  have := P.c_nonneg hq0
  rw [lotS]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 108: under `AllRoots`, `S(ε, φ) ≥ ε u∘c⁻¹(φ) − φ` for every
`ε` and `φ ≥ 0`. -/
theorem lotS_ge (hA : AllRoots P) (ε : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    ε * ucinv P φ - φ ≤ lotS P ε φ := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [lotS_of_nonpos hε]
    have := P.u_nonneg (P.cinv_nonneg φ)
    change ε * P.u (P.cinv φ) - φ ≤ 0
    nlinarith
  · exact lotS_ge_of_hasRoot (hasRoot_of_allRoots hA hε) hφ

/-- Nosal and Rocheteau (2011), p. 108: under `AllRoots`, `S(ε, φ)` is nondecreasing in `ε`. -/
theorem lotS_mono_eps (hA : AllRoots P) {φ : ℝ} (hφ : 0 ≤ φ) :
    Monotone fun ε => lotS P ε φ := by
  intro ε₁ ε₂ hle
  rcases le_or_gt ε₁ 0 with h₁ | h₁
  · simp only [lotS_of_nonpos h₁]; exact lotS_nonneg ε₂ hφ
  · have hr₂ := hasRoot_of_allRoots hA (h₁.trans_le hle)
    set Q := epsPrefs P ε₂ hr₂
    have hq0 : 0 ≤ lotQ P ε₁ φ := lotQ_nonneg ε₁ φ
    have hfe : Feasible (P := Q) φ (lotQ P ε₁ φ, P.c (lotQ P ε₁ φ)) := by
      refine ⟨hq0, le_rfl, ?_⟩
      have : lotQ P ε₁ φ ≤ P.cinv φ := min_le_right _ _
      exact (P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq0)
        (Set.mem_Ici.mpr (P.cinv_nonneg φ)) this).trans (P.c_cinv hφ).le
    have hmax := (tioli_isMaxOn (P := Q) hφ).2 hfe
    simp only [Set.mem_ofPred_eq] at hmax
    change ε₂ * P.u (lotQ P ε₁ φ) - P.c (lotQ P ε₁ φ) ≤
      ε₂ * P.u (tq Q φ) - P.c (tq Q φ) at hmax
    rw [← lotQ_eq_tq hr₂ hφ] at hmax
    have hu := P.u_nonneg hq0
    simp only [lotS]
    nlinarith

/-- Nosal and Rocheteau (2011), p. 108: without a root (`ε ≤ 0`) there is no surplus. -/
theorem lotS_of_not {ε φ : ℝ} (h : ¬ HasRoot P ε) : lotS P ε φ = 0 := by
  have hq : lotQ P ε φ = 0 := by
    rw [lotQ, qstarEps_of_not h]; exact min_eq_left (P.cinv_nonneg φ)
  rw [lotS, hq, P.u_zero, P.c_zero]; ring

/-- Nosal and Rocheteau (2011), p. 108: `S(ε, 0) = 0`. -/
theorem lotS_zero (ε : ℝ) : lotS P ε 0 = 0 := by
  have hq : lotQ P ε 0 = 0 := by
    rw [lotQ, P.cinv_zero]; exact min_eq_right (qstarEps_nonneg ε)
  rw [lotS, hq, P.u_zero, P.c_zero]; ring

/-- Nosal and Rocheteau (2011), p. 108 (Figure 5.4): `S(ε, φ)` is nondecreasing in `φ ≥ 0`. -/
theorem lotS_monotoneOn (ε : ℝ) : MonotoneOn (lotS P ε) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  by_cases h : HasRoot P ε
  · set Q := epsPrefs P ε h
    have hfe : Feasible (P := Q) y (tq Q x, Q.c (tq Q x)) :=
      ⟨tq_nonneg x, le_rfl, (c_tq_le (P := Q) hx).trans hxy⟩
    have hmax := (tioli_isMaxOn (P := Q) hy).2 hfe
    simp only [Set.mem_ofPred_eq] at hmax
    rw [lotS_eq_tS h hx, lotS_eq_tS h hy, tS_eq_surplus, tS_eq_surplus]
    exact hmax
  · rw [lotS_of_not h, lotS_of_not h]

/-- Nosal and Rocheteau (2011), p. 108 (T5.7): `S(ε, φ)` is concave in `φ ≥ 0` (Ch 4,
`tS_concaveOn`). -/
theorem lotS_concaveOn (ε : ℝ) : ConcaveOn ℝ (Set.Ici 0) (lotS P ε) := by
  by_cases h : HasRoot P ε
  · exact (tS_concaveOn (P := epsPrefs P ε h)).congr fun φ hφ => (lotS_eq_tS h hφ).symm
  · exact (concaveOn_const (c := (0 : ℝ)) (convex_Ici 0)).congr fun φ _ => (lotS_of_not h).symm

/-- Nosal and Rocheteau (2011), p. 108: `ε ↦ S(ε, φ)` is measurable (it is monotone). -/
theorem lotS_measurable (hA : AllRoots P) {φ : ℝ} (hφ : 0 ≤ φ) :
    Measurable fun ε => lotS P ε φ :=
  (lotS_mono_eps hA hφ).measurable

/-- Nosal and Rocheteau (2011), eq. (5.12), p. 108: `S(·, φ)` is integrable
(`0 ≤ S(ε, φ) ≤ ε u∘c⁻¹(φ)`). -/
theorem integrable_lotS (F : ShockDist μ) (hA : AllRoots P) {φ : ℝ} (hφ : 0 ≤ φ) :
    Integrable (fun ε => lotS P ε φ) μ := by
  refine Integrable.mono' (F.integrable.abs.mul_const (ucinv P φ))
    (lotS_measurable hA hφ).aestronglyMeasurable ?_
  filter_upwards [F.nonneg] with ε hε
  rw [Real.norm_eq_abs, abs_of_nonneg (lotS_nonneg ε hφ), abs_of_nonneg hε]
  exact lotS_le hε

/-- Nosal and Rocheteau (2011), p. 108 (Figure 5.4): `L(0) = 0`. -/
theorem L_zero : L P μ 0 = 0 := by simp [L, lotS_zero]

/-- Nosal and Rocheteau (2011), p. 108: `L(φ) ≥ 0`. -/
theorem L_nonneg {φ : ℝ} (hφ : 0 ≤ φ) : 0 ≤ L P μ φ :=
  integral_nonneg fun ε => lotS_nonneg ε hφ

/-- Nosal and Rocheteau (2011), p. 108: `L(φ) ≤ ε^e u∘c⁻¹(φ)`. -/
theorem L_le (F : ShockDist μ) (hA : AllRoots P) {φ : ℝ} (hφ : 0 ≤ φ) :
    L P μ φ ≤ (∫ ε, ε ∂μ) * ucinv P φ := by
  rw [← integral_mul_const]
  refine integral_mono_ae (integrable_lotS F hA hφ) (F.integrable.mul_const _) ?_
  filter_upwards [F.nonneg] with ε hε
  exact lotS_le hε

/-- Nosal and Rocheteau (2011), p. 108: `L(φ) ≥ ε^e u∘c⁻¹(φ) − φ` (offer `(c⁻¹(φ), 1)` in every
match). -/
theorem L_ge (F : ShockDist μ) (hA : AllRoots P) {φ : ℝ} (hφ : 0 ≤ φ) :
    (∫ ε, ε ∂μ) * ucinv P φ - φ ≤ L P μ φ := by
  have := F.isProb
  have hi : Integrable (fun ε => ε * ucinv P φ - φ) μ :=
    (F.integrable.mul_const _).sub (integrable_const φ)
  have h := integral_mono hi (integrable_lotS F hA hφ) fun ε => lotS_ge hA ε hφ
  rwa [integral_sub (F.integrable.mul_const _) (integrable_const φ), integral_mul_const,
    integral_const, probReal_univ, one_smul] at h

/-- Nosal and Rocheteau (2011), p. 108 (T5.7): the right side of (5.13) is nondecreasing in
`φ`. -/
theorem L_monotoneOn (F : ShockDist μ) (hA : AllRoots P) : MonotoneOn (L P μ) (Set.Ici 0) :=
  fun _ hx _ hy hxy => integral_mono (integrable_lotS F hA hx) (integrable_lotS F hA hy)
    fun ε => lotS_monotoneOn ε hx hy hxy

/-- Nosal and Rocheteau (2011), p. 108 (T5.7): the right side of (5.13) is concave in `φ`. -/
theorem L_concaveOn (F : ShockDist μ) (hA : AllRoots P) : ConcaveOn ℝ (Set.Ici 0) (L P μ) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hm : a • x + b • y ∈ Set.Ici (0 : ℝ) := convex_Ici 0 hx hy ha hb hab
  simp only [smul_eq_mul, L]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_lotS F hA hx).const_mul a) ((integrable_lotS F hA hy).const_mul b)]
  refine integral_mono (((integrable_lotS F hA hx).const_mul a).add
    ((integrable_lotS F hA hy).const_mul b)) (integrable_lotS F hA hm) fun ε => ?_
  have := (lotS_concaveOn (P := P) ε).2 hx hy ha hb hab
  simpa only [smul_eq_mul] using this

/-- Nosal and Rocheteau (2011), p. 108: `L` is continuous on `(0, ∞)` (it is concave). -/
theorem L_continuousOn_Ioi (F : ShockDist μ) (hA : AllRoots P) :
    ContinuousOn (L P μ) (Set.Ioi 0) := by
  have h := (L_concaveOn F hA).continuousOn_interior
  rwa [interior_Ici] at h

/-- Nosal and Rocheteau (2011), p. 108 (Figure 5.4): `L` is continuous on `[0, ∞)`. -/
theorem L_continuousOn (F : ShockDist μ) (hA : AllRoots P) :
    ContinuousOn (L P μ) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x)
  rcases hx.lt_or_eq with hx | hx
  · exact ((L_continuousOn_Ioi F hA).continuousAt (Ioi_mem_nhds hx)).continuousWithinAt
  · subst hx
    have hg : ContinuousWithinAt (ucinv P) (Set.Ici 0) 0 :=
      P.u_continuousOn.comp P.cinv_continuousOn (fun y _ => Set.mem_Ici.mpr (P.cinv_nonneg y))
        0 (Set.mem_Ici.mpr le_rfl)
    have hup : Tendsto (fun φ => (∫ ε, ε ∂μ) * ucinv P φ) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      have := hg.tendsto.const_mul (∫ ε, ε ∂μ)
      rwa [ucinv_zero, mul_zero] at this
    change Tendsto (L P μ) (𝓝[Set.Ici 0] 0) (𝓝 (L P μ 0))
    rw [L_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 ≤ φ) using L_nonneg hφ
    · filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 ≤ φ) using L_le F hA hφ

/-- Nosal and Rocheteau (2011), p. 108 (Figure 5.4): `L(φ)/φ → ∞` as `φ → 0⁺` (the right side
of (5.13) has infinite slope at `0`). -/
theorem tendsto_L_div (F : ShockDist μ) (hA : AllRoots P) :
    Tendsto (fun φ => L P μ φ / φ) (𝓝[>] 0) atTop := by
  have h := tendsto_atTop_add_const_right _ (-1)
    (P.tendsto_u_cinv_div.const_mul_atTop F.mean_pos)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
  have hge := L_ge F hA hφ.le
  have key : (∫ ε, ε ∂μ) * (P.u (P.cinv φ) / φ) + -1 =
      ((∫ ε, ε ∂μ) * ucinv P φ - φ) / φ := by
    rw [ucinv]; field_simp; ring
  rw [key]
  exact div_le_div_of_nonneg_right hge hφ.le

/-- Nosal and Rocheteau (2011), p. 108: under `AllRoots`, `K u∘c⁻¹(φ) < φ` for some `φ > 0`
(`u∘c⁻¹(φ)/φ → 0`). -/
theorem exists_gt_mul_ucinv (hA : AllRoots P) {K : ℝ} (hK : 0 < K) :
    ∃ φ, 0 < φ ∧ K * ucinv P φ < φ := by
  have hroot := hA K hK
  have hpos := (P.qhat_spec hroot).1
  set q := P.qhat K + 1
  have hq : 0 < q := by positivity
  have hlt : ¬ P.c q ≤ K * P.u q := by
    rw [P.c_le_mul_u_iff_le_qhat hq hroot]; linarith
  refine ⟨P.c q, P.c_pos hq, ?_⟩
  rw [ucinv, P.cinv_c hq.le]
  exact not_le.mp hlt

end Surplus

open NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus

/-! ### The value of money with lotteries: (5.11)–(5.14) -/

namespace Equilibrium

variable (P : DMPrefs) (μ : Measure ℝ)

/-- Nosal and Rocheteau (2011), eq. (5.11), p. 107: `rφ = σ ∫_0^∞ [ε u(q_ε) − ς_ε φ] dF(ε)`. -/
def Eq511 (r σ φ : ℝ) : Prop :=
  r * φ = σ * ∫ ε, (ε * P.u (lotQ P ε φ) - lotProb P ε φ * φ) ∂μ

/-- Nosal and Rocheteau (2011), eq. (5.12), p. 108: `rφ = σ ∫_0^∞ [ε u(q_ε) − c(q_ε)] dF(ε)`. -/
def Eq512 (r σ φ : ℝ) : Prop := r * φ = σ * L P μ φ

/-- Nosal and Rocheteau (2011), eq. (5.13), p. 108: the shocks at which the efficient quantity
is traded, `{ε : c(q*_ε) ≤ φ}` (the book's `ε ≤ ε̃`). -/
def satSet (φ : ℝ) : Set ℝ := {ε | P.c (qstarEps P ε) ≤ φ}

variable {P μ}

/-- Nosal and Rocheteau (2011), eqs. (5.11)–(5.12), p. 108: by the seller's participation
constraint `ς_ε φ = c(q_ε)`, (5.11) and (5.12) are the same equation. -/
theorem eq511_iff_eq512 {r σ φ : ℝ} (hφ : 0 < φ) : Eq511 P μ r σ φ ↔ Eq512 P μ r σ φ := by
  have h : (fun ε => ε * P.u (lotQ P ε φ) - lotProb P ε φ * φ) = fun ε => lotS P ε φ := by
    funext ε; rw [lotProb, div_mul_cancel₀ _ hφ.ne', lotS]
  rw [Eq511, Eq512, h, L]

/-- Nosal and Rocheteau (2011), eq. (5.13), p. 108: pointwise, `S(ε, φ)` is the efficient
surplus when `c(q*_ε) ≤ φ` and `ε u∘c⁻¹(φ) − φ` otherwise. -/
theorem lotS_eq_ite (ε : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    lotS P ε φ = if P.c (qstarEps P ε) ≤ φ then ε * P.u (qstarEps P ε) - P.c (qstarEps P ε)
      else ε * ucinv P φ - φ := by
  have h0 := qstarEps_nonneg (P := P) ε
  split_ifs with h
  · have hq : qstarEps P ε ≤ P.cinv φ := by
      rw [← P.cinv_c h0]
      exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg h0))
        (Set.mem_Ici.mpr hφ) h
    rw [lotS, lotQ, min_eq_left hq]
  · have hq : P.cinv φ < qstarEps P ε := (P.cinv_lt_iff hφ h0).mpr (not_le.mp h)
    rw [lotS, lotQ, min_eq_right hq.le, P.c_cinv hφ, ucinv]

/-- Nosal and Rocheteau (2011), p. 108 (Figure 5.3): under `AllRoots`, `q*_ε` is nondecreasing
on all of `ℝ`. -/
theorem qstarEps_monotone (hA : AllRoots P) : Monotone (qstarEps P) := by
  intro ε₁ ε₂ hle
  by_cases h₁ : HasRoot P ε₁
  · exact qstarEps_mono h₁ (hasRoot_of_allRoots hA (h₁.1.trans_le hle)) hle
  · rw [qstarEps_of_not h₁]; exact qstarEps_nonneg ε₂

/-- Nosal and Rocheteau (2011), p. 108: under `AllRoots`, `c(q*_ε)` is nondecreasing in `ε`. -/
theorem c_qstarEps_monotone (hA : AllRoots P) : Monotone fun ε => P.c (qstarEps P ε) :=
  fun _ _ hle => P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (qstarEps_nonneg _))
    (Set.mem_Ici.mpr (qstarEps_nonneg _)) (qstarEps_monotone hA hle)

/-- Nosal and Rocheteau (2011), p. 108: the efficient-trade shocks form a lower set, the book's
`[0, ε̃]`. -/
theorem isLowerSet_satiated (hA : AllRoots P) (φ : ℝ) : IsLowerSet (satSet P φ) :=
  fun _ _ hle h => (c_qstarEps_monotone hA hle).trans h

/-- Nosal and Rocheteau (2011), p. 108: the efficient-trade set is measurable. -/
theorem measurableSet_satSet (hA : AllRoots P) (φ : ℝ) : MeasurableSet (satSet P φ) :=
  measurableSet_le (c_qstarEps_monotone hA).measurable measurable_const

/-- Nosal and Rocheteau (2011), eq. (5.13), p. 108: the right side of (5.12) splits into the
efficient surplus on `{ε : c(q*_ε) ≤ φ}` and `ε u∘c⁻¹(φ) − φ` on its complement. -/
theorem L_eq_split (F : ShockDist μ) (hA : AllRoots P) {φ : ℝ} (hφ : 0 ≤ φ) :
    L P μ φ = (∫ ε in satSet P φ, (ε * P.u (qstarEps P ε) - P.c (qstarEps P ε)) ∂μ) +
      ∫ ε in (satSet P φ)ᶜ, (ε * ucinv P φ - φ) ∂μ := by
  rw [L, ← integral_add_compl (measurableSet_satSet hA φ) (integrable_lotS F hA hφ)]
  congr 1
  · refine setIntegral_congr_fun (measurableSet_satSet hA φ) fun ε hε => ?_
    have hε' : P.c (qstarEps P ε) ≤ φ := hε
    simp only [lotS_eq_ite ε hφ, hε', ↓reduceIte]
  · refine setIntegral_congr_fun (measurableSet_satSet hA φ).compl fun ε hε => ?_
    have hε' : ¬ P.c (qstarEps P ε) ≤ φ := hε
    simp only [lotS_eq_ite ε hφ, hε', ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 108 (T5.7): "(5.13) determines a unique `φ > 0`": the left
side is linear, the right side nondecreasing, concave, with infinite slope at `0` and slope
below `r/σ` for large `φ`. -/
theorem existsUnique_eq512 (F : ShockDist μ) (hA : AllRoots P) {r σ : ℝ} (hr : 0 < r)
    (hσ : 0 < σ) : ∃! φ, 0 < φ ∧ Eq512 P μ r σ φ := by
  set H : ℝ → ℝ := fun φ => σ * L P μ φ - r * φ with hH
  have hm := F.mean_pos
  have hsmall : ∀ᶠ φ in 𝓝[>] 0, 0 < H φ := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_L_div F hA).eventually_gt_atTop (r / σ)]
      with φ (hφ : 0 < φ) h
    rw [div_lt_div_iff₀ hσ hφ] at h
    simp only [hH]
    linarith
  obtain ⟨φ₁, hφ₁, hlt⟩ := exists_gt_mul_ucinv hA (K := σ * (∫ ε, ε ∂μ) / r) (by positivity)
  have hH₁ : H φ₁ < 0 := by
    have hle := L_le F hA hφ₁.le
    have h2 : σ * ((∫ ε, ε ∂μ) * ucinv P φ₁) < r * φ₁ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at hlt
      linarith
    simp only [hH]
    nlinarith
  have hroot_exists : ∃ φ, 0 < φ ∧ H φ = 0 := by
    obtain ⟨φs, ⟨hs0, hs1⟩, hHs⟩ :=
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hφ₁)).and hsmall).exists
    have hcont : ContinuousOn H (Set.Icc φs φ₁) :=
      ((continuousOn_const.mul ((L_continuousOn_Ioi F hA).mono fun x hx =>
        Set.mem_Ioi.mpr (hs0.trans_le hx.1))).sub (continuousOn_const.mul continuousOn_id))
    obtain ⟨φ, hφ, hφ0⟩ := intermediate_value_Icc' hs1.le hcont ⟨hH₁.le, hHs.le⟩
    exact ⟨φ, hs0.trans_le hφ.1, hφ0⟩
  have hiff : ∀ φ, Eq512 P μ r σ φ ↔ H φ = 0 := fun φ => by
    simp only [Eq512, hH]; constructor <;> intro h <;> linarith
  simp_rw [hiff]
  obtain ⟨φ, hφ, hφ0⟩ := hroot_exists
  refine ⟨φ, ⟨hφ, hφ0⟩, ?_⟩
  -- uniqueness by concavity of `H` and `H > 0` near `0`
  have huniq : ∀ a b, 0 < a → a < b → H a = 0 → H b = 0 → False := by
    intro a b ha hab hHa hHb
    obtain ⟨s, ⟨hs0, hs1⟩, hHs⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)).and hsmall).exists
    set t := (b - a) / (b - s)
    have hbs : 0 < b - s := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hbs
    have ht1 : 0 < 1 - t := by
      have : t < 1 := (div_lt_one hbs).mpr (by linarith)
      linarith
    have hpt : t * s + (1 - t) * b = a := by
      simp only [t]; field_simp; ring
    have hconc := (L_concaveOn F hA).2 (Set.mem_Ici.mpr hs0.le)
      (Set.mem_Ici.mpr (ha.trans hab).le) ht0.le ht1.le (by ring)
    simp only [smul_eq_mul, hpt] at hconc
    simp only [hH] at hHa hHb hHs
    have : t * (σ * L P μ s - r * s) ≤ 0 := by nlinarith
    nlinarith [mul_pos ht0 hHs]
  intro ψ ⟨hψ, hψ0⟩
  rcases lt_trichotomy ψ φ with h | h | h
  · exact (huniq ψ φ hψ h hψ0 hφ0).elim
  · exact h
  · exact (huniq φ ψ hφ h hφ0 hψ0).elim

/-- Nosal and Rocheteau (2011), p. 108 (correction): the right side of (5.13) is not strictly
increasing: with `ε ≡ 1`, `u = 2√q`, `c = q`, `L(1) = L(2) = 1` (Figure 5.4 is flat beyond
`c(q*) = 1`). -/
theorem L_not_strictMono :
    L Examples.sqrtLinear (Measure.dirac (1 : ℝ)) 1 = 1 ∧
      L Examples.sqrtLinear (Measure.dirac (1 : ℝ)) 2 = 1 ∧
      ¬ StrictMonoOn (L Examples.sqrtLinear (Measure.dirac (1 : ℝ))) (Set.Ioi 0) := by
  have hq : qstarEps Examples.sqrtLinear 1 = 1 := by
    rw [Instances.sqrtLinear_qstarEps one_pos]; norm_num
  have hval : ∀ φ : ℝ, 1 ≤ φ → L Examples.sqrtLinear (Measure.dirac (1 : ℝ)) φ = 1 := by
    intro φ hφ
    rw [L, integral_dirac, lotS_eq_ite 1 (by linarith), hq]
    have hc : Examples.sqrtLinear.c 1 = 1 := rfl
    simp only [hc, hφ, ↓reduceIte]
    change 1 * (2 * Real.sqrt 1) - 1 = 1
    rw [Real.sqrt_one]; norm_num
  refine ⟨hval 1 le_rfl, hval 2 (by norm_num), fun hmono => ?_⟩
  have := hmono (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr two_pos) one_lt_two
  rw [hval 1 le_rfl, hval 2 (by norm_num)] at this
  exact lt_irrefl _ this

/-- Nosal and Rocheteau (2011), p. 109: `HasRoot P 1` (the crossing `q̄`). -/
theorem hasRoot_one : HasRoot P 1 := ⟨one_pos, P.qbar, P.qbar_pos, by rw [one_mul, P.c_qbar]⟩

/-- Nosal and Rocheteau (2011), p. 109: `q*_1 = q*`. -/
theorem qstarEps_one : qstarEps P 1 = P.qstar :=
  (eq_qstarEps hasRoot_one P.qstar_pos.le fun q hq => by
    have := P.qstar_isMaxOn hq
    change P.surplus q ≤ P.surplus P.qstar at this
    change 1 * P.u q - P.c q ≤ 1 * P.u P.qstar - P.c P.qstar
    simp only [one_mul]
    exact this).symm

/-- Nosal and Rocheteau (2011), eq. (5.14), p. 109: with `ε ≡ 1`, (5.13) reads
`rφ = σ[u(q*) − c(q*)]` if `φ ≥ c(q*)` and `rφ = σ[u∘c⁻¹(φ) − φ]` otherwise. -/
theorem eq514_iff {r σ φ : ℝ} (hφ : 0 ≤ φ) :
    Eq512 P (Measure.dirac (1 : ℝ)) r σ φ ↔
      r * φ = σ * (if P.c P.qstar ≤ φ then P.u P.qstar - P.c P.qstar else ucinv P φ - φ) := by
  rw [Eq512, L, integral_dirac, lotS_eq_ite 1 hφ, qstarEps_one]
  simp only [one_mul]

/-- Nosal and Rocheteau (2011), p. 109 (T5.7): with `ε ≡ 1` and lotteries, at the solution of
(5.14) `q = q*` iff `c(q*) ≤ σ/(r+σ) u(q*)` (the condition of Ch 3 (3.29)). -/
theorem lotQ_eq_qstar_iff {r σ φ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hφ : 0 < φ)
    (h : Eq512 P (Measure.dirac (1 : ℝ)) r σ φ) :
    lotQ P 1 φ = P.qstar ↔ P.c P.qstar ≤ σ / (r + σ) * P.u P.qstar := by
  rw [eq514_iff hφ.le] at h
  have hq0 := P.qstar_pos
  have hle_iff : P.qstar ≤ P.cinv φ ↔ P.c P.qstar ≤ φ := by
    rw [← not_lt, ← not_lt, P.cinv_lt_iff hφ.le hq0.le]
  have hlot : lotQ P 1 φ = P.qstar ↔ P.c P.qstar ≤ φ := by
    rw [lotQ, qstarEps_one, ← hle_iff]
    exact ⟨fun e => e ▸ min_le_right _ _, fun hle => min_eq_left hle⟩
  rw [hlot, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  constructor
  · intro hc
    simp only [hc, ↓reduceIte] at h
    nlinarith
  · intro hc
    by_contra hlt
    simp only [hlt, ↓reduceIte] at h
    have h57 : Reservation.Degenerate.Eq57 P r σ φ :=
      (Reservation.Degenerate.eq56_iff_eq57 hr.le hσ).mp h
    rw [Reservation.Degenerate.eq57_iff hr hσ hφ, Reservation.Degenerate.phi57] at h57
    have hroot := P.exists_root_of_le_one (Env.sigma_div_pos hr.le hσ)
      (Env.sigma_div_lt_one hr hσ).le
    have hk : P.c P.qstar ≤ σ / (r + σ) * P.u P.qstar := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; exact hc
    have hqq := (P.qstar_le_qhat_iff hroot).mpr hk
    have := P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq0.le)
      (Set.mem_Ici.mpr (P.qhat_spec hroot).1.le) hqq
    rw [← h57] at this
    exact hlt this

end Equilibrium

end NosalRocheteau.PropertiesOfMoney.Lotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Divisible money with preference shocks

Nosal and Rocheteau (2011), Chapter 5 "Properties of Money", Section 5.1.3 "Divisible Money",
eqs. (5.15)–(5.18), pp. 110–111.

With divisible money a buyer holding `m` offers `(q_ε, d_ε)`, `d_ε ∈ [0, m]`; (5.15) is the
take-it-or-leave-it problem of Ch 4 for `(ε u, c)` at real balances `z = φm`, solved by
`q_ε = min(q*_ε, c⁻¹(φm))`, `φ d_ε = c(q_ε)` (`divOffer_isMaxOn`, `divOffer_unique`). The CM
problem (5.16) reduces, by linearity of `W^b`, to (5.17): maximise `−rz + σ L(z)` over real
balances `z = φm ≥ 0`, where `L` is the expected match surplus of `Lotteries` (`eq516_bracket`).

Main results (standing assumption `AllRoots P`; `ShockDist` for `F`):
* the real-balance problem has a unique maximiser `z* > 0` (`exists_isMaxOn_demand`,
  `isMaxOn_demand_unique`), so with `m = M` the value of money `φ = z*/M` is unique
  (`existsUnique_phi`);
* under `DMPrefs.Smooth`, `L'(z) = ∫ D(ε, z) dF(ε)` with `D(ε, z) = ε u'(c⁻¹(z))/c'(c⁻¹(z)) − 1`
  on `{ε : z < c(q*_ε)}` and `0` elsewhere (`hasDerivAt_L`); the first-order condition (5.18)
  characterises `z*` (`eq518_of_isMaxOn`, `isMaxOn_of_eq518`), and its right side is
  nonincreasing in `z` (`intD_antitoneOn`);
* for every `r > 0` a positive mass of matches trades too little, `q_ε < q*_ε`
  (`too_little_trade`);
* as `r → 0⁺` the traded quantity tends to `q*_ε` for every shock `ε` in the support, uniformly
  on bounded support (`tendsto_divQ`, `eventually_uniform_divQ`).
-/

namespace NosalRocheteau.PropertiesOfMoney.DivisibleShocks

open MeasureTheory Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.PropertiesOfMoney.Reservation NosalRocheteau.PropertiesOfMoney.Lotteries
open NosalRocheteau.PropertiesOfMoney.Reservation.Rule
open NosalRocheteau.PropertiesOfMoney.Reservation.Shock
open NosalRocheteau.PropertiesOfMoney.Reservation.Value
open NosalRocheteau.PropertiesOfMoney.Reservation.Planner
open NosalRocheteau.PropertiesOfMoney.Lotteries.Offer
open NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus
open NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium

/-! ### The offer (5.15) -/

namespace DivOffer

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), eq. (5.15), p. 110: the constraints of the offer `(q, d)`:
`q ≥ 0`, `0 ≤ d ≤ m`, `−c(q) + dφ = 0`. -/
def DivFeasible (φ m : ℝ) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ m ∧ P.c p.1 = p.2 * φ

/-- Nosal and Rocheteau (2011), eq. (5.15), p. 110: the buyer's surplus `ε u(q) − dφ`. -/
def divObj (ε φ : ℝ) (p : ℝ × ℝ) : ℝ := ε * P.u p.1 - p.2 * φ

/-- Nosal and Rocheteau (2011), p. 110: the payment `d_ε = c(q_ε)/φ` with `q_ε` the quantity at
real balances `φm`. -/
noncomputable def divD (ε φ m : ℝ) : ℝ := P.c (lotQ P ε (φ * m)) / φ

variable {P}

/-- Nosal and Rocheteau (2011), eq. (5.15), p. 110: `(q_ε, d_ε)` with `q_ε = min(q*_ε, c⁻¹(φm))`
solves the offer problem (5.15). -/
theorem divOffer_isMaxOn {ε φ m : ℝ} (h : HasRoot P ε) (hφ : 0 < φ) (hm : 0 ≤ m) :
    DivFeasible P φ m (lotQ P ε (φ * m), divD P ε φ m) ∧
      IsMaxOn (divObj P ε φ) {p | DivFeasible P φ m p} (lotQ P ε (φ * m), divD P ε φ m) := by
  set Q := epsPrefs P ε h
  have hz : 0 ≤ φ * m := mul_nonneg hφ.le hm
  obtain ⟨hfe, hmax⟩ := tioli_isMaxOn (P := Q) hz
  rw [← lotQ_eq_tq h hz] at hfe hmax
  have hc : P.c (lotQ P ε (φ * m)) = divD P ε φ m * φ := by
    rw [divD, div_mul_cancel₀ _ hφ.ne']
  refine ⟨⟨hfe.1, div_nonneg (P.c_nonneg hfe.1) hφ.le, ?_, hc⟩, fun p hp => ?_⟩
  · rw [divD, div_le_iff₀ hφ, mul_comm m]; exact hfe.2.2
  · obtain ⟨hq, hd0, hdm, hcp⟩ := hp
    have hfeas : Feasible (P := Q) (φ * m) (p.1, p.2 * φ) := ⟨hq, hcp.le, by nlinarith⟩
    have := hmax hfeas
    simp only [Set.mem_ofPred_eq] at this
    change ε * P.u p.1 - p.2 * φ ≤ ε * P.u (lotQ P ε (φ * m)) - divD P ε φ m * φ
    rw [← hc]
    exact this

/-- Nosal and Rocheteau (2011), eq. (5.15), p. 110: the solution of (5.15) is unique. -/
theorem divOffer_unique {ε φ m : ℝ} (h : HasRoot P ε) (hφ : 0 < φ) (hm : 0 ≤ m) {p : ℝ × ℝ}
    (hp : DivFeasible P φ m p)
    (hge : divObj P ε φ (lotQ P ε (φ * m), divD P ε φ m) ≤ divObj P ε φ p) :
    p = (lotQ P ε (φ * m), divD P ε φ m) := by
  set Q := epsPrefs P ε h
  have hz : 0 ≤ φ * m := mul_nonneg hφ.le hm
  obtain ⟨hq, hd0, hdm, hcp⟩ := hp
  have hc : P.c (lotQ P ε (φ * m)) = divD P ε φ m * φ := by
    rw [divD, div_mul_cancel₀ _ hφ.ne']
  have hfeas : Feasible (P := Q) (φ * m) (p.1, p.2 * φ) := ⟨hq, hcp.le, by nlinarith⟩
  have key := tioli_unique (P := Q) hz hfeas (by
    rw [← lotQ_eq_tq h hz]
    change ε * P.u (lotQ P ε (φ * m)) - P.c (lotQ P ε (φ * m)) ≤ ε * P.u p.1 - p.2 * φ
    rw [hc]
    exact hge)
  rw [← lotQ_eq_tq h hz] at key
  simp only [Prod.mk.injEq] at key
  ext
  · exact key.1
  · change p.2 = P.c (lotQ P ε (φ * m)) / φ
    rw [eq_div_iff hφ.ne']
    exact key.2

/-- Nosal and Rocheteau (2011), p. 110: if `c(q*_ε) ≤ mφ`, then `q_ε = q*_ε` and
`d_ε = c(q*_ε)/φ`; if `c(q*_ε) > mφ`, then `q_ε = c⁻¹(mφ)` and `d_ε = m`. -/
theorem divOffer_cases {ε φ m : ℝ} (h : HasRoot P ε) (hφ : 0 < φ) (hm : 0 < m) :
    (P.c (qstarEps P ε) ≤ φ * m →
      lotQ P ε (φ * m) = qstarEps P ε ∧ divD P ε φ m = P.c (qstarEps P ε) / φ) ∧
    (φ * m < P.c (qstarEps P ε) →
      lotQ P ε (φ * m) = P.cinv (φ * m) ∧ divD P ε φ m = m) := by
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · obtain ⟨h1, _⟩ := lotQ_of_le h hle
    exact ⟨h1, by rw [divD, h1]⟩
  · obtain ⟨h1, _⟩ := lotQ_of_lt h (mul_pos hφ hm) hlt
    refine ⟨h1, ?_⟩
    rw [divD, h1, P.c_cinv (mul_pos hφ hm).le]
    field_simp

/-- Nosal and Rocheteau (2011), p. 110: divisibility removes the no-trade and too-much-trade
inefficiencies: `0 < q_ε ≤ q*_ε` in every match (`ε_R = 0`). -/
theorem divQ_pos_le {ε φ m : ℝ} (h : HasRoot P ε) (hφ : 0 < φ) (hm : 0 < m) :
    0 < lotQ P ε (φ * m) ∧ lotQ P ε (φ * m) ≤ qstarEps P ε :=
  ⟨lotQ_pos h (mul_pos hφ hm), lotQ_le_qstarEps _ _⟩

end DivOffer

/-! ### The choice of money holdings: (5.16)–(5.17) -/

namespace Demand

variable (P : DMPrefs) (μ : Measure ℝ)

/-- Nosal and Rocheteau (2011), eq. (5.17), p. 111: the buyer's objective in real balances,
`−rz + σ ∫ [ε u(q_ε) − c(q_ε)] dF(ε)` with `z = φm`. -/
noncomputable def demandObj (r σ z : ℝ) : ℝ := -r * z + σ * L P μ z

variable {P μ}

/-- Nosal and Rocheteau (2011), eqs. (5.16)–(5.17), pp. 110–111: with `W^b(m) = φm + W^b(0)` and
`φ d_ε = c(q_ε)`, the bracket of (5.16) is `β[−rφm' + σ ∫ (ε u(q_ε) − c(q_ε)) dF] + βW^b(0)`,
`r = β⁻¹ − 1`; so the buyer solves (5.17). -/
theorem eq516_bracket (F : ShockDist μ) (hA : AllRoots P) {β σ φ m' W0 : ℝ} (hβ : 0 < β)
    (hφ : 0 < φ) (hm : 0 ≤ m') (W : ℝ → ℝ) (hW : ∀ m, W m = φ * m + W0) :
    -φ * m' + β * σ * (∫ ε, (ε * P.u (lotQ P ε (φ * m')) + W (m' - DivOffer.divD P ε φ m')) ∂μ)
      + β * (1 - σ) * W m' = β * (-(Env.rate β) * (φ * m') + σ * L P μ (φ * m')) + β * W0 := by
  have := F.isProb
  have hz : 0 ≤ φ * m' := mul_nonneg hφ.le hm
  have hpt : (fun ε => ε * P.u (lotQ P ε (φ * m')) + W (m' - DivOffer.divD P ε φ m')) =
      fun ε => lotS P ε (φ * m') + (φ * m' + W0) := by
    funext ε
    rw [hW, DivOffer.divD, lotS]
    field_simp
    ring
  rw [hpt, integral_add (integrable_lotS F hA hz) (integrable_const _), integral_const,
    probReal_univ, one_smul, hW, ← L, Env.rate]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 111: the objective is concave in `z ≥ 0`. -/
theorem demandObj_concave (F : ShockDist μ) (hA : AllRoots P) {r σ : ℝ} (hσ : 0 ≤ σ) {x y a b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * demandObj P μ r σ x + b * demandObj P μ r σ y ≤ demandObj P μ r σ (a * x + b * y) := by
  have h := (L_concaveOn F hA).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) ha hb hab
  simp only [smul_eq_mul] at h
  unfold demandObj
  nlinarith [mul_le_mul_of_nonneg_left h hσ]

/-- Nosal and Rocheteau (2011), p. 111: the buyer's problem (5.17) has a maximiser `z > 0`. -/
theorem exists_isMaxOn_demand (F : ShockDist μ) (hA : AllRoots P) {r σ : ℝ} (hr : 0 < r)
    (hσ : 0 < σ) : ∃ z, 0 < z ∧ IsMaxOn (demandObj P μ r σ) (Set.Ici 0) z := by
  set f := demandObj P μ r σ with hf
  have hm := F.mean_pos
  have hf0 : f 0 = 0 := by simp [hf, demandObj, L_zero]
  obtain ⟨Z, hZ, hlt⟩ := exists_gt_mul_ucinv hA (K := σ * (∫ ε, ε ∂μ) / r) (by positivity)
  have hfZ : f Z < 0 := by
    have hle := L_le F hA hZ.le
    rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at hlt
    simp only [hf, demandObj]
    nlinarith
  have hbig : ∀ z, Z ≤ z → f z < 0 := by
    intro z hz
    have hz0 : 0 < z := hZ.trans_le hz
    have hc := demandObj_concave F hA (r := r) hσ.le (le_refl (0 : ℝ)) hz0.le
      (div_nonneg (sub_nonneg.mpr hz) hz0.le) (div_nonneg hZ.le hz0.le)
      (by field_simp; ring)
    have hpt : (z - Z) / z * 0 + Z / z * z = Z := by
      rw [mul_zero, zero_add, div_mul_cancel₀ Z hz0.ne']
    rw [hpt, ← hf, hf0, mul_zero, zero_add] at hc
    have : Z / z * f z < 0 := hc.trans_lt hfZ
    exact neg_of_mul_neg_right this (div_nonneg hZ.le hz0.le)
  have hcont : ContinuousOn f (Set.Icc 0 Z) :=
    ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul
      (L_continuousOn F hA))).mono Set.Icc_subset_Ici_self
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hZ.le) hcont
  have hsmall : ∀ᶠ φ in 𝓝[>] 0, 0 < f φ := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_L_div F hA).eventually_gt_atTop (r / σ)]
      with φ (hφ : 0 < φ) h
    rw [div_lt_div_iff₀ hσ hφ] at h
    simp only [hf, demandObj]
    linarith
  obtain ⟨s, ⟨hs0, hsZ⟩, hfs⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hZ)).and hsmall).exists
  have hfz : 0 < f z := hfs.trans_le (hmax ⟨hs0.le, hsZ.le⟩)
  have hzpos : 0 < z := by
    rcases hz.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hf0] at hfz; exact absurd hfz (lt_irrefl 0)
  refine ⟨z, hzpos, fun y (hy : 0 ≤ y) => ?_⟩
  rcases le_or_gt y Z with hyZ | hyZ
  · exact hmax ⟨hy, hyZ⟩
  · exact (hbig y hyZ.le).le.trans hfz.le

/-- Nosal and Rocheteau (2011), p. 111: for `0 ≤ x ≤ c(q*_ε)`, `S(ε, x) = ε u∘c⁻¹(x) − x`. -/
theorem lotS_of_le_c {ε x : ℝ} (hx : 0 ≤ x) (hxc : x ≤ P.c (qstarEps P ε)) :
    lotS P ε x = ε * ucinv P x - x := by
  rw [lotS_eq_ite ε hx]
  split_ifs with h
  · have he : x = P.c (qstarEps P ε) := le_antisymm hxc h
    rw [he, ucinv, P.cinv_c (qstarEps_nonneg ε)]
  · rfl

/-- Nosal and Rocheteau (2011), p. 111: where `z₁ < c(q*_ε)`, the match surplus is strictly
concave along `[z₁, z₂]`: `S(ε, (z₁+z₂)/2) > (S(ε, z₁) + S(ε, z₂))/2`. -/
theorem lotS_mid_gt {ε z₁ z₂ : ℝ} (h : HasRoot P ε) (hz₁ : 0 ≤ z₁) (hlt : z₁ < z₂)
    (hc : z₁ < P.c (qstarEps P ε)) :
    (lotS P ε z₁ + lotS P ε z₂) / 2 < lotS P ε ((z₁ + z₂) / 2) := by
  set Q := epsPrefs P ε h
  have hzb : P.c (qstarEps P ε) = Q.c Q.qstar := by rw [qstarEps_eq h]; rfl
  set zb := P.c (qstarEps P ε)
  set w := min z₂ zb
  have hw1 : z₁ < w := lt_min hlt hc
  have hz₂ : 0 ≤ z₂ := hz₁.trans hlt.le
  have hw0 : 0 ≤ w := hz₁.trans hw1.le
  have hSw : lotS P ε z₂ = lotS P ε w := by
    rcases le_total z₂ zb with h2 | h2
    · have hw : w = z₂ := min_eq_left h2
      rw [hw]
    · have hw : w = zb := min_eq_right h2
      rw [hw, lotS_eq_tS h hz₂, lotS_eq_tS h (hz₁.trans hc.le)]
      rw [hzb] at h2 ⊢
      rw [tS_of_le h2, tS_of_le le_rfl]
  have hstrict := (tS_strictConcaveOn (P := Q)).2 (x := z₁) (y := w)
    ⟨hz₁, by rw [← hzb]; exact hc.le⟩ ⟨hw0, by rw [← hzb]; exact min_le_right _ _⟩ hw1.ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  rw [← lotS_eq_tS h hz₁, ← lotS_eq_tS h hw0,
    ← lotS_eq_tS h (by positivity : (0 : ℝ) ≤ 1 / 2 * z₁ + 1 / 2 * w)] at hstrict
  have hmono := lotS_monotoneOn (P := P) ε (Set.mem_Ici.mpr (by positivity))
    (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ (z₁ + z₂) / 2))
    (show 1 / 2 * z₁ + 1 / 2 * w ≤ (z₁ + z₂) / 2 by
      have : w ≤ z₂ := min_le_left _ _
      linarith)
  rw [hSw]
  linarith

/-- Nosal and Rocheteau (2011), p. 111: the maximiser of (5.17) is unique. -/
theorem isMaxOn_demand_unique (F : ShockDist μ) (hA : AllRoots P) {r σ : ℝ} (hr : 0 < r)
    (hσ : 0 < σ) {z₁ z₂ : ℝ} (h₁ : 0 ≤ z₁) (h₂ : 0 ≤ z₂)
    (m₁ : IsMaxOn (demandObj P μ r σ) (Set.Ici 0) z₁)
    (m₂ : IsMaxOn (demandObj P μ r σ) (Set.Ici 0) z₂) : z₁ = z₂ := by
  have key : ∀ a b, 0 ≤ a → a < b → IsMaxOn (demandObj P μ r σ) (Set.Ici 0) a →
      IsMaxOn (demandObj P μ r σ) (Set.Ici 0) b → False := by
    intro a b ha hab ma mb
    have hb : 0 ≤ b := ha.trans hab.le
    have hfa : demandObj P μ r σ b ≤ demandObj P μ r σ a := ma (Set.mem_Ici.mpr hb)
    have hfb : demandObj P μ r σ a ≤ demandObj P μ r σ b := mb (Set.mem_Ici.mpr ha)
    set A := {ε | a < P.c (qstarEps P ε)}
    have hAm : MeasurableSet A := measurableSet_lt measurable_const
      (c_qstarEps_monotone hA).measurable
    have hApos : μ A ≠ 0 := by
      intro hA0
      have hae : ∀ᵐ ε ∂μ, lotS P ε b = lotS P ε a := by
        have : ∀ᵐ ε ∂μ, ε ∉ A := measure_eq_zero_iff_ae_notMem.mp hA0
        filter_upwards [this] with ε hε
        have hε' : P.c (qstarEps P ε) ≤ a := not_lt.mp hε
        rw [lotS_eq_ite ε hb, lotS_eq_ite ε ha]
        simp only [hε', hε'.trans hab.le, ↓reduceIte]
      have hL : L P μ b = L P μ a := integral_congr_ae hae
      unfold demandObj at hfa hfb
      rw [hL] at hfb
      nlinarith
    set mid := (a + b) / 2
    have hmid : 0 ≤ mid := by positivity
    set G := fun ε => lotS P ε mid - (lotS P ε a + lotS P ε b) / 2
    have hGnn : ∀ ε, 0 ≤ G ε := fun ε => by
      have := (lotS_concaveOn (P := P) ε).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      have hpt : 1 / 2 * a + 1 / 2 * b = mid := by simp only [mid]; ring
      rw [hpt] at this
      simp only [G]
      linarith
    have hGi : Integrable G μ := (integrable_lotS F hA hmid).sub
      (((integrable_lotS F hA ha).add (integrable_lotS F hA hb)).div_const 2)
    have hsupp : A ⊆ Function.support G := by
      intro ε (hε : a < P.c (qstarEps P ε))
      have hroot : HasRoot P ε := by
        by_contra hn
        rw [qstarEps_of_not hn, P.c_zero] at hε
        linarith
      have := lotS_mid_gt hroot ha hab hε
      simp only [Function.mem_support, G]
      linarith
    have hGpos : 0 < ∫ ε, G ε ∂μ :=
      (integral_pos_iff_support_of_nonneg hGnn hGi).mpr
        (lt_of_lt_of_le (pos_iff_ne_zero.mpr hApos) (measure_mono hsupp))
    have hGint : ∫ ε, G ε ∂μ = L P μ mid - (L P μ a + L P μ b) / 2 := by
      have e1 : ∫ ε, G ε ∂μ = ∫ ε, lotS P ε mid ∂μ -
          ∫ ε, (lotS P ε a + lotS P ε b) / 2 ∂μ :=
        integral_sub (integrable_lotS F hA hmid)
          (((integrable_lotS F hA ha).add (integrable_lotS F hA hb)).div_const 2)
      rw [e1, integral_div, integral_add (integrable_lotS F hA ha) (integrable_lotS F hA hb)]
      rfl
    have hfm : demandObj P μ r σ mid ≤ demandObj P μ r σ a := ma (Set.mem_Ici.mpr hmid)
    unfold demandObj at hfa hfb hfm
    rw [hGint] at hGpos
    simp only [mid] at hfm hGpos
    nlinarith
  rcases lt_trichotomy z₁ z₂ with h | h | h
  · exact (key z₁ z₂ h₁ h m₁ m₂).elim
  · exact h
  · exact (key z₂ z₁ h₂ h m₂ m₁).elim

/-- Nosal and Rocheteau (2011), p. 111: the unique real balances `z* > 0` solving (5.17). -/
noncomputable def zstar (P : DMPrefs) (μ : Measure ℝ) (r σ : ℝ) : ℝ := by
  classical exact
    if h : ∃ z, 0 < z ∧ IsMaxOn (demandObj P μ r σ) (Set.Ici 0) z then h.choose else 0

/-- Nosal and Rocheteau (2011), p. 111: `z* > 0` solves (5.17). -/
theorem zstar_spec (F : ShockDist μ) (hA : AllRoots P) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    0 < zstar P μ r σ ∧ IsMaxOn (demandObj P μ r σ) (Set.Ici 0) (zstar P μ r σ) := by
  have h := exists_isMaxOn_demand F hA hr hσ
  unfold zstar
  split_ifs
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), eq. (5.17), p. 111: with `φ > 0`, `m` solves
`max_{m ≥ 0} −rφm + σ ∫ [ε u(q_ε) − c(q_ε)] dF` iff `z = φm` solves the real-balance problem. -/
theorem isMaxOn_m_iff {r σ φ M : ℝ} (hφ : 0 < φ) :
    IsMaxOn (fun m => demandObj P μ r σ (φ * m)) (Set.Ici 0) M ↔
      IsMaxOn (demandObj P μ r σ) (Set.Ici 0) (φ * M) := by
  constructor
  · intro h z (hz : 0 ≤ z)
    have := h (Set.mem_Ici.mpr (div_nonneg hz hφ.le) : z / φ ∈ Set.Ici (0 : ℝ))
    simp only [Set.mem_ofPred_eq] at this
    rwa [mul_div_cancel₀ z hφ.ne'] at this
  · intro h m (hm : 0 ≤ m)
    exact h (Set.mem_Ici.mpr (mul_nonneg hφ.le hm))

/-- Nosal and Rocheteau (2011), p. 111: "for market clearing, `m = M`, which implies that (5.18)
determines a unique `φ > 0`": `φ = z*/M`. -/
theorem existsUnique_phi (F : ShockDist μ) (hA : AllRoots P) {r σ M : ℝ} (hr : 0 < r)
    (hσ : 0 < σ) (hM : 0 < M) :
    ∃! φ, 0 < φ ∧ IsMaxOn (fun m => demandObj P μ r σ (φ * m)) (Set.Ici 0) M := by
  obtain ⟨hz, hmax⟩ := zstar_spec F hA hr hσ
  refine ⟨zstar P μ r σ / M, ⟨div_pos hz hM, ?_⟩, fun φ ⟨hφ, h⟩ => ?_⟩
  · rw [isMaxOn_m_iff (div_pos hz hM), div_mul_cancel₀ _ hM.ne']
    exact hmax
  · rw [isMaxOn_m_iff hφ] at h
    have := isMaxOn_demand_unique F hA hr hσ (mul_pos hφ hM).le hz.le h hmax
    rw [← this, mul_div_cancel_right₀ _ hM.ne']

end Demand

open NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Demand

/-! ### The first-order condition (5.18) -/

namespace FOC

variable (P : DMPrefs) (μ : Measure ℝ)

/-- Nosal and Rocheteau (2011), eq. (5.18), p. 111: `(u∘c⁻¹)'(z) = u'(c⁻¹(z))/c'(c⁻¹(z))`. -/
noncomputable def gd (z : ℝ) : ℝ := deriv P.u (P.cinv z) / deriv P.c (P.cinv z)

/-- Nosal and Rocheteau (2011), eq. (5.18), p. 111: the marginal match surplus of real balances,
`ε u'(c⁻¹(z))/c'(c⁻¹(z)) − 1` where `z < c(q*_ε)` (the book's `ε > ε̃(z)`) and `0` elsewhere. -/
noncomputable def lotD (ε z : ℝ) : ℝ := if z < P.c (qstarEps P ε) then ε * gd P z - 1 else 0

/-- Nosal and Rocheteau (2011), eq. (5.18), p. 111: the right side of (5.18),
`∫ D(ε, z) dF(ε)`. -/
noncomputable def intD (z : ℝ) : ℝ := ∫ ε, lotD P ε z ∂μ

/-- Nosal and Rocheteau (2011), eq. (5.18), p. 111:
`r/σ = ∫_{ε̃(z)}^∞ [ε u'∘c⁻¹(z)/c'∘c⁻¹(z) − 1] dF(ε)` at `z = mφ`. -/
def Eq518 (r σ z : ℝ) : Prop :=
  r / σ = ∫ ε in {ε | z < P.c (qstarEps P ε)}, (ε * gd P z - 1) ∂μ

variable {P μ}

/-- Nosal and Rocheteau (2011), eq. (5.18), p. 111: `∫ D dF` is the book's integral over
`{ε : z < c(q*_ε)}`. -/
theorem intD_eq (hA : AllRoots P) (z : ℝ) :
    intD P μ z = ∫ ε in {ε | z < P.c (qstarEps P ε)}, (ε * gd P z - 1) ∂μ := by
  rw [← integral_indicator (measurableSet_lt measurable_const (c_qstarEps_monotone hA).measurable),
    intD]
  rfl

/-- Nosal and Rocheteau (2011), p. 111: under `DMPrefs.Smooth`, the match surplus is
differentiable in real balances `z > 0` with derivative `D(ε, z)`; at the kink `z = c(q*_ε)`
both one-sided derivatives vanish because `ε u'(q*_ε) = c'(q*_ε)`. -/
theorem hasDerivAt_lotS (hS : P.Smooth) (ε : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => lotS P ε x) (lotD P ε z) z := by
  by_cases h : HasRoot P ε
  · set Q := epsPrefs P ε h
    have hzb : P.c (qstarEps P ε) = Q.c Q.qstar := by rw [qstarEps_eq h]; rfl
    have hSQ := epsPrefs_smooth hS h
    have hev : (fun x => lotS P ε x) =ᶠ[𝓝 z] tS Q := by
      filter_upwards [Ioi_mem_nhds hz] with x (hx : 0 < x)
      exact lotS_eq_tS h hx.le
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    rcases lt_trichotomy z (P.c (qstarEps P ε)) with hlt | heq | hgt
    · have hd := hasDerivAt_tS (P := Q) hSQ hz (hzb ▸ hlt)
      have hval : deriv Q.u (Q.cinv z) / deriv Q.c (Q.cinv z) - 1 = lotD P ε z := by
        simp only [lotD, hlt, ↓reduceIte, gd]
        change deriv (fun q => ε * P.u q) (P.cinv z) / deriv P.c (P.cinv z) - 1 = _
        rw [deriv_const_mul_field, mul_div_assoc]
      rwa [hval] at hd
    · have hval : lotD P ε z = 0 := by simp [lotD, heq]
      rw [hval, heq, hzb]
      have hg := hasDerivAt_g_zbar (P := Q) hSQ
      have hleft : HasDerivWithinAt (tS Q) 0 (Set.Iic (Q.c Q.qstar)) (Q.c Q.qstar) := by
        refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (tS_eq_g (zbar_pos Q).le le_rfl)
        filter_upwards [Ioc_mem_nhdsLE (zbar_pos Q)] with y hy
        exact tS_eq_g hy.1.le hy.2
      have hright : HasDerivWithinAt (tS Q) 0 (Set.Ici (Q.c Q.qstar)) (Q.c Q.qstar) := by
        refine (hasDerivWithinAt_const (Q.c Q.qstar) _ (Q.surplus Q.qstar)).congr_of_eventuallyEq
          ?_ (tS_of_le le_rfl)
        filter_upwards [self_mem_nhdsWithin] with y (hy : Q.c Q.qstar ≤ y)
        exact tS_of_le hy
      have hu := hleft.union hright
      rw [Set.Iic_union_Ici] at hu
      exact hasDerivWithinAt_univ.mp hu
    · have hval : lotD P ε z = 0 := by simp [lotD, not_lt.mpr hgt.le]
      rw [hval]
      refine (hasDerivAt_const z (Q.surplus Q.qstar)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (hzb ▸ hgt)] with y (hy : Q.c Q.qstar < y)
      exact tS_of_le hy.le
  · have hval : lotD P ε z = 0 := by
      simp [lotD, qstarEps_of_not h, P.c_zero, not_lt.mpr hz.le]
    rw [hval]
    have : (fun x => lotS P ε x) = fun _ => 0 := funext fun x => lotS_of_not h
    rw [this]
    exact hasDerivAt_const z 0

/-- Nosal and Rocheteau (2011), p. 111: `(u∘c⁻¹)'(z) > 0`. -/
theorem gd_pos (hS : P.Smooth) {z : ℝ} (hz : 0 < z) : 0 < gd P z :=
  div_pos (hS.deriv_u_pos (P.cinv_pos hz)) (hS.deriv_c_pos (P.cinv_pos hz))

/-- Nosal and Rocheteau (2011), p. 111: `(u∘c⁻¹)'` is nonincreasing on `(0, ∞)`. -/
theorem gd_antitoneOn (hS : P.Smooth) : AntitoneOn (gd P) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hle
  have hqx := P.cinv_pos hx
  have hqy := P.cinv_pos hy
  have hq : P.cinv x ≤ P.cinv y :=
    P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le) hle
  have hu : deriv P.u (P.cinv y) ≤ deriv P.u (P.cinv x) :=
    (P.u_strictConcaveOn.concaveOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).antitoneOn_deriv
      (fun q hq => hS.u_differentiableAt q hq) hqx hqy hq
  have hc := hS.deriv_c_mono hqx hq
  exact div_le_div₀ (hS.deriv_u_pos hqx).le hu (hS.deriv_c_pos hqx) hc

/-- Nosal and Rocheteau (2011), p. 111: `D(ε, z) ≥ 0`, and `D(ε, z) > 0` where `z < c(q*_ε)`. -/
theorem lotD_nonneg (hS : P.Smooth) (ε : ℝ) {z : ℝ} (hz : 0 < z) : 0 ≤ lotD P ε z := by
  unfold lotD
  split_ifs with hlt
  · have hroot : HasRoot P ε := by
      by_contra hn
      rw [qstarEps_of_not hn, P.c_zero] at hlt
      linarith
    have hq := P.cinv_pos hz
    have hql : P.cinv z < qstarEps P ε := (P.cinv_lt_iff hz.le (qstarEps_nonneg ε)).mpr hlt
    have hf := (foc_pos_iff hS hroot hq).mpr hql
    have hc := hS.deriv_c_pos hq
    have : ε * gd P z - 1 = (ε * deriv P.u (P.cinv z) - deriv P.c (P.cinv z)) /
        deriv P.c (P.cinv z) := by
      rw [gd]; field_simp
    rw [this]
    exact (div_pos hf hc).le
  · exact le_rfl

/-- Nosal and Rocheteau (2011), p. 111: `D(ε, z)` is nonincreasing in `z > 0`. -/
theorem lotD_antitone (hS : P.Smooth) (ε : ℝ) {z₁ z₂ : ℝ} (h₁ : 0 < z₁) (hle : z₁ ≤ z₂) :
    lotD P ε z₂ ≤ lotD P ε z₁ := by
  have h₂ : 0 < z₂ := h₁.trans_le hle
  by_cases hlt : z₂ < P.c (qstarEps P ε)
  · have hlt₁ : z₁ < P.c (qstarEps P ε) := hle.trans_lt hlt
    have hroot : HasRoot P ε := by
      by_contra hn
      rw [qstarEps_of_not hn, P.c_zero] at hlt
      linarith
    simp only [lotD, hlt, hlt₁, ↓reduceIte]
    have := gd_antitoneOn hS (Set.mem_Ioi.mpr h₁) (Set.mem_Ioi.mpr h₂) hle
    nlinarith [hroot.1]
  · simp only [lotD, hlt, ↓reduceIte]
    exact lotD_nonneg hS ε h₁

/-- Nosal and Rocheteau (2011), eq. (5.18), p. 111: under `DMPrefs.Smooth`, `L` is differentiable
at `z > 0` with `L'(z) = ∫ D(ε, z) dF(ε)` (differentiation under the integral, dominated by
`|ε| (u∘c⁻¹)'(z/2) + 1`). -/
theorem hasDerivAt_L (F : ShockDist μ) (hA : AllRoots P) (hS : P.Smooth) {z : ℝ} (hz : 0 < z) :
    Integrable (fun ε => lotD P ε z) μ ∧ HasDerivAt (L P μ) (intD P μ z) z := by
  have := F.isProb
  have hz2 : 0 < z / 2 := by positivity
  have hmeasD : Measurable fun ε => lotD P ε z := by
    unfold lotD
    exact Measurable.ite (measurableSet_lt measurable_const (c_qstarEps_monotone hA).measurable)
      ((measurable_id.mul_const _).sub_const _) measurable_const
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x ε => lotS P ε x)
    (F' := fun x ε => lotD P ε x) (bound := fun ε => |ε| * gd P (z / 2) + 1)
    (Ioi_mem_nhds (by linarith : z / 2 < z)) ?_ (integrable_lotS F hA hz.le)
    hmeasD.aestronglyMeasurable ?_ ((F.integrable.abs.mul_const _).add (integrable_const 1)) ?_
  · filter_upwards [Ioi_mem_nhds hz] with x (hx : 0 < x)
    exact (lotS_measurable hA hx.le).aestronglyMeasurable
  · refine Eventually.of_forall fun ε x (hx : z / 2 < x) => ?_
    have hx0 : 0 < x := hz2.trans hx
    have hD := lotD_nonneg hS ε hx0
    rw [Real.norm_eq_abs, abs_of_nonneg hD]
    unfold lotD at hD ⊢
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte] at hD
      have hg := gd_antitoneOn hS (Set.mem_Ioi.mpr hz2) (Set.mem_Ioi.mpr hx0) hx.le
      have hg0 := gd_pos hS hx0
      have : ε * gd P x ≤ |ε| * gd P (z / 2) := by
        calc ε * gd P x ≤ |ε| * gd P x := mul_le_mul_of_nonneg_right (le_abs_self ε) hg0.le
          _ ≤ |ε| * gd P (z / 2) := mul_le_mul_of_nonneg_left hg (abs_nonneg ε)
      linarith
    · exact add_nonneg (mul_nonneg (abs_nonneg ε) (gd_pos hS hz2).le) zero_le_one
  · exact Eventually.of_forall fun ε x (hx : z / 2 < x) => hasDerivAt_lotS hS ε (hz2.trans hx)

/-- Nosal and Rocheteau (2011), eq. (5.18), p. 111: at a maximiser `z = mφ > 0` of (5.17) the
first-order condition (5.18) holds. -/
theorem eq518_of_isMaxOn (F : ShockDist μ) (hA : AllRoots P) (hS : P.Smooth) {r σ z : ℝ}
    (hσ : 0 < σ) (hz : 0 < z) (hmax : IsMaxOn (demandObj P μ r σ) (Set.Ici 0) z) :
    Eq518 P μ r σ z := by
  have hd : HasDerivAt (demandObj P μ r σ) (-r * 1 + σ * intD P μ z) z :=
    ((hasDerivAt_id z).const_mul (-r)).add ((hasDerivAt_L F hA hS hz).2.const_mul σ)
  have h0 := (hmax.isLocalMax (Ici_mem_nhds hz)).hasDerivAt_eq_zero hd
  rw [Eq518, ← intD_eq hA, div_eq_iff hσ.ne']
  linarith

/-- Nosal and Rocheteau (2011), eq. (5.18), p. 111: conversely, (5.18) at `z > 0` makes `z` the
maximiser of the concave problem (5.17). -/
theorem isMaxOn_of_eq518 (F : ShockDist μ) (hA : AllRoots P) (hS : P.Smooth) {r σ z : ℝ}
    (hσ : 0 < σ) (hz : 0 < z) (h : Eq518 P μ r σ z) :
    IsMaxOn (demandObj P μ r σ) (Set.Ici 0) z := by
  have hD : intD P μ z = r / σ := by rw [intD_eq hA]; exact h.symm
  have hd : HasDerivAt (demandObj P μ r σ) 0 z := by
    have := ((hasDerivAt_id z).const_mul (-r)).add ((hasDerivAt_L F hA hS hz).2.const_mul σ)
    rw [hD, mul_one, mul_div_cancel₀ r hσ.ne', neg_add_cancel] at this
    exact this
  have hconc : ConcaveOn ℝ (Set.Ici 0) (demandObj P μ r σ) :=
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => by
      simpa only [smul_eq_mul] using demandObj_concave F hA hσ.le hx hy ha hb hab⟩
  intro y (hy : 0 ≤ y)
  change demandObj P μ r σ y ≤ demandObj P μ r σ z
  rcases lt_trichotomy y z with hlt | heq | hgt
  · have hs := hconc.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hz.le) hlt hd
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
    linarith
  · rw [heq]
  · have hs := hconc.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hz.le) (Set.mem_Ici.mpr hy) hgt hd
    rw [slope_def_field] at hs
    have := (div_le_iff₀ (sub_pos.mpr hgt)).mp hs
    linarith

/-- Nosal and Rocheteau (2011), p. 111: "the right side of (5.18) is decreasing": `∫ D dF` is
nonincreasing in `z = mφ > 0`. -/
theorem intD_antitoneOn (F : ShockDist μ) (hA : AllRoots P) (hS : P.Smooth) :
    AntitoneOn (intD P μ) (Set.Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) hle =>
  integral_mono (hasDerivAt_L F hA hS hy).1 (hasDerivAt_L F hA hS hx).1
    fun ε => lotD_antitone hS ε hx hle

/-- Nosal and Rocheteau (2011), p. 111: "for any `r > 0` ... `q_ε < q*_ε` for some `ε`": at the
optimum a positive mass of matches trades `q_ε = c⁻¹(z) < q*_ε`. -/
theorem too_little_trade (F : ShockDist μ) (hA : AllRoots P) (hS : P.Smooth) {r σ z : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hz : 0 < z) (hmax : IsMaxOn (demandObj P μ r σ) (Set.Ici 0) z) :
    0 < μ {ε | z < P.c (qstarEps P ε)} ∧
      ∀ ε, z < P.c (qstarEps P ε) → lotQ P ε z < qstarEps P ε := by
  refine ⟨pos_iff_ne_zero.mpr fun h0 => ?_, fun ε hε => ?_⟩
  · have h := eq518_of_isMaxOn F hA hS hσ hz hmax
    rw [Eq518, setIntegral_measure_zero _ h0] at h
    exact absurd h (div_pos hr hσ).ne'
  · have hq : P.cinv z < qstarEps P ε := (P.cinv_lt_iff hz.le (qstarEps_nonneg ε)).mpr hε
    rw [lotQ, min_eq_right hq.le]
    exact hq

end FOC

/-! ### The patient limit `r → 0` -/

namespace Limit

variable {P : DMPrefs} {μ : Measure ℝ}

/-- Nosal and Rocheteau (2011), p. 111: `q_ε = c⁻¹(min(c(q*_ε), z))` for `z ≥ 0`. -/
theorem lotQ_eq_cinv_min (ε : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    lotQ P ε z = P.cinv (min (P.c (qstarEps P ε)) z) := by
  have h0 := qstarEps_nonneg (P := P) ε
  rcases le_total z (P.c (qstarEps P ε)) with h | h
  · rw [min_eq_right h, lotQ]
    refine min_eq_right ?_
    rw [← P.cinv_c h0]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hz) (Set.mem_Ici.mpr (P.c_nonneg h0)) h
  · rw [min_eq_left h, P.cinv_c h0, lotQ]
    refine min_eq_left ?_
    rw [← P.cinv_c h0]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg h0))
      (Set.mem_Ici.mpr (P.c_nonneg h0 |>.trans h)) h

/-- Nosal and Rocheteau (2011), p. 111: for `ε ≥ ε₀` and `0 ≤ a − δ` with `a = c(q*_{ε₀})`,
`L(a) − L(a − δ) ≥ F([ε₀, ∞)) [S(ε₀, a) − S(ε₀, a − δ)]`. -/
theorem L_gap (F : ShockDist μ) (hA : AllRoots P) {ε₀ δ : ℝ} (hδ : 0 ≤ P.c (qstarEps P ε₀) - δ)
    (hδ0 : 0 ≤ δ) :
    μ.real (Set.Ici ε₀) * (lotS P ε₀ (P.c (qstarEps P ε₀)) -
      lotS P ε₀ (P.c (qstarEps P ε₀) - δ)) ≤
      L P μ (P.c (qstarEps P ε₀)) - L P μ (P.c (qstarEps P ε₀) - δ) := by
  have := F.isProb
  set a := P.c (qstarEps P ε₀)
  have ha : 0 ≤ a := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = lotS P ε₀ a - lotS P ε₀ (a - δ) := ⟨_, rfl⟩
  rw [← hΔ]
  have hpt : ∀ ε, Set.indicator (Set.Ici ε₀) (fun _ => Δ) ε ≤ lotS P ε a - lotS P ε (a - δ) := by
    intro ε
    by_cases hε : ε ∈ Set.Ici ε₀
    · rw [Set.indicator_of_mem hε]
      have hε' : ε₀ ≤ ε := hε
      have hca : a ≤ P.c (qstarEps P ε) := c_qstarEps_monotone hA hε'
      rw [hΔ, Demand.lotS_of_le_c ha hca, Demand.lotS_of_le_c hδ (by linarith),
        Demand.lotS_of_le_c ha le_rfl, Demand.lotS_of_le_c hδ (by linarith)]
      have hg : ucinv P (a - δ) ≤ ucinv P a :=
        P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.cinv_nonneg _))
          (Set.mem_Ici.mpr (P.cinv_nonneg _))
          (P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hδ) (Set.mem_Ici.mpr ha)
            (by linarith))
      nlinarith
    · rw [Set.indicator_of_notMem hε]
      exact sub_nonneg.mpr (lotS_monotoneOn ε (Set.mem_Ici.mpr hδ) (Set.mem_Ici.mpr ha)
        (by linarith))
  have h := integral_mono ((integrable_const Δ).indicator measurableSet_Ici)
    ((integrable_lotS F hA ha).sub (integrable_lotS F hA hδ)) hpt
  rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul] at h
  have e : ∫ ε, (lotS P ε a - lotS P ε (a - δ)) ∂μ = L P μ a - L P μ (a - δ) :=
    integral_sub (integrable_lotS F hA ha) (integrable_lotS F hA hδ)
  exact h.trans_eq e

/-- Nosal and Rocheteau (2011), p. 111: "if `r → 0` ... real balances are sufficiently large to
trade the socially efficient quantities": for every shock `ε₀` in the support
(`F([ε₀, ∞)) > 0`) and any choice `z(r)` of optimal real balances, `q_{ε₀} → q*_{ε₀}` as
`r → 0⁺`. -/
theorem tendsto_divQ (F : ShockDist μ) (hA : AllRoots P) {σ ε₀ : ℝ} (hσ : 0 < σ)
    (h₀ : HasRoot P ε₀) (hμ : 0 < μ (Set.Ici ε₀)) (zf : ℝ → ℝ)
    (hzf : ∀ r, 0 < r → 0 ≤ zf r ∧ IsMaxOn (demandObj P μ r σ) (Set.Ici 0) (zf r)) :
    Tendsto (fun r => lotQ P ε₀ (zf r)) (𝓝[>] 0) (𝓝 (qstarEps P ε₀)) := by
  have := F.isProb
  set a := P.c (qstarEps P ε₀)
  have ha : 0 < a := P.c_pos (qstarEps_pos h₀)
  have hμr : 0 < μ.real (Set.Ici ε₀) :=
    ENNReal.toReal_pos hμ.ne' (measure_ne_top μ _)
  -- the key estimate: eventually `a - δ < z(r)`
  have hev : ∀ δ, 0 < δ → δ ≤ a → ∀ᶠ r in 𝓝[>] 0, a - δ < zf r := by
    intro δ hδ hδa
    set Q := epsPrefs P ε₀ h₀
    have hzb : a = Q.c Q.qstar := by simp only [a]; rw [qstarEps_eq h₀]; rfl
    have hΔ : 0 < lotS P ε₀ a - lotS P ε₀ (a - δ) := by
      have hm1 : a - δ ∈ Set.Icc 0 (Q.c Q.qstar) := ⟨by linarith, by rw [← hzb]; linarith⟩
      have hm2 : a ∈ Set.Icc 0 (Q.c Q.qstar) := ⟨ha.le, hzb.le⟩
      have hsm := tS_strictMonoOn (P := Q) hm1 hm2 (by linarith)
      rw [← lotS_eq_tS h₀ (by linarith), ← lotS_eq_tS h₀ ha.le] at hsm
      linarith
    set K := μ.real (Set.Ici ε₀) * (lotS P ε₀ a - lotS P ε₀ (a - δ))
    have hK : 0 < K := mul_pos hμr hΔ
    have hgap : K ≤ L P μ a - L P μ (a - δ) := L_gap F hA (by linarith) hδ.le
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < σ * K / a)] with r hr
    obtain ⟨hz0, hmax⟩ := hzf r hr.1
    by_contra hle
    have hle' : zf r ≤ a - δ := not_lt.mp hle
    have hopt : demandObj P μ r σ a ≤ demandObj P μ r σ (zf r) := hmax (Set.mem_Ici.mpr ha.le)
    have hLm : L P μ (zf r) ≤ L P μ (a - δ) :=
      L_monotoneOn F hA (Set.mem_Ici.mpr hz0) (Set.mem_Ici.mpr (by linarith)) hle'
    unfold demandObj at hopt
    have hr2 : r * a < σ * K := by
      have := hr.2
      rwa [lt_div_iff₀ ha] at this
    nlinarith [hr.1]
  have hmin : Tendsto (fun r => min a (zf r)) (𝓝[>] 0) (𝓝 a) := by
    refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => Eventually.of_forall fun r =>
      (min_le_left _ _).trans_lt ha'⟩
    rcases lt_or_ge a' 0 with h0 | h0
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact h0.trans_le (le_min ha.le (hzf r hr).1)
    · filter_upwards [hev (a - a') (by linarith) (by linarith)] with r hr
      exact lt_min ha' (by linarith)
  have hc : Tendsto (fun r => P.cinv (min a (zf r))) (𝓝[>] 0) (𝓝 (qstarEps P ε₀)) := by
    have := (P.cinv_continuousAt ha).tendsto.comp hmin
    rwa [P.cinv_c (qstarEps_nonneg ε₀)] at this
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (lotQ_eq_cinv_min ε₀ (hzf r hr).1).symm

/-- Nosal and Rocheteau (2011), p. 111: on bounded support (`F((ε̄, ∞)) = 0`, `F([ε̄, ∞)) > 0`),
as `r → 0⁺` the traded quantity is within any `δ > 0` of `q*_ε` simultaneously in all matches
with `ε ≤ ε̄`, hence in almost every match. -/
theorem eventually_uniform_divQ (F : ShockDist μ) (hA : AllRoots P) {σ εbar δ : ℝ}
    (hσ : 0 < σ) (hbar : HasRoot P εbar) (hμ : 0 < μ (Set.Ici εbar))
    (hsupp : μ (Set.Ioi εbar) = 0) (hδ : 0 < δ) (zf : ℝ → ℝ)
    (hzf : ∀ r, 0 < r → 0 ≤ zf r ∧ IsMaxOn (demandObj P μ r σ) (Set.Ici 0) (zf r)) :
    ∀ᶠ r in 𝓝[>] 0, (∀ ε, ε ≤ εbar →
      qstarEps P ε - δ < lotQ P ε (zf r) ∧ lotQ P ε (zf r) ≤ qstarEps P ε) ∧
      ∀ᵐ ε ∂μ, qstarEps P ε - δ < lotQ P ε (zf r) ∧ lotQ P ε (zf r) ≤ qstarEps P ε := by
  have ht := tendsto_divQ F hA hσ hbar hμ zf hzf
  have hev := ht.eventually (Ioi_mem_nhds (by linarith : qstarEps P εbar - δ < qstarEps P εbar))
  have hdet : ∀ᶠ r in 𝓝[>] 0, ∀ ε, ε ≤ εbar →
      qstarEps P ε - δ < lotQ P ε (zf r) ∧ lotQ P ε (zf r) ≤ qstarEps P ε := by
    filter_upwards [hev] with r (hr : qstarEps P εbar - δ < lotQ P εbar (zf r)) ε hε
    refine ⟨?_, lotQ_le_qstarEps _ _⟩
    have hmono := qstarEps_monotone hA hε
    rcases le_total (qstarEps P ε) (P.cinv (zf r)) with h | h
    · rw [lotQ, min_eq_left h]; linarith
    · rw [lotQ, min_eq_right h]
      have : lotQ P εbar (zf r) ≤ P.cinv (zf r) := min_le_right _ _
      linarith
  filter_upwards [hdet] with r hr
  refine ⟨hr, ?_⟩
  have hae : ∀ᵐ ε ∂μ, ε ∉ Set.Ioi εbar := measure_eq_zero_iff_ae_notMem.mp hsupp
  filter_upwards [hae] with ε hε
  exact hr ε (not_lt.mp hε)

end Limit

end NosalRocheteau.PropertiesOfMoney.DivisibleShocks

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Optimal holdings of indivisible money

Nosal and Rocheteau (2011), Chapter 5, Appendix "Optimal Choice of Money Holdings in the
Indivisible Money Model", pp. 121–122.

A buyer with `m` indivisible units and shock `ε` spends `d ∈ {0, …, m}` units for the quantity
`c⁻¹(φd)`; spending the `d`-th unit is worthwhile iff `ε ≥ ε_{R,d} = φ / [u∘c⁻¹(φd) −
u∘c⁻¹(φ(d−1))]` (`spend_iff`), and `ε_{R,d}` is strictly increasing in `d` by strict concavity of
`u∘c⁻¹` (`epsRd_lt_succ`). His best DM surplus with `m` units is
`max_{d ≤ m} [ε u∘c⁻¹(φd) − φd]` (`best_isGreatest`), equal to the `d` of the book's interval
decomposition when `ε ∈ [ε_{R,d}, ε_{R,d+1})` (`best_eq_of_mem`). With `υ(m) = σ ∫ (best) dF`:

* `υ(m) − υ(m−1) = σ ∫_{ε_{R,m}}^∞ [ε Δg_m − φ] dF = σ Δg_m ∫_{ε_{R,m}}^∞ (ε − ε_{R,m}) dF
  = σ Δg_m ∫_{ε_{R,m}}^∞ [1 − F(ε)] dε`, `Δg_m = u∘c⁻¹(φm) − u∘c⁻¹(φ(m−1))`
  (`upsilon_succ_sub`, `upsilon_succ_sub_tail`, `upsilon_succ_sub_layercake`);
* it is nonincreasing in `m`, strictly where the tail is positive (`marginal_antitone`,
  `marginal_strictAnti`);
* the optimality inequalities are `σ ∫_{ε_{R,m}}^∞ (1 − F) ≥ r ε_{R,m}` and
  `σ ∫_{ε_{R,m+1}}^∞ (1 − F) ≤ r ε_{R,m+1}` (`marginal_ge_iff`, `marginal_le_iff`);
* with a currency shortage, at the value of money solving (5.5) buyers are indifferent between
  `0` and `1` unit and strictly prefer `1` to `2`, and `m = 1` maximises `υ(m) − rφm` over all
  `m ∈ ℕ` (`holdings_optimal`).

The appendix (and this module) does not show that the money market clears with a fraction `M` of
buyers holding one unit, nor the existence of `φ` (see the module on the reservation rule,
`exists_eq55_iff`).
-/

namespace NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings

open MeasureTheory Filter Topology ProbabilityTheory NosalRocheteau.Environment
open NosalRocheteau.Environment.Prefs NosalRocheteau.PropertiesOfMoney.Reservation
open NosalRocheteau.PropertiesOfMoney.Reservation.Rule
open NosalRocheteau.PropertiesOfMoney.Reservation.Shock
open NosalRocheteau.PropertiesOfMoney.Reservation.Value

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 121: the utility gain of the `(n+1)`-th unit,
`Δg_{n+1} = u∘c⁻¹(φ(n+1)) − u∘c⁻¹(φn)`. -/
noncomputable def gstep (φ : ℝ) (n : ℕ) : ℝ := ucinv P (φ * (n + 1)) - ucinv P (φ * n)

/-- Nosal and Rocheteau (2011), p. 121: the threshold for spending the `d`-th unit,
`ε_{R,d} = φ / [u∘c⁻¹(φd) − u∘c⁻¹(φ(d−1))]`. -/
noncomputable def epsRd (φ : ℝ) (d : ℕ) : ℝ := φ / (ucinv P (φ * d) - ucinv P (φ * (d - 1)))

/-- Nosal and Rocheteau (2011), p. 121: the buyer's surplus from spending `d` units,
`ε u∘c⁻¹(φd) − φd`. -/
noncomputable def payoff (φ ε : ℝ) (d : ℕ) : ℝ := ε * ucinv P (φ * d) - φ * d

/-- Nosal and Rocheteau (2011), p. 121: the gain from spending the `(n+1)`-th unit,
`ε Δg_{n+1} − φ`. -/
noncomputable def delta (φ ε : ℝ) (n : ℕ) : ℝ := ε * gstep P φ n - φ

/-- Nosal and Rocheteau (2011), p. 121: the best DM surplus with `m` units,
`Σ_{n < m} max(ε Δg_{n+1} − φ, 0)` (`= max_{d ≤ m}` of `payoff`, `best_isGreatest`). -/
noncomputable def best (φ ε : ℝ) (m : ℕ) : ℝ := ∑ n ∈ Finset.range m, max (delta P φ ε n) 0

/-- Nosal and Rocheteau (2011), p. 121: the expected DM surplus of a buyer with `m` units,
`υ(m) = σ ∫ max_{d ≤ m} [ε u∘c⁻¹(φd) − φd] dF(ε)`. -/
noncomputable def upsilon (μ : Measure ℝ) (σ φ : ℝ) (m : ℕ) : ℝ := σ * ∫ ε, best P φ ε m ∂μ

variable {P}

/-- Nosal and Rocheteau (2011), p. 121: `ε_{R,n+1} = φ / Δg_{n+1}`. -/
theorem epsRd_succ (φ : ℝ) (n : ℕ) : epsRd P φ (n + 1) = φ / gstep P φ n := by
  rw [epsRd, gstep]; push_cast; ring_nf

/-- Nosal and Rocheteau (2011), p. 121: `ε_{R,1} = ε_R(φ)`. -/
theorem epsRd_one (φ : ℝ) : epsRd P φ 1 = epsR P φ := by
  rw [epsRd, epsR]; simp [ucinv_zero]

/-- Nosal and Rocheteau (2011), p. 121: `Δg_{n+1} > 0`. -/
theorem gstep_pos {φ : ℝ} (hφ : 0 < φ) (n : ℕ) : 0 < gstep P φ n := by
  have h := P.u_cinv_strictMonoOn (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ φ * n))
    (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ φ * (n + 1))) (by nlinarith)
  simp only at h
  rw [gstep, ucinv, ucinv]
  linarith

/-- Nosal and Rocheteau (2011), p. 121: by strict concavity of `u∘c⁻¹`, `Δg_{n+2} < Δg_{n+1}`. -/
theorem gstep_succ_lt {φ : ℝ} (hφ : 0 < φ) (n : ℕ) : gstep P φ (n + 1) < gstep P φ n := by
  have h := P.u_cinv_strictConcaveOn.2 (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ φ * n))
    (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ φ * (n + 2))) (by nlinarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have hmid : 1 / 2 * (φ * n) + 1 / 2 * (φ * (n + 2)) = φ * (n + 1) := by ring
  rw [hmid] at h
  simp only [gstep, ucinv]
  push_cast
  have e : φ * ((n : ℝ) + 1 + 1) = φ * (n + 2) := by ring
  rw [e]
  linarith

/-- Nosal and Rocheteau (2011), p. 121: `Δg` is nonincreasing. -/
theorem gstep_antitone {φ : ℝ} (hφ : 0 < φ) : Antitone (gstep P φ) :=
  antitone_nat_of_succ_le fun n => (gstep_succ_lt hφ n).le

/-- Nosal and Rocheteau (2011), p. 121: "`ε_{R,d}` is increasing in `d`":
`ε_{R,n+1} < ε_{R,n+2}`. -/
theorem epsRd_lt_succ {φ : ℝ} (hφ : 0 < φ) (n : ℕ) : epsRd P φ (n + 1) < epsRd P φ (n + 2) := by
  rw [epsRd_succ, show n + 2 = (n + 1) + 1 by ring, epsRd_succ]
  exact div_lt_div_of_pos_left hφ (gstep_pos hφ (n + 1)) (gstep_succ_lt hφ n)

/-- Nosal and Rocheteau (2011), p. 121: `d ↦ ε_{R,d}` is strictly increasing on `d ≥ 1`. -/
theorem epsRd_strictMono {φ : ℝ} (hφ : 0 < φ) : StrictMono fun n : ℕ => epsRd P φ (n + 1) :=
  strictMono_nat_of_lt_succ fun n => epsRd_lt_succ hφ n

/-- Nosal and Rocheteau (2011), p. 121: `payoff(n+1) = payoff(n) + (ε Δg_{n+1} − φ)`. -/
theorem payoff_succ (φ ε : ℝ) (n : ℕ) :
    payoff P φ ε (n + 1) = payoff P φ ε n + delta P φ ε n := by
  rw [payoff, payoff, delta, gstep]; push_cast; ring

/-- Nosal and Rocheteau (2011), p. 121: spending nothing gives `0`. -/
theorem payoff_zero (φ ε : ℝ) : payoff P φ ε 0 = 0 := by simp [payoff, ucinv_zero]

/-- Nosal and Rocheteau (2011), p. 121: the buyer is willing to spend the `(n+1)`-th unit,
`ε u∘c⁻¹(φ(n+1)) − φ(n+1) ≥ ε u∘c⁻¹(φn) − φn`, iff `ε ≥ ε_{R,n+1}`. -/
theorem spend_iff {φ ε : ℝ} (hφ : 0 < φ) (n : ℕ) :
    payoff P φ ε n ≤ payoff P φ ε (n + 1) ↔ epsRd P φ (n + 1) ≤ ε := by
  rw [payoff_succ, epsRd_succ, div_le_iff₀ (gstep_pos hφ n), delta]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 121: for `ε ≥ 0` the gains `ε Δg_{n+1} − φ` are
nonincreasing in `n`. -/
theorem delta_antitone {φ ε : ℝ} (hφ : 0 < φ) (hε : 0 ≤ ε) : Antitone (delta P φ ε) :=
  fun _ _ h => by
    simp only [delta]
    have := gstep_antitone (P := P) hφ h
    nlinarith

/-- Nosal and Rocheteau (2011), p. 121: `best(m+1) = best(m) + max(ε Δg_{m+1} − φ, 0)`. -/
theorem best_succ (φ ε : ℝ) (m : ℕ) :
    best P φ ε (m + 1) = best P φ ε m + max (delta P φ ε m) 0 := by
  rw [best, best, Finset.sum_range_succ]

/-- Nosal and Rocheteau (2011), p. 121: `best` attains its value at some `d ≤ m` after which
spending stops. -/
theorem best_attained {φ ε : ℝ} (hφ : 0 < φ) (hε : 0 ≤ ε) (m : ℕ) :
    ∃ d ≤ m, best P φ ε m = payoff P φ ε d ∧ (d < m → delta P φ ε d ≤ 0) := by
  induction m with
  | zero => exact ⟨0, le_rfl, by simp [best, payoff_zero], fun h => absurd h (lt_irrefl 0)⟩
  | succ m ih =>
    obtain ⟨d, hdm, hbd, hstop⟩ := ih
    rcases hdm.lt_or_eq with hlt | heq
    · have hneg : delta P φ ε m ≤ 0 := (delta_antitone hφ hε hlt.le).trans (hstop hlt)
      refine ⟨d, by omega, ?_, fun _ => hstop hlt⟩
      rw [best_succ, hbd, max_eq_right hneg, add_zero]
    · subst heq
      by_cases hpos : 0 < delta P φ ε d
      · refine ⟨d + 1, le_rfl, ?_, fun h => absurd h (lt_irrefl _)⟩
        rw [best_succ, hbd, max_eq_left hpos.le, payoff_succ]
      · refine ⟨d, by omega, ?_, fun _ => not_lt.mp hpos⟩
        rw [best_succ, hbd, max_eq_right (not_lt.mp hpos), add_zero]

/-- Nosal and Rocheteau (2011), p. 121: `best(m) ≥ payoff(d)` for every `d ≤ m`. -/
theorem payoff_le_best (φ ε : ℝ) {d m : ℕ} (hdm : d ≤ m) : payoff P φ ε d ≤ best P φ ε m := by
  have h1 : payoff P φ ε d = ∑ n ∈ Finset.range d, delta P φ ε n := by
    induction d with
    | zero => simp [payoff_zero]
    | succ d ih => rw [payoff_succ, ih (by omega), Finset.sum_range_succ]
  rw [h1, best]
  calc ∑ n ∈ Finset.range d, delta P φ ε n ≤ ∑ n ∈ Finset.range d, max (delta P φ ε n) 0 :=
        Finset.sum_le_sum fun n _ => le_max_left _ _
    _ ≤ ∑ n ∈ Finset.range m, max (delta P φ ε n) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdm)
          fun _ _ _ => le_max_right _ _

/-- Nosal and Rocheteau (2011), p. 121: with `m` units the buyer's best DM surplus is
`max_{d ≤ m} [ε u∘c⁻¹(φd) − φd]`. -/
theorem best_isGreatest {φ ε : ℝ} (hφ : 0 < φ) (hε : 0 ≤ ε) (m : ℕ) :
    IsGreatest ((payoff P φ ε) '' Set.Iic m) (best P φ ε m) := by
  obtain ⟨d, hdm, hbd, -⟩ := best_attained (P := P) hφ hε m
  exact ⟨⟨d, hdm, hbd.symm⟩, fun _ ⟨d', hd', he⟩ => he ▸ payoff_le_best φ ε hd'⟩

/-- Nosal and Rocheteau (2011), p. 121 (definition of `υ(m)`): for `ε ∈ [ε_{R,d}, ε_{R,d+1})`
(with `ε_{R,0}` read as `−∞` and `ε_{R,m+1}` as `+∞`) the buyer spends exactly `d ≤ m` units:
`best(m) = ε u∘c⁻¹(φd) − φd`. -/
theorem best_eq_of_mem {φ ε : ℝ} (hφ : 0 < φ) {d m : ℕ} (hdm : d ≤ m)
    (hlo : d = 0 ∨ epsRd P φ d ≤ ε) (hhi : d = m ∨ ε < epsRd P φ (d + 1)) :
    best P φ ε m = payoff P φ ε d := by
  have hgain : ∀ n < d, 0 ≤ delta P φ ε n := by
    intro n hn
    rcases hlo with h0 | hle
    · omega
    · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      have hmono : epsRd P φ (n + 1) ≤ epsRd P φ (k + 1) :=
        (epsRd_strictMono (P := P) hφ).monotone (by omega)
      have := (spend_iff (P := P) (ε := ε) hφ n).mpr (hmono.trans hle)
      rw [payoff_succ] at this
      linarith
  have hloss : ∀ n, d ≤ n → n < m → delta P φ ε n ≤ 0 := by
    intro n hdn hnm
    rcases hhi with heq | hlt
    · omega
    · have hmono : epsRd P φ (d + 1) ≤ epsRd P φ (n + 1) :=
        (epsRd_strictMono (P := P) hφ).monotone hdn
      have h1 : ¬ payoff P φ ε n ≤ payoff P φ ε (n + 1) := by
        rw [spend_iff hφ n]; exact not_le.mpr (hlt.trans_le hmono)
      rw [payoff_succ] at h1
      linarith [not_le.mp h1]
  have hd : best P φ ε d = payoff P φ ε d := by
    have : ∀ k ≤ d, best P φ ε k = payoff P φ ε k := by
      intro k hk
      induction k with
      | zero => simp [best, payoff_zero]
      | succ k ih =>
        rw [best_succ, ih (by omega), payoff_succ, max_eq_left (hgain k (by omega))]
    exact this d le_rfl
  have hm : ∀ k, d ≤ k → k ≤ m → best P φ ε k = best P φ ε d := by
    intro k hdk hkm
    induction k with
    | zero => rw [show d = 0 by omega]
    | succ k ih =>
      rcases hdk.lt_or_eq with h | h
      · rw [best_succ, ih (by omega) (by omega), max_eq_right (hloss k (by omega) (by omega)),
          add_zero]
      · rw [h]
  rw [hm m hdm le_rfl, hd]

variable {μ : Measure ℝ}

/-- Nosal and Rocheteau (2011), p. 122: each gain `max(ε Δg − φ, 0)` is integrable. -/
theorem integrable_gain (F : ShockDist μ) (φ : ℝ) (n : ℕ) :
    Integrable (fun ε => max (delta P φ ε n) 0) μ := by
  have := F.isProb
  exact ((F.integrable.mul_const _).sub (integrable_const φ)).sup (integrable_const 0)

/-- Nosal and Rocheteau (2011), p. 122: the best DM surplus is integrable. -/
theorem integrable_best (F : ShockDist μ) (φ : ℝ) (m : ℕ) :
    Integrable (fun ε => best P φ ε m) μ :=
  integrable_finsetSum _ fun n _ => integrable_gain F φ n

/-- Nosal and Rocheteau (2011), p. 122: "the utility gain associated with the `m`-th unit of
money" (`m = n + 1`): `υ(m) − υ(m−1) = σ ∫ max(ε Δg_m − φ, 0) dF`
`= σ ∫_{ε_{R,m}}^∞ [ε Δg_m − φ] dF`. -/
theorem upsilon_succ_sub (F : ShockDist μ) {σ φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n = σ * ∫ ε, max (delta P φ ε n) 0 ∂μ ∧
      upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n =
        σ * ∫ ε in Set.Ici (epsRd P φ (n + 1)), (ε * gstep P φ n - φ) ∂μ := by
  have h1 : upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n = σ * ∫ ε, max (delta P φ ε n) 0 ∂μ := by
    simp only [upsilon, best_succ]
    rw [integral_add (integrable_best F φ n) (integrable_gain F φ n)]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, ← integral_indicator measurableSet_Ici]
  congr 2
  funext ε
  have hg := gstep_pos (P := P) hφ n
  by_cases h : epsRd P φ (n + 1) ≤ ε
  · have : 0 ≤ delta P φ ε n := by
      rw [epsRd_succ, div_le_iff₀ hg] at h; simp only [delta]; linarith
    rw [Set.indicator_of_mem (Set.mem_Ici.mpr h), max_eq_left this]; rfl
  · have : delta P φ ε n ≤ 0 := by
      rw [epsRd_succ, div_le_iff₀ hg] at h; simp only [delta]; linarith [not_le.mp h]
    rw [Set.indicator_of_notMem (fun hm => h (Set.mem_Ici.mp hm)), max_eq_right this]

/-- Nosal and Rocheteau (2011), p. 122 ("by the definition of `ε_{R,m}`"):
`υ(m) − υ(m−1) = σ Δg_m ∫_{ε_{R,m}}^∞ (ε − ε_{R,m}) dF(ε)`. -/
theorem upsilon_succ_sub_tail (F : ShockDist μ) {σ φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n =
      σ * gstep P φ n * tailInt μ (epsRd P φ (n + 1)) := by
  have hg := gstep_pos (P := P) hφ n
  have hpt : (fun ε => max (delta P φ ε n) 0) =
      fun ε => gstep P φ n * max (ε - epsRd P φ (n + 1)) 0 := by
    funext ε
    rw [epsRd_succ, delta, mul_max_of_nonneg _ _ hg.le, mul_zero, mul_sub,
      mul_div_cancel₀ φ hg.ne', mul_comm]
  rw [(upsilon_succ_sub F hφ n).1, hpt, integral_const_mul, tailInt]
  ring

/-- Nosal and Rocheteau (2011), p. 122 ("integration by parts"):
`υ(m) − υ(m−1) = σ Δg_m ∫_{ε_{R,m}}^∞ [1 − F(ε)] dε`. -/
theorem upsilon_succ_sub_layercake (F : ShockDist μ) {σ φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n =
      σ * gstep P φ n * ∫ t in Set.Ioi (epsRd P φ (n + 1)), (1 - cdf μ t) := by
  rw [upsilon_succ_sub_tail F hφ n, tailInt_eq_layercake F]

/-- Nosal and Rocheteau (2011), p. 122: "`υ(m) − υ(m−1)` is decreasing with `m`". -/
theorem marginal_antitone (F : ShockDist μ) {σ φ : ℝ} (hσ : 0 ≤ σ) (hφ : 0 < φ) (n : ℕ) :
    upsilon P μ σ φ (n + 2) - upsilon P μ σ φ (n + 1) ≤
      upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n := by
  rw [upsilon_succ_sub_tail F hφ (n + 1), upsilon_succ_sub_tail F hφ n]
  have hT := tailInt_antitone F (epsRd_lt_succ (P := P) hφ n).le
  have hT0 := tailInt_nonneg (μ := μ) (epsRd P φ (n + 1 + 1))
  have hg := gstep_succ_lt (P := P) hφ n
  have hg0 := gstep_pos (P := P) hφ (n + 1)
  have e : epsRd P φ (n + 1 + 1) = epsRd P φ (n + 2) := rfl
  rw [e] at hT0 ⊢
  have := mul_le_mul hg.le hT hT0 (gstep_pos (P := P) hφ n).le
  nlinarith

/-- Nosal and Rocheteau (2011), p. 122: the marginal value of money is strictly decreasing where
`∫_{ε_{R,m}}^∞ (1 − F) > 0`. -/
theorem marginal_strictAnti (F : ShockDist μ) {σ φ : ℝ} (hσ : 0 < σ) (hφ : 0 < φ) (n : ℕ)
    (hpos : 0 < tailInt μ (epsRd P φ (n + 1))) :
    upsilon P μ σ φ (n + 2) - upsilon P μ σ φ (n + 1) <
      upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n := by
  rw [upsilon_succ_sub_tail F hφ (n + 1), upsilon_succ_sub_tail F hφ n]
  have hT := tailInt_antitone F (epsRd_lt_succ (P := P) hφ n).le
  have hT0 := tailInt_nonneg (μ := μ) (epsRd P φ (n + 1 + 1))
  have hg := gstep_succ_lt (P := P) hφ n
  have hg0 := gstep_pos (P := P) hφ (n + 1)
  have e : epsRd P φ (n + 1 + 1) = epsRd P φ (n + 2) := rfl
  rw [e] at hT0 ⊢
  have h1 : gstep P φ (n + 1) * tailInt μ (epsRd P φ (n + 2)) ≤
      gstep P φ (n + 1) * tailInt μ (epsRd P φ (n + 1)) :=
    mul_le_mul_of_nonneg_left hT hg0.le
  have h2 : gstep P φ (n + 1) * tailInt μ (epsRd P φ (n + 1)) <
      gstep P φ n * tailInt μ (epsRd P φ (n + 1)) := mul_lt_mul_of_pos_right hg hpos
  nlinarith

/-- Nosal and Rocheteau (2011), p. 122: the first optimality inequality
`υ(m) − υ(m−1) ≥ rφ` is `σ ∫_{ε_{R,m}}^∞ [1 − F] ≥ r ε_{R,m}`. -/
theorem marginal_ge_iff (F : ShockDist μ) {r σ φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    r * φ ≤ upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n ↔
      r * epsRd P φ (n + 1) ≤ σ * ∫ t in Set.Ioi (epsRd P φ (n + 1)), (1 - cdf μ t) := by
  have hg := gstep_pos (P := P) hφ n
  rw [upsilon_succ_sub_layercake F hφ n, epsRd_succ, ← mul_div_assoc,
    div_le_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 122: the second optimality inequality
`υ(m+1) − υ(m) ≤ rφ` is `σ ∫_{ε_{R,m+1}}^∞ [1 − F] ≤ r ε_{R,m+1}`. -/
theorem marginal_le_iff (F : ShockDist μ) {r σ φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n ≤ r * φ ↔
      σ * ∫ t in Set.Ioi (epsRd P φ (n + 1)), (1 - cdf μ t) ≤ r * epsRd P φ (n + 1) := by
  have hg := gstep_pos (P := P) hφ n
  rw [upsilon_succ_sub_layercake F hφ n, epsRd_succ, ← mul_div_assoc,
    le_div_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 122: with a currency shortage and `φ > 0` solving (5.5), the
first inequality holds with equality at `m = 1` and the second holds strictly
(`ε_{R,2} > ε_{R,1}`): the buyer's net value `υ(m) − rφm` is the same at `m = 0` and `m = 1`,
strictly lower at `m = 2`, and maximised over `ℕ` at `m = 1`. -/
theorem holdings_optimal (F : ShockDist μ) {r σ φ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hφ : 0 < φ)
    (h : Eq55 P μ r σ φ) :
    upsilon P μ σ φ 1 - r * φ * 1 = upsilon P μ σ φ 0 - r * φ * 0 ∧
      upsilon P μ σ φ 2 - r * φ * 2 < upsilon P μ σ φ 1 - r * φ * 1 ∧
      ∀ m : ℕ, upsilon P μ σ φ m - r * φ * m ≤ upsilon P μ σ φ 1 - r * φ * 1 := by
  rw [eq55_iff_eq58 hφ, eq58_iff_tailInt, ← epsRd_one] at h
  have hg1 : gstep P φ 0 = ucinv P φ := by simp [gstep, ucinv_zero]
  have hx1 : epsRd P φ 1 * gstep P φ 0 = φ := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, epsRd_succ, div_mul_cancel₀ _ (gstep_pos hφ 0).ne']
  -- marginal value of the first unit is exactly `rφ`
  have hm1 : upsilon P μ σ φ 1 - upsilon P μ σ φ 0 = r * φ := by
    rw [upsilon_succ_sub_tail F hφ 0]
    have e : (0 + 1 : ℕ) = 1 := rfl
    rw [e]
    linear_combination (-gstep P φ 0) * h + r * hx1
  -- marginal value of the second unit is strictly below `rφ`
  have hm2 : upsilon P μ σ φ 2 - upsilon P μ σ φ 1 < r * φ := by
    rw [upsilon_succ_sub_tail F hφ 1]
    have hlt := epsRd_lt_succ (P := P) hφ 0
    have hT := tailInt_antitone F hlt.le
    have hsT : σ * tailInt μ (epsRd P φ 2) < r * epsRd P φ 2 := by
      have := tailInt_antitone F hlt.le
      have hx1pos : 0 < epsRd P φ 1 := by rw [epsRd_one]; exact epsR_pos hφ
      nlinarith
    have hx2 : epsRd P φ 2 * gstep P φ 1 = φ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, epsRd_succ, div_mul_cancel₀ _ (gstep_pos hφ 1).ne']
    have hg := gstep_pos (P := P) hφ 1
    have e : (1 + 1 : ℕ) = 2 := rfl
    rw [e]
    nlinarith [mul_lt_mul_of_pos_left hsT hg]
  have hanti : ∀ n : ℕ, upsilon P μ σ φ (n + 2) - upsilon P μ σ φ (n + 1) < r * φ := by
    intro n
    induction n with
    | zero => exact hm2
    | succ n ih => exact (marginal_antitone F hσ.le hφ (n + 1)).trans_lt ih
  refine ⟨by linarith, by linarith, fun m => ?_⟩
  induction m with
  | zero => push_cast; linarith
  | succ m ih =>
    rcases m with _ | m
    · push_cast; linarith
    · have := hanti m
      push_cast at ih ⊢
      have e : m + 1 + 1 = m + 2 := rfl
      rw [e] at *
      linarith

end NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Portability of money

Nosal and Rocheteau (2011), Chapter 5, Section 5.2, pp. 111–115, eqs. (5.19)–(5.25) (T5.9, and
the general part of T5.13).

Every agent who holds money at the start of a period pays a real carrying cost `κ` per unit.

* (5.20): the buyer's DM value is `V^b(m) = −κ m + σ S(φ m) + φ m + W^b(0)`, where
  `S(φ m) = max_{d ∈ [0, m]} [u ∘ c⁻¹(φ d) − φ d]` is the core take-it-or-leave-it surplus
  (`eq_520`, the inner problem is `TakeItOrLeaveIt.inner_isMaxOn`).
* (5.21): the CM choice of money is `max_m −(φ_t − β φ_{t+1}) m − β κ m + β σ S(φ_{t+1} m)`
  (`portObj`, `cm_objective_eq`, `portObj_eq_521`). It is the Chapter 4 problem (4.13) at the
  effective price `φ_t + β κ` (`portObj_eq_buyerObj`): carrying money costs
  `(φ_t/φ_{t+1} − β)/β + κ/φ_{t+1}` per unit of real balances (`cost_pos_iff`).
* (5.22)–(5.23): in terms of `q`, the objective is (5.22) (`portObj_eq_522`); if holding money is
  costly the buyer spends all his money and `u'(q)/c'(q) = 1 + (φ_t/φ_{t+1} − β)/(σβ) +
  κ/(σ φ_{t+1})` (`foc_523`, `portArgmax_of_gt`); otherwise the problem has no solution or a
  half-line of solutions (`portArgmax_eq_empty`, `portArgmax_of_eq`).
* (5.24): with sellers also bearing the carrying cost, the money market clears iff
  `φ_t = Γ(φ_{t+1}) − β κ` (`portMarketClears_iff`), with
  `Γ(φ_{t+1}) = β φ_{t+1} {σ [u'(q)/c'(q) − 1] + 1}`, `q = min(q*, c⁻¹(φ_{t+1} M))`
  (`Gamma_eq_524`). For `κ > 0`, `φ_t = φ_{t+1} = 0` does not solve (5.24)
  (`zero_not_isPortPath`, `not_portMarketClears_zero`), but there is the corner nonmonetary
  equilibrium in which every agent disposes of his money (`portArgmax_zero`,
  `portAggDemand_zero`).
* (5.25): a monetary steady state has `q^ss < q*` and `u'(q^ss)/c'(q^ss) = 1 + r/σ +
  κM/(σ c(q^ss))` (`steady_iff_525`).
* Commodity money, `κ < 0` (pp. 114–115): any equilibrium price is at least the fundamental value
  `−βκ/(1 − β)` (`IsPortPath.fundamental_le`), there is no nonmonetary equilibrium
  (`zero_not_isPortPath_of_neg`), and at a price below the fundamental value, e.g. zero, the
  buyer's problem has no solution (`portArgmax_eq_empty`, `portArgmax_zero_of_neg`).
-/

namespace NosalRocheteau.PropertiesOfMoney.Portability

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.Equilibrium

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), p. 112, (5.20): `S(0) = 0`, the take-it-or-leave-it surplus of a
buyer without money. -/
theorem tS_zero : tS P 0 = 0 := (tioli P).Sb_zero

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.20): with a linear CM value function the buyer's DM
value with a carrying cost `κ` per unit of money is `−κ m + σ S(φ m) + φ m + W^b(0)`, where the
inner maximum over `d ∈ [0, m]` is the surplus `S(φ m)` (`TakeItOrLeaveIt.inner_isMaxOn`). -/
theorem eq_520 {σ κ φ : ℝ} {W : ℝ → ℝ} (hφ : 0 < φ) (hW : ∀ m, W m = φ * m + W 0) (m : ℝ) :
    -κ * m + DecentralMarket.Vb σ P.u W (fun m => (offer P φ m).1) (fun m => (offer P φ m).2) m =
      -κ * m + σ * tS P (φ * m) + φ * m + W 0 := by
  rw [Vb_tioli hφ hW m]
  ring

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.21) multiplied by `β`: the buyer's CM objective in
money holdings `m` with a carrying cost, `−(φ_t − β φ_{t+1}) m − β κ m + β σ S(φ_{t+1} m)`. -/
noncomputable def portObj (P : DMPrefs) (β σ κ φt φt1 m : ℝ) : ℝ :=
  -(φt - β * φt1) * m - β * κ * m + β * σ * tS P (φt1 * m)

/-- Nosal and Rocheteau (2011), p. 112, eqs. (5.19)–(5.21): substituting (5.20) into (5.19), the
CM objective `−φ_t m + β V^b_{t+1}(m)` is `β W^b_{t+1}(0)` plus `portObj`. -/
theorem cm_objective_eq {β σ κ φt φt1 : ℝ} {W : ℝ → ℝ} (hφ1 : 0 < φt1)
    (hW : ∀ m, W m = φt1 * m + W 0) (m : ℝ) :
    -(φt * m) + β * (-κ * m + DecentralMarket.Vb σ P.u W (fun m => (offer P φt1 m).1)
      (fun m => (offer P φt1 m).2) m) = β * W 0 + portObj P β σ κ φt φt1 m := by
  rw [eq_520 hφ1 hW m, portObj]
  ring

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.21): for `β, φ_{t+1} > 0`, `portObj` is `β` times
the printed objective `−((φ_t/φ_{t+1})/β − 1) φ_{t+1} m − κ m + σ S(φ_{t+1} m)`. -/
theorem portObj_eq_521 {β σ κ φt φt1 : ℝ} (hβ : 0 < β) (hφ1 : 0 < φt1) (m : ℝ) :
    portObj P β σ κ φt φt1 m =
      β * (-((φt / φt1) / β - 1) * φt1 * m - κ * m + σ * tS P (φt1 * m)) := by
  unfold portObj
  field_simp

/-- Nosal and Rocheteau (2011), p. 112, (5.21): the problem with carrying cost `κ` is the
Chapter 4 problem (4.13) at the effective price `φ_t + β κ`. -/
theorem portObj_eq_buyerObj (β σ κ φt φt1 : ℝ) :
    portObj P β σ κ φt φt1 = buyerObj P β σ (φt + β * κ) φt1 := by
  funext m
  unfold portObj buyerObj
  ring

/-- Nosal and Rocheteau (2011), p. 112: with `κ = 0`, (5.21) is the Chapter 4 problem (4.13)
("(5.24) generalizes (4.16)"). -/
theorem portObj_zero_kappa (β σ φt φt1 : ℝ) :
    portObj P β σ 0 φt φt1 = buyerObj P β σ φt φt1 := by
  rw [portObj_eq_buyerObj, mul_zero, add_zero]

/-- Nosal and Rocheteau (2011), p. 112, (5.21): the buyer's optimal money holdings. -/
def portArgmax (P : DMPrefs) (β σ κ φt φt1 : ℝ) : Set ℝ :=
  {m | 0 ≤ m ∧ IsMaxOn (portObj P β σ κ φt φt1) (Set.Ici 0) m}

/-- Nosal and Rocheteau (2011), p. 112, (5.21): the optimal holdings are those of (4.13) at the
effective price `φ_t + β κ`. -/
theorem portArgmax_eq (β σ κ φt φt1 : ℝ) :
    portArgmax P β σ κ φt φt1 = buyerArgmax P β σ (φt + β * κ) φt1 := by
  simp only [portArgmax, buyerArgmax, portObj_eq_buyerObj]

/-- Nosal and Rocheteau (2011), p. 112: the cost of holding real balances `φ_{t+1} m` is
`(φ_t/φ_{t+1} − β)/β + κ/φ_{t+1}`; it is positive iff `β φ_{t+1} < φ_t + β κ`. -/
theorem cost_pos_iff {β κ φt φt1 : ℝ} (hβ : 0 < β) (hφ1 : 0 < φt1) :
    0 < (φt / φt1 - β) / β + κ / φt1 ↔ β * φt1 < φt + β * κ := by
  have h : (φt / φt1 - β) / β + κ / φt1 = (φt + β * κ - β * φt1) / (β * φt1) := by
    field_simp
    ring
  rw [h, div_pos_iff_of_pos_right (mul_pos hβ hφ1), sub_pos]

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.22): spending all money, `c(q) = φ_{t+1} m` with
`q ≤ q*`, the objective (5.21) becomes `β` times
`−((φ_t/φ_{t+1})/β − 1 + κ/φ_{t+1}) c(q) + σ [u(q) − c(q)]`. -/
theorem portObj_eq_522 {β σ κ φt φt1 q : ℝ} (hβ : 0 < β) (hφ1 : 0 < φt1) (hq : 0 ≤ q)
    (hqs : q ≤ P.qstar) :
    portObj P β σ κ φt φt1 (P.c q / φt1) =
      β * (-((φt / φt1) / β - 1 + κ / φt1) * P.c q + σ * (P.u q - P.c q)) := by
  have hcq : P.c q ≤ P.c P.qstar :=
    P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr P.qstar_pos.le) hqs
  rw [portObj_eq_521 hβ hφ1, mul_div_cancel₀ _ hφ1.ne', tS_eq_g (P.c_nonneg hq) hcq, g_c hq,
    DMPrefs.surplus]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 112, (5.21)–(5.22): if holding money is costless at the margin,
`φ_t + β κ < β φ_{t+1}`, the buyer's problem has no solution (also when `φ_{t+1} = 0`). -/
theorem portArgmax_eq_empty {β σ κ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (hφ1 : 0 ≤ φt1)
    (h : φt + β * κ < β * φt1) : portArgmax P β σ κ φt φt1 = ∅ := by
  rcases hφ1.lt_or_eq with hφ1 | hφ1
  · rw [portArgmax_eq]
    exact buyerArgmax_of_lt hβ hσ hφ1 h
  · subst hφ1
    refine Set.eq_empty_of_forall_notMem (fun m hm => ?_)
    have h1 : portObj P β σ κ φt 0 (m + 1) ≤ portObj P β σ κ φt 0 m :=
      hm.2 (Set.mem_Ici.mpr (by linarith [hm.1]))
    simp only [portObj, zero_mul, tS_zero, mul_zero, add_zero] at h1
    nlinarith

/-- Nosal and Rocheteau (2011), p. 112, (5.21): if `φ_t + β κ = β φ_{t+1}` the solutions are all
`m ≥ c(q*)/φ_{t+1}`. -/
theorem portArgmax_of_eq {β σ κ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hφ1 : 0 < φt1)
    (h : φt + β * κ = β * φt1) : portArgmax P β σ κ φt φt1 = Set.Ici (P.c P.qstar / φt1) := by
  rw [portArgmax_eq]
  exact buyerArgmax_of_eq hβ hσ hφ1 h

/-- Nosal and Rocheteau (2011), p. 112, (5.21)–(5.23): if holding money is costly,
`β φ_{t+1} < φ_t + β κ`, the buyer's problem has a unique solution. -/
theorem portArgmax_of_gt (hS : P.Smooth) {β σ κ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hφ1 : 0 < φt1) (h : β * φt1 < φt + β * κ) :
    portArgmax P β σ κ φt φt1 = {P.c (qD P σ ((φt + β * κ) / (β * φt1) - 1)) / φt1} := by
  rw [portArgmax_eq]
  exact buyerArgmax_of_gt hS hβ hσ hφ1 h

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.23): if holding money is costly, the buyer spends
all his money, `c(q) = φ_{t+1} m < c(q*)` (`d = m`), and
`u'(q)/c'(q) = 1 + (φ_t/φ_{t+1} − β)/(σβ) + κ/(σ φ_{t+1})` at `q = c⁻¹(φ_{t+1} m)`. -/
theorem foc_523 (hS : P.Smooth) {β σ κ φt φt1 m : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hφ1 : 0 < φt1)
    (h : β * φt1 < φt + β * κ) (hm : m ∈ portArgmax P β σ κ φt φt1) :
    ratio P (P.cinv (φt1 * m)) = 1 + (φt / φt1 - β) / (σ * β) + κ / (σ * φt1) ∧
      P.c (P.cinv (φt1 * m)) = φt1 * m ∧ φt1 * m < P.c P.qstar := by
  rw [portArgmax_eq] at hm
  obtain ⟨h1, h2, h3⟩ := foc_eq_414 hS hβ hσ hφ1 h hm
  refine ⟨?_, h2, h3⟩
  rw [h1]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 112: market clearing with a carrying cost. Every agent who
holds money pays `κ` per unit, buyers and sellers alike, so both face the effective price
`φ_t + β κ`; the money market clears if `M` is in the aggregate demand at that price. -/
def PortMarketClears (P : DMPrefs) (β σ κ M φt φt1 : ℝ) : Prop :=
  MarketClears P β σ M (φt + β * κ) φt1

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.24): for `φ_{t+1} ≥ 0` and `φ_t + β κ ≥ 0`, the
money market clears iff `φ_t = Γ(φ_{t+1}) − β κ`, with `Γ` the right side of (4.16). -/
theorem portMarketClears_iff (hS : P.Smooth) {β σ κ M φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hM : 0 < M) (hφt : 0 ≤ φt + β * κ) (hφ1 : 0 ≤ φt1) :
    PortMarketClears P β σ κ M φt φt1 ↔ φt = Gamma P β σ M φt1 - β * κ := by
  rw [PortMarketClears, marketClears_iff hS hβ hσ hM hφt hφ1]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.24): the printed form,
`Γ(φ_{t+1}) − β κ = β φ_{t+1} {σ [u'(q)/c'(q) − 1] + 1} − β κ` with
`q = min(q*, c⁻¹(φ_{t+1} M))` (`TakeItOrLeaveIt.tq`). -/
theorem Gamma_eq_524 (hS : P.Smooth) {β σ κ M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    Gamma P β σ M x - β * κ =
      β * x * (σ * (ratio P (tq P (x * M)) - 1) + 1) - β * κ := by
  congr 1
  have hxM : 0 ≤ x * M := mul_nonneg hx hM.le
  rcases lt_or_ge (x * M) (P.c P.qstar) with hlt | hge
  · rw [tq_of_lt hlt]
    rcases hxM.lt_or_eq with hpos | hzero
    · rw [Gamma_of_lt hS hpos hlt]
      ring
    · have hx0 : x = 0 := by
        rcases (mul_eq_zero.mp hzero.symm) with h | h
        · exact h
        · exact absurd h hM.ne'
      subst hx0
      simp [Gamma]
  · rw [tq_of_le hge, Gamma_of_le hS hxM hge, MoneyInEquilibrium.SteadyState.ratio_qstar hS]
    ring

/-- Nosal and Rocheteau (2011), p. 113: an equilibrium with a carrying cost is a sequence
`φ_t ≥ 0` solving the difference equation (5.24). -/
def IsPortPath (P : DMPrefs) (β σ κ M : ℝ) (φ : ℕ → ℝ) : Prop :=
  ∀ t, 0 ≤ φ t ∧ φ t = Gamma P β σ M (φ (t + 1)) - β * κ

/-- Nosal and Rocheteau (2011), pp. 112–113: for `κ ≥ 0`, `φ` solves (5.24) iff the money market
clears in every period. -/
theorem isPortPath_iff (hS : P.Smooth) {β σ κ M : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hM : 0 < M)
    (hκ : 0 ≤ κ) (φ : ℕ → ℝ) :
    IsPortPath P β σ κ M φ ↔ ∀ t, 0 ≤ φ t ∧ PortMarketClears P β σ κ M (φ t) (φ (t + 1)) := by
  have hb : 0 ≤ β * κ := mul_nonneg hβ.le hκ
  constructor
  · intro h t
    exact ⟨(h t).1, (portMarketClears_iff hS hβ hσ hM (by linarith [(h t).1])
      (h (t + 1)).1).mpr (h t).2⟩
  · intro h t
    exact ⟨(h t).1, (portMarketClears_iff hS hβ hσ hM (by linarith [(h t).1])
      (h (t + 1)).1).mp (h t).2⟩

/-- Nosal and Rocheteau (2011), p. 112: for `κ > 0`, `φ_t = φ_{t+1} = 0` does not solve (5.24). -/
theorem zero_not_solves_524 {β σ κ M : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    (0 : ℝ) ≠ Gamma P β σ M 0 - β * κ := by
  rw [Gamma_zero]
  have := mul_pos hβ hκ
  intro h
  linarith

/-- Nosal and Rocheteau (2011), p. 112: for `κ > 0`, the constant sequence `0` is not a solution
of (5.24). -/
theorem zero_not_isPortPath {β σ κ M : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    ¬ IsPortPath P β σ κ M (fun _ => 0) :=
  fun h => zero_not_solves_524 hβ hκ (h 0).2

/-- Nosal and Rocheteau (2011), p. 112: for `κ > 0` and `M > 0`, the money market does not clear
at `φ_t = φ_{t+1} = 0`. -/
theorem not_portMarketClears_zero (hS : P.Smooth) {β σ κ M : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hM : 0 < M) (hκ : 0 < κ) : ¬ PortMarketClears P β σ κ M 0 0 := by
  rw [portMarketClears_iff hS hβ hσ hM (by positivity) le_rfl]
  exact zero_not_solves_524 hβ hκ

/-- Nosal and Rocheteau (2011), p. 112 (the corner nonmonetary equilibrium): for `κ > 0`, if
money has no value, `φ_t = φ_{t+1} = 0`, the unique solution of the buyer's problem (5.21)–(5.22)
is the corner `m = 0`: agents dispose of their money. -/
theorem portArgmax_zero {β σ κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    portArgmax P β σ κ 0 0 = {0} := by
  have hobj : ∀ m, portObj P β σ κ 0 0 m = -(β * κ) * m := by
    intro m
    simp only [portObj, zero_mul, tS_zero, mul_zero]
    ring
  have hb := mul_pos hβ hκ
  ext m
  simp only [portArgmax, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hmax⟩
    have h1 : portObj P β σ κ 0 0 0 ≤ portObj P β σ κ 0 0 m := hmax (Set.mem_Ici.mpr le_rfl)
    rw [hobj, hobj] at h1
    nlinarith
  · rintro rfl
    refine ⟨le_rfl, fun y (hy : 0 ≤ y) => ?_⟩
    change portObj P β σ κ 0 0 y ≤ portObj P β σ κ 0 0 0
    rw [hobj, hobj]
    nlinarith

/-- Nosal and Rocheteau (2011), p. 112 (the corner nonmonetary equilibrium): for `κ > 0` and
`φ_t = φ_{t+1} = 0`, the aggregate demand for money, buyers' and sellers' alike, is `{0}`: with
valueless money and free disposal every agent holds none. -/
theorem portAggDemand_zero {β σ κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    aggDemand P β σ (0 + β * κ) 0 = {0} := by
  have hb := mul_pos hβ hκ
  have hbuy : buyerArgmax P β σ (0 + β * κ) 0 = {0} := by
    rw [← portArgmax_eq]
    exact portArgmax_zero hβ hκ
  have hsell : sellerArgmax β (0 + β * κ) 0 = {0} :=
    sellerArgmax_of_gt (by linarith)
  ext m
  simp only [aggDemand, hbuy, hsell, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨mb, rfl, ms, rfl, rfl⟩
    ring
  · rintro rfl
    exact ⟨0, rfl, 0, rfl, by ring⟩

/-- Nosal and Rocheteau (2011), p. 113, eq. (5.25): for `κ ≥ 0`, `φ > 0` is a steady state of
(5.24) iff `φ M < c(q*)` (so `q^ss = c⁻¹(φ M) < q*`) and
`u'(q^ss)/c'(q^ss) = 1 + r/σ + κ M/(σ c(q^ss))`, with `r = β⁻¹ − 1`. -/
theorem steady_iff_525 (hS : P.Smooth) {β σ κ M φ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hM : 0 < M) (hκ : 0 ≤ κ) (hφ : 0 < φ) :
    φ = Gamma P β σ M φ - β * κ ↔
      φ * M < P.c P.qstar ∧ ratio P (P.cinv (φ * M)) =
        1 + Env.rate β / σ + κ * M / (σ * P.c (P.cinv (φ * M))) := by
  have hpos : 0 < φ * M := mul_pos hφ hM
  have hcc : P.c (P.cinv (φ * M)) = φ * M := P.c_cinv hpos.le
  constructor
  · intro h
    rcases lt_or_ge (φ * M) (P.c P.qstar) with hlt | hge
    · refine ⟨hlt, ?_⟩
      rw [Gamma_of_lt hS hpos hlt] at h
      rw [hcc, Env.rate]
      field_simp
      nlinarith [h]
    · rw [Gamma_of_le hS hpos.le hge] at h
      have : 0 ≤ β * κ := mul_nonneg hβ0.le hκ
      nlinarith
  · rintro ⟨hlt, hr⟩
    rw [Gamma_of_lt hS hpos hlt, hr, hcc, Env.rate]
    field_simp
    ring

/-- Nosal and Rocheteau (2011), pp. 114–115 (commodity money): if `β ∈ (0, 1)` and a nonnegative
sequence satisfies `β φ_{t+1} − β κ ≤ φ_t` for all `t`, then `φ_t ≥ −β κ/(1 − β)` for all `t`. -/
theorem fundamental_le_of_le {β κ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {φ : ℕ → ℝ}
    (hnn : ∀ t, 0 ≤ φ t) (h : ∀ t, β * φ (t + 1) - β * κ ≤ φ t) (t : ℕ) :
    -β * κ / (1 - β) ≤ φ t := by
  have hb1 : 0 < 1 - β := by linarith
  have key : ∀ n t, -β * κ * (1 - β ^ n) / (1 - β) + β ^ n * φ (t + n) ≤ φ t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 := ih (t + 1)
      have h2 := h t
      have hbn : 0 ≤ β ^ n := pow_nonneg hβ0.le n
      have heq : t + 1 + n = t + (n + 1) := by ring
      rw [heq] at h1
      have : -β * κ * (1 - β ^ (n + 1)) / (1 - β) + β ^ (n + 1) * φ (t + (n + 1)) =
          -β * κ + β * (-β * κ * (1 - β ^ n) / (1 - β) + β ^ n * φ (t + (n + 1))) := by
        field_simp
        ring
      rw [this]
      nlinarith
  have hlim : Tendsto (fun n : ℕ => -β * κ * (1 - β ^ n) / (1 - β)) atTop
      (𝓝 (-β * κ * (1 - 0) / (1 - β))) :=
    ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1)).const_mul
      (-β * κ)).div_const (1 - β)
  rw [sub_zero, mul_one] at hlim
  refine le_of_tendsto' hlim (fun n => ?_)
  have := key n t
  have : 0 ≤ β ^ n * φ (t + n) := mul_nonneg (pow_nonneg hβ0.le n) (hnn _)
  linarith

/-- Nosal and Rocheteau (2011), pp. 114–115 (commodity money, `κ < 0`): in any equilibrium the
value of money is at least its fundamental value `−β κ/(1 − β)`. -/
theorem IsPortPath.fundamental_le {β σ κ M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 ≤ σ)
    {φ : ℕ → ℝ} (h : IsPortPath P β σ κ M φ) (t : ℕ) : -β * κ / (1 - β) ≤ φ t := by
  refine fundamental_le_of_le hβ0 hβ1 (fun t => (h t).1) (fun t => ?_) t
  have := le_Gamma (P := P) (M := M) hβ0.le hσ (h (t + 1)).1
  rw [(h t).2]
  linarith

/-- Nosal and Rocheteau (2011), p. 114 (commodity money, `κ < 0`): the fundamental value
`−β κ/(1 − β)` is positive. -/
theorem fundamental_pos {β κ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : κ < 0) :
    0 < -β * κ / (1 - β) :=
  div_pos (by nlinarith) (by linarith)

/-- Nosal and Rocheteau (2011), p. 114 (commodity money): for `κ < 0` a nonmonetary equilibrium
no longer exists. -/
theorem zero_not_isPortPath_of_neg {β σ κ M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 ≤ σ)
    (hκ : κ < 0) : ¬ IsPortPath P β σ κ M (fun _ => 0) := by
  intro h
  have := h.fundamental_le hβ0 hβ1 hσ 0
  have := fundamental_pos hβ0 hβ1 hκ
  linarith

/-- Nosal and Rocheteau (2011), p. 115 (commodity money): for `κ < 0`, at a zero price of money
(below its fundamental value) the buyer's problem (5.22) has no solution: he would demand an
infinite amount of money to enjoy its real dividend. -/
theorem portArgmax_zero_of_neg {β σ κ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (hκ : κ < 0) :
    portArgmax P β σ κ 0 0 = ∅ :=
  portArgmax_eq_empty hβ hσ le_rfl (by nlinarith)

end NosalRocheteau.PropertiesOfMoney.Portability

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Portability of money: the power-utility example

Nosal and Rocheteau (2011), Chapter 5, Section 5.2, pp. 113–115, eqs. (5.26)–(5.27)
(T5.10–T5.13).

With `c(q) = q`, `σ = 1` and `u(q) = q^(1−a)/(1−a)` (`Example419.prefs`), the steady-state
condition (5.25) is (5.26), `q^(1−a) = (1 + r) q + κ M` (`steady_iff_526`). Write
`N(q) = q^(1−a) − (1 + r) q` (`net`); it is strictly concave (`net_strictConcaveOn`) with its
maximum `κ̄ = a q_{m}^(1−a)` at `q_{m} = ((1 − a)/(1 + r))^(1/a)` (`net_le_kbar`, `net_qm`).

* For `0 < a < 1`: (5.26) has at most two positive roots (`not_three_roots`); for `κ M > 0` it has
  two iff `κ M < κ̄` (`two_roots_iff`), exactly one (`q_{m}`) if `κ M = κ̄` (`roots_of_eq_kbar`) and
  none if `κ M > κ̄` (`no_root_of_gt`). **The book's "otherwise there is no monetary equilibrium"
  fails at `κ M = κ̄`.** The low root lies below `q_{m}`, the high root above, both below `q* = 1`
  (`exists_roots`, `lowRoot_unique`, `highRoot_unique`).
* `a = 1/2`: `κ̄ = 1/(4(1 + r))` (`kbar_half`) and the roots are the printed closed forms
  `q_{H,L} = ((1 ± √(1 − 4(1+r)κM))/(2(1+r)))²` (`sqrt_root_iff`); two positive roots iff
  `4(1 + r) κ M < 1` (`two_roots_iff_half`). A steady state with `u = 2√q` exists iff
  `4(1 + r) κ M ≤ 1` (`existsSS_iff`); the two-object corollary (`two_objects`) and the failure
  of its converse (`two_objects_converse_false`).
* Comparative statics (p. 114): `q_{H}` strictly decreases in `κ` and `M`, `q_{L}` strictly
  increases (`highRoot_anti`, `lowRoot_mono`, `highRoot_anti_kappa`, `highRoot_anti_M`,
  `lowRoot_mono_kappa`, `lowRoot_mono_M`).
* Dynamics (5.27), `q_t = G(q_{t+1}) = β q_{t+1}^(1−a) − β κ M` (`eq_527`, `isPortPath_iff_527`):
  `G'(q_{L}) > 1 > G'(q_{H})` (`one_lt_deriv_G_low`, `deriv_G_high_lt_one`); every nonnegative
  path with `q_0 < q_{H}` converges to `q_{L}` (`tendsto_lowRoot`), and every `q_0 ∈ (0, q_{H})`
  starts one (`exists_path`), a continuum; paths from above `q_{H}` are strictly increasing and
  unbounded (`unbounded_of_gt_high`); only the stationary path reaches `q_{H}`
  (`tendsto_highRoot_iff`).
* Commodity money `κ < 0` (pp. 114–115): (5.26) has a unique positive root (`commodity_root`),
  below `q* = 1` iff `−κ M < r` (`commodity_root_lt_one`), and the unique bounded nonnegative path
  of (5.27) is the stationary one (`commodity_unique_path`).
* **Printed error (p. 113): "`a < 1`" must be `0 < a < 1`.** For `a ≤ 0` the left side of (5.26)
  is convex and for every `κ M > 0` there is at most one positive root (`printed_at_most_one_root`);
  for `a = 0` there is none (`printed_a_zero_no_root`), and for `a = −1` the left side is not
  concave (`printed_a_neg_one_not_concave`), so "two solutions if `κ` is small" fails.
-/

namespace NosalRocheteau.PropertiesOfMoney.PortabilityExample

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand NosalRocheteau.MoneyInEquilibrium.Equilibrium
open NosalRocheteau.MoneyInEquilibrium NosalRocheteau.MoneyInEquilibrium.PhaseLine
open NosalRocheteau.PropertiesOfMoney.Portability

/-! ### Concave and convex functions on `[0, ∞)` -/

/-- Nosal and Rocheteau (2011), p. 113 (the strict-concavity argument for (5.26)): for a strictly
concave `f` on `[0, ∞)` and `0 ≤ x < y < z`, `f(y)` lies strictly above the chord. -/
theorem chord_lt {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Ici 0) f) {x y z : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) (hyz : y < z) : (z - y) / (z - x) * f x + (y - x) / (z - x) * f z < f y := by
  have hd : 0 < z - x := by linarith
  have ha : 0 < (z - y) / (z - x) := div_pos (by linarith) hd
  have hb : 0 < (y - x) / (z - x) := div_pos (by linarith) hd
  have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by field_simp; ring
  have key := hf.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (by linarith)) (by linarith : x ≠ z)
    ha hb hab
  have hpt : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hpt] at key
  simpa only [smul_eq_mul] using key

/-- Nosal and Rocheteau (2011), p. 113 (the printed error, case `a ≤ 0`): for a convex `f` on
`[0, ∞)` and `0 ≤ x < y < z`, `f(y)` lies weakly below the chord. -/
theorem le_chord {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {x y z : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) (hyz : y < z) : f y ≤ (z - y) / (z - x) * f x + (y - x) / (z - x) * f z := by
  have hd : 0 < z - x := by linarith
  have ha : 0 ≤ (z - y) / (z - x) := (div_pos (by linarith) hd).le
  have hb : 0 ≤ (y - x) / (z - x) := (div_pos (by linarith) hd).le
  have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by field_simp; ring
  have key := hf.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ z)) ha hb hab
  have hpt : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hpt] at key
  simpa only [smul_eq_mul] using key

/-! ### The steady-state equation (5.26) -/

/-- Nosal and Rocheteau (2011), p. 113, eq. (5.26): `N(q) = q^(1−a) − (1 + r) q`, so that (5.26)
reads `N(q) = κ M`. -/
noncomputable def net (a r q : ℝ) : ℝ := q ^ (1 - a) - (1 + r) * q

/-- Nosal and Rocheteau (2011), p. 113: the peak `q_{m} = ((1 − a)/(1 + r))^(1/a)` of `N`. -/
noncomputable def qm (a r : ℝ) : ℝ := ((1 - a) / (1 + r)) ^ (1 / a)

/-- Nosal and Rocheteau (2011), p. 113: the threshold `κ̄ = a q_{m}^(1−a)` for `κ M`
(the maximum of `N`). -/
noncomputable def kbar (a r : ℝ) : ℝ := a * qm a r ^ (1 - a)

/-- Nosal and Rocheteau (2011), p. 113, eq. (5.26): `q` solves (5.26) iff `N(q) = κ M`. -/
theorem eq_526_iff {a r x q : ℝ} : q ^ (1 - a) = (1 + r) * q + x ↔ net a r q = x := by
  unfold net
  constructor <;> intro h <;> linarith

variable {a r : ℝ}

/-- Nosal and Rocheteau (2011), p. 113: `N(0) = 0`. -/
theorem net_zero (ha1 : a < 1) : net a r 0 = 0 := by
  simp [net, Real.zero_rpow (by linarith : (1 - a) ≠ 0)]

/-- Nosal and Rocheteau (2011), p. 113: `N(1) = −r`. -/
theorem net_one : net a r 1 = -r := by simp [net]

/-- Nosal and Rocheteau (2011), p. 113: `N` is continuous for `a < 1`. -/
theorem net_continuous (ha1 : a < 1) : Continuous (net a r) :=
  (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 1 - a)).sub
    (continuous_const.mul continuous_id)

/-- Nosal and Rocheteau (2011), p. 113: "the left side [of (5.26)] is a strictly concave function"
for `0 < a < 1`, hence so is `N`. -/
theorem net_strictConcaveOn (ha0 : 0 < a) (ha1 : a < 1) :
    StrictConcaveOn ℝ (Set.Ici 0) (net a r) := by
  have h1 := Real.strictConcaveOn_rpow (p := 1 - a) (by linarith) (by linarith)
  refine ⟨h1.1, fun x hx y hy hxy s t hs ht hst => ?_⟩
  have := h1.2 hx hy hxy hs ht hst
  simp only [net, smul_eq_mul] at this ⊢
  have hlin : (1 + r) * (s * x + t * y) = s * ((1 + r) * x) + t * ((1 + r) * y) := by ring
  nlinarith [hlin]

/-- Nosal and Rocheteau (2011), p. 113: `q_{m} > 0`. -/
theorem qm_pos (ha1 : a < 1) (hr : 0 < r) : 0 < qm a r :=
  Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

/-- Nosal and Rocheteau (2011), p. 113: `q_{m}^a = (1 − a)/(1 + r)`. -/
theorem qm_rpow (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) : qm a r ^ a = (1 - a) / (1 + r) := by
  rw [qm, ← Real.rpow_mul (div_pos (by linarith) (by linarith)).le, one_div,
    inv_mul_cancel₀ ha0.ne', Real.rpow_one]

/-- Nosal and Rocheteau (2011), p. 113: `q_{m} < 1 = q*`. -/
theorem qm_lt_one (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) : qm a r < 1 :=
  Real.rpow_lt_one (div_pos (by linarith) (by linarith)).le
    ((div_lt_one (by linarith)).mpr (by linarith)) (by positivity)

/-- Nosal and Rocheteau (2011), p. 113: `q^(1−a) = q / q^a` for `q > 0`. -/
theorem rpow_one_sub {q : ℝ} (hq : 0 < q) : q ^ (1 - a) = q / q ^ a := by
  rw [Real.rpow_sub hq, Real.rpow_one]

/-- Nosal and Rocheteau (2011), p. 113: `κ̄ > 0`. -/
theorem kbar_pos (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) : 0 < kbar a r :=
  mul_pos ha0 (Real.rpow_pos_of_pos (qm_pos ha1 hr) _)

/-- Nosal and Rocheteau (2011), p. 113: `N(q_{m}) = κ̄`. -/
theorem net_qm (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) : net a r (qm a r) = kbar a r := by
  have hq := qm_pos ha1 hr
  have hpa := qm_rpow ha0 ha1 hr
  have hpa0 : 0 < qm a r ^ a := Real.rpow_pos_of_pos hq a
  rw [net, kbar, rpow_one_sub hq, hpa]
  have h1 : (1 : ℝ) - a ≠ 0 := by linarith
  have h2 : (1 : ℝ) + r ≠ 0 := by linarith
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 113: `N(q) ≤ κ̄` for `q ≥ 0` (weighted AM–GM:
`q^(1−a) q_{m}^a ≤ (1 − a) q + a q_{m}`). -/
theorem net_le_kbar (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    net a r q ≤ kbar a r := by
  have hm := qm_pos ha1 hr
  have hpa := qm_rpow ha0 ha1 hr
  have hpa0 : 0 < qm a r ^ a := Real.rpow_pos_of_pos hm a
  have amgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - a) (w₂ := a) (p₁ := q)
    (p₂ := qm a r) (by linarith) ha0.le hq hm.le (by ring)
  rw [hpa] at amgm
  have hk : kbar a r = a * qm a r / ((1 - a) / (1 + r)) := by
    rw [kbar, rpow_one_sub hm, hpa]
    ring
  rw [net, hk]
  have hb : 0 < (1 - a) / (1 + r) := div_pos (by linarith) (by linarith)
  rw [le_div_iff₀ hb]
  have h2 : (1 : ℝ) + r ≠ 0 := by linarith
  have : (q ^ (1 - a) - (1 + r) * q) * ((1 - a) / (1 + r)) =
      q ^ (1 - a) * ((1 - a) / (1 + r)) - (1 - a) * q := by
    field_simp
  rw [this]
  linarith

/-- Nosal and Rocheteau (2011), p. 113: `q_{m}` maximises `N` on `[0, ∞)`. -/
theorem net_isMaxOn (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) :
    IsMaxOn (net a r) (Set.Ici 0) (qm a r) := fun _ hq => by
  rw [Set.mem_ofPred_eq, net_qm ha0 ha1 hr]
  exact net_le_kbar ha0 ha1 hr hq

/-- Nosal and Rocheteau (2011), p. 113: `q_{m}` is the unique point where `N = κ̄`. -/
theorem eq_qm_of_net_eq (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q)
    (h : net a r q = kbar a r) : q = qm a r := by
  by_contra hne
  have := lt_of_isMaxOn_strictConcave (net_strictConcaveOn ha0 ha1) (net_isMaxOn ha0 ha1 hr)
    (Set.mem_Ici.mpr (qm_pos ha1 hr).le) (Set.mem_Ici.mpr hq) hne
  rw [h, net_qm ha0 ha1 hr] at this
  exact lt_irrefl _ this

/-- Nosal and Rocheteau (2011), p. 113: `N` is strictly increasing on `[0, q_{m}]`. -/
theorem net_strictMonoOn (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) :
    StrictMonoOn (net a r) {q | q ∈ Set.Ici 0 ∧ q ≤ qm a r} :=
  strictMonoOn_of_isMaxOn_strictConcave (net_strictConcaveOn ha0 ha1) (net_isMaxOn ha0 ha1 hr)
    (Set.mem_Ici.mpr (qm_pos ha1 hr).le)

/-- Nosal and Rocheteau (2011), p. 113: `N` is strictly decreasing on `[q_{m}, ∞)`. -/
theorem net_strictAntiOn (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) :
    StrictAntiOn (net a r) {q | q ∈ Set.Ici 0 ∧ qm a r ≤ q} :=
  strictAntiOn_of_isMaxOn_strictConcave (net_strictConcaveOn ha0 ha1) (net_isMaxOn ha0 ha1 hr)
    (Set.mem_Ici.mpr (qm_pos ha1 hr).le)

/-- Nosal and Rocheteau (2011), p. 113: (5.26) has at most two positive roots for `0 < a < 1`
(a strictly concave function cannot vanish three times). -/
theorem not_three_roots (ha0 : 0 < a) (ha1 : a < 1) {x q₁ q₂ q₃ : ℝ} (h1 : 0 ≤ q₁)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (e1 : net a r q₁ = x) (e2 : net a r q₂ = x)
    (e3 : net a r q₃ = x) : False := by
  have := chord_lt (net_strictConcaveOn (r := r) ha0 ha1) h1 h12 h23
  rw [e1, e2, e3] at this
  have hd : q₃ - q₁ ≠ 0 := (by linarith : 0 < q₃ - q₁).ne'
  have hab : (q₃ - q₂) / (q₃ - q₁) + (q₂ - q₁) / (q₃ - q₁) = 1 := by
    field_simp; ring
  have : (q₃ - q₂) / (q₃ - q₁) * x + (q₂ - q₁) / (q₃ - q₁) * x = x := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Nosal and Rocheteau (2011), p. 113: a root `q ≤ q_{m}` of `N = κ M` (the low steady state). -/
def IsLowRoot (a r x q : ℝ) : Prop := 0 ≤ q ∧ q ≤ qm a r ∧ net a r q = x

/-- Nosal and Rocheteau (2011), p. 113: a root `q ≥ q_{m}` of `N = κ M` (the high steady state). -/
def IsHighRoot (a r x q : ℝ) : Prop := qm a r ≤ q ∧ net a r q = x

/-- Nosal and Rocheteau (2011), p. 113: the low root is unique. -/
theorem lowRoot_unique (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x q q' : ℝ}
    (h : IsLowRoot a r x q) (h' : IsLowRoot a r x q') : q = q' :=
  (net_strictMonoOn ha0 ha1 hr).injOn ⟨h.1, h.2.1⟩ ⟨h'.1, h'.2.1⟩ (h.2.2.trans h'.2.2.symm)

/-- Nosal and Rocheteau (2011), p. 113: the high root is unique. -/
theorem highRoot_unique (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x q q' : ℝ}
    (h : IsHighRoot a r x q) (h' : IsHighRoot a r x q') : q = q' := by
  have hm := (qm_pos ha1 hr).le
  exact (net_strictAntiOn ha0 ha1 hr).injOn ⟨hm.trans h.1, h.1⟩ ⟨hm.trans h'.1, h'.1⟩
    (h.2.trans h'.2.symm)

/-- Nosal and Rocheteau (2011), p. 113: every nonnegative root of `N = κ M` is the low or the
high root. -/
theorem root_cases {a r x q : ℝ} (hq : 0 ≤ q) (h : net a r q = x) :
    IsLowRoot a r x q ∨ IsHighRoot a r x q := by
  rcases le_total q (qm a r) with h1 | h1
  · exact Or.inl ⟨hq, h1, h⟩
  · exact Or.inr ⟨h1, h⟩

/-- Nosal and Rocheteau (2011), p. 113 (T5.10): for `0 < κ M < κ̄`, (5.26) has a low root
`q_{L} ∈ (0, q_{m})` and a high root `q_{H} ∈ (q_{m}, 1)`, and no other nonnegative root. -/
theorem exists_roots (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x : ℝ} (hx : 0 < x)
    (hxk : x < kbar a r) :
    ∃ qL qH, 0 < qL ∧ qL < qm a r ∧ qm a r < qH ∧ qH < 1 ∧ IsLowRoot a r x qL ∧
      IsHighRoot a r x qH ∧ ∀ q, 0 ≤ q → net a r q = x → q = qL ∨ q = qH := by
  have hm := qm_pos ha1 hr
  have hm1 := qm_lt_one ha0 ha1 hr
  have hL : x ∈ Set.Ioo (net a r 0) (net a r (qm a r)) := by
    rw [net_zero ha1, net_qm ha0 ha1 hr]; exact ⟨hx, hxk⟩
  have hH : x ∈ Set.Ioo (net a r 1) (net a r (qm a r)) := by
    rw [net_one, net_qm ha0 ha1 hr]; exact ⟨by linarith, hxk⟩
  obtain ⟨qL, hqL, hqLx⟩ := intermediate_value_Ioo hm.le (net_continuous ha1).continuousOn hL
  obtain ⟨qH, hqH, hqHx⟩ := intermediate_value_Ioo' hm1.le (net_continuous ha1).continuousOn hH
  have hlow : IsLowRoot a r x qL := ⟨hqL.1.le, hqL.2.le, hqLx⟩
  have hhigh : IsHighRoot a r x qH := ⟨hqH.1.le, hqHx⟩
  refine ⟨qL, qH, hqL.1, hqL.2, hqH.1, hqH.2, hlow, hhigh, fun q hq hqx => ?_⟩
  rcases root_cases hq hqx with h | h
  · exact Or.inl (lowRoot_unique ha0 ha1 hr h hlow)
  · exact Or.inr (highRoot_unique ha0 ha1 hr h hhigh)

/-- Nosal and Rocheteau (2011), p. 113 (T5.10): for `κ M > κ̄`, (5.26) has no nonnegative root:
no monetary steady state. -/
theorem no_root_of_gt (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x q : ℝ} (hxk : kbar a r < x)
    (hq : 0 ≤ q) : net a r q ≠ x := by
  have := net_le_kbar ha0 ha1 hr hq
  intro h
  linarith

/-- Nosal and Rocheteau (2011), p. 113 (correction): at the threshold `κ M = κ̄`, (5.26) has
exactly one positive root, `q_{m}`; the book's "otherwise, there is no monetary equilibrium" fails
there. -/
theorem roots_of_eq_kbar (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    net a r q = kbar a r ↔ q = qm a r :=
  ⟨eq_qm_of_net_eq ha0 ha1 hr hq, fun h => h ▸ net_qm ha0 ha1 hr⟩

/-- Nosal and Rocheteau (2011), p. 113 (T5.10): for `κ M > 0`, (5.26) has two positive roots iff
`κ M < κ̄`. -/
theorem two_roots_iff (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    (∃ q₁ q₂, 0 < q₁ ∧ q₁ < q₂ ∧ q₁ ^ (1 - a) = (1 + r) * q₁ + x ∧
      q₂ ^ (1 - a) = (1 + r) * q₂ + x) ↔ x < kbar a r := by
  constructor
  · rintro ⟨q₁, q₂, h1, h12, e1, e2⟩
    rw [eq_526_iff] at e1 e2
    by_contra hge
    push Not at hge
    have hle1 := net_le_kbar ha0 ha1 hr h1.le
    have hle2 := net_le_kbar ha0 ha1 hr (h1.trans h12).le
    have k1 := eq_qm_of_net_eq ha0 ha1 hr h1.le (by linarith)
    have k2 := eq_qm_of_net_eq ha0 ha1 hr (h1.trans h12).le (by linarith)
    rw [k1, k2] at h12
    exact lt_irrefl _ h12
  · intro hxk
    obtain ⟨qL, qH, hL0, hLm, hmH, -, hL, hH, -⟩ := exists_roots ha0 ha1 hr hx hxk
    exact ⟨qL, qH, hL0, hLm.trans hmH, eq_526_iff.mpr hL.2.2, eq_526_iff.mpr hH.2⟩

/-! ### The model link -/

/-- Nosal and Rocheteau (2011), p. 113, eq. (5.26): with `c(q) = q`, `u(q) = q^(1−a)/(1−a)`
(`0 < a < 1`) and `σ = 1`, the steady-state condition (5.25) at `q > 0` is (5.26). -/
theorem eq_525_iff_526 {ha0 : 0 < a} {ha1 : a < 1} {x q : ℝ} (hq : 0 < q) :
    ratio (Example419.prefs a ha0 ha1) q = 1 + r / 1 + x / (1 * (Example419.prefs a ha0 ha1).c q)
      ↔ q ^ (1 - a) = (1 + r) * q + x := by
  rw [Example419.prefs_ratio hq, Example419.prefs_c, div_one, one_mul,
    Real.rpow_sub hq, Real.rpow_one]
  have hqa : 0 < q ^ a := Real.rpow_pos_of_pos hq a
  rw [Real.rpow_neg hq.le]
  constructor
  · intro h
    rw [div_eq_mul_inv, h, mul_add, mul_div_cancel₀ _ hq.ne']
    ring
  · intro h
    rw [div_eq_iff hqa.ne'] at h
    field_simp
    nlinarith [h]

/-- Nosal and Rocheteau (2011), p. 113, eqs. (5.24)–(5.26): in the example with `κ ≥ 0` and
`r = β⁻¹ − 1`, `φ > 0` is a steady state of (5.24) iff `q = φ M` solves (5.26) (and then
`q < q* = 1` automatically). -/
theorem steady_iff_526 (ha0 : 0 < a) (ha1 : a < 1) {β κ M φ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : 0 < M) (hκ : 0 ≤ κ) (hφ : 0 < φ) :
    φ = Gamma (Example419.prefs a ha0 ha1) β 1 M φ - β * κ ↔
      (φ * M) ^ (1 - a) = (1 + Env.rate β) * (φ * M) + κ * M := by
  have hS := Example419.prefs_smooth (a := a) (ha0 := ha0) (ha1 := ha1)
  have hq : 0 < φ * M := mul_pos hφ hM
  have hr := Env.rate_pos hβ0 hβ1
  rw [steady_iff_525 hS hβ0 hβ1 one_pos hM hκ hφ, Example419.prefs_cinv hq.le,
    Example419.prefs_qstar, Example419.prefs_c, ← one_mul (κ * M / (1 * _)),
    ← eq_525_iff_526 (ha0 := ha0) (ha1 := ha1) (x := κ * M) hq]
  constructor
  · rintro ⟨-, h⟩
    rw [h]
    simp [Example419.prefs_c]
  · intro h
    refine ⟨?_, ?_⟩
    · rw [eq_525_iff_526 hq] at h
      by_contra hge
      push Not at hge
      have h1 : (φ * M) ^ (1 - a) ≤ φ * M := by
        calc (φ * M) ^ (1 - a) ≤ (φ * M) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge (by linarith)
          _ = φ * M := Real.rpow_one _
      have : 0 ≤ κ * M := mul_nonneg hκ hM.le
      nlinarith
    · rw [h]
      simp [Example419.prefs_c]

/-! ### The case `a = 1/2` and the two-object example -/

/-- Nosal and Rocheteau (2011), p. 113: for `a = 1/2`, `q^(1−a) = √q`. -/
theorem rpow_half (q : ℝ) : q ^ (1 - 1 / 2 : ℝ) = Real.sqrt q := by
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- Nosal and Rocheteau (2011), p. 113: for `a = 1/2`, the threshold is `κ̄ = 1/(4(1 + r))`, so
"`κ M < κ̄`" is the printed `4(1 + r) κ M < 1`. -/
theorem kbar_half (hr : 0 < r) : kbar (1 / 2) r = 1 / (4 * (1 + r)) := by
  have hB : (0 : ℝ) ≤ (1 - 1 / 2) / (1 + r) := div_nonneg (by norm_num) (by linarith)
  rw [kbar, qm, show (1 : ℝ) / (1 / 2) = 2 by norm_num, rpow_half, Real.rpow_two,
    Real.sqrt_sq hB]
  have : (1 : ℝ) + r ≠ 0 := by linarith
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 113: the printed high root
`q_{H} = ((1 + √(1 − 4(1+r)κM))/(2(1+r)))²` (with `x = κ M`). -/
noncomputable def qHf (r x : ℝ) : ℝ := ((1 + Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r))) ^ 2

/-- Nosal and Rocheteau (2011), p. 113: the printed low root
`q_{L} = ((1 − √(1 − 4(1+r)κM))/(2(1+r)))²` (with `x = κ M`). -/
noncomputable def qLf (r x : ℝ) : ℝ := ((1 - Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r))) ^ 2

/-- Nosal and Rocheteau (2011), p. 113: if `4(1 + r) κ M ≤ 1`, the printed `q_{H}` solves (5.26)
with `a = 1/2`, `√q = (1 + r) q + κ M` (for any sign of `κ M`). -/
theorem qHf_spec (hr : 0 < r) {x : ℝ} (hD : 4 * (1 + r) * x ≤ 1) :
    Real.sqrt (qHf r x) = (1 + r) * qHf r x + x := by
  have hd := Real.sqrt_nonneg (1 - 4 * (1 + r) * x)
  have hd2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - 4 * (1 + r) * x)
  have hs : 0 ≤ (1 + Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r)) :=
    div_nonneg (by linarith) (by linarith)
  rw [qHf, Real.sqrt_sq hs]
  have : (1 : ℝ) + r ≠ 0 := by linarith
  field_simp
  nlinarith [hd2]

/-- Nosal and Rocheteau (2011), p. 113: if `0 ≤ κ M` and `4(1 + r) κ M ≤ 1`, the printed `q_{L}`
solves (5.26) with `a = 1/2`. -/
theorem qLf_spec (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) (hD : 4 * (1 + r) * x ≤ 1) :
    Real.sqrt (qLf r x) = (1 + r) * qLf r x + x := by
  have hd2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - 4 * (1 + r) * x)
  have hd1 : Real.sqrt (1 - 4 * (1 + r) * x) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith
  have hs : 0 ≤ (1 - Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r)) :=
    div_nonneg (by linarith) (by linarith)
  rw [qLf, Real.sqrt_sq hs]
  have : (1 : ℝ) + r ≠ 0 := by linarith
  field_simp
  nlinarith [hd2]

/-- Nosal and Rocheteau (2011), p. 113 (T5.10): for `a = 1/2`, `κ M ≥ 0` and
`4(1 + r) κ M ≤ 1`, the nonnegative solutions of (5.26), `√q = (1 + r) q + κ M`, are exactly the
printed `q_{H}` and `q_{L}`. -/
theorem sqrt_root_iff (hr : 0 < r) {x q : ℝ} (hx : 0 ≤ x) (hD : 4 * (1 + r) * x ≤ 1)
    (hq : 0 ≤ q) : Real.sqrt q = (1 + r) * q + x ↔ q = qHf r x ∨ q = qLf r x := by
  constructor
  · intro h
    set s := Real.sqrt q with hs
    have hsq : s ^ 2 = q := Real.sq_sqrt hq
    have hd2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - 4 * (1 + r) * x)
    have key : (2 * (1 + r) * s - 1) ^ 2 = Real.sqrt (1 - 4 * (1 + r) * x) ^ 2 := by
      rw [hd2]
      rw [← hsq] at h
      nlinarith [h]
    have h1 : (1 : ℝ) + r ≠ 0 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp key with k | k
    · left
      rw [qHf, ← hsq]
      congr 1
      field_simp
      linarith
    · right
      rw [qLf, ← hsq]
      congr 1
      field_simp
      linarith
  · rintro (h | h) <;> rw [h]
    · exact qHf_spec hr hD
    · exact qLf_spec hr hx hD

/-- Nosal and Rocheteau (2011), p. 113: for `κ M > 0` and `4(1 + r) κ M < 1`,
`0 < q_{L} < q_{H}`. -/
theorem qLf_pos_lt_qHf (hr : 0 < r) {x : ℝ} (hx : 0 < x) (hD : 4 * (1 + r) * x < 1) :
    0 < qLf r x ∧ qLf r x < qHf r x := by
  have hD0 : 0 < 1 - 4 * (1 + r) * x := by linarith
  have hd := Real.sqrt_pos.mpr hD0
  have hd1 : Real.sqrt (1 - 4 * (1 + r) * x) < 1 := by
    have := Real.sqrt_lt_sqrt hD0.le (by nlinarith : 1 - 4 * (1 + r) * x < 1)
    rwa [Real.sqrt_one] at this
  have h2 : 0 < 2 * (1 + r) := by linarith
  have hm : 0 < (1 - Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r)) :=
    div_pos (by linarith) h2
  refine ⟨by rw [qLf]; positivity, ?_⟩
  rw [qLf, qHf]
  have : (1 - Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r)) <
      (1 + Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r)) :=
    div_lt_div_of_pos_right (by linarith) h2
  exact pow_lt_pow_left₀ this hm.le two_ne_zero

/-- Nosal and Rocheteau (2011), p. 113 (T5.10): for `a = 1/2` and `κ M > 0`, (5.26) has two
positive roots iff `4(1 + r) κ M < 1`. -/
theorem two_roots_iff_half (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    (∃ q₁ q₂, 0 < q₁ ∧ q₁ < q₂ ∧ Real.sqrt q₁ = (1 + r) * q₁ + x ∧
      Real.sqrt q₂ = (1 + r) * q₂ + x) ↔ 4 * (1 + r) * x < 1 := by
  have h := two_roots_iff (a := 1 / 2) (r := r) (by norm_num) (by norm_num) hr hx
  simp only [rpow_half] at h
  rw [h, kbar_half hr, lt_div_iff₀ (by linarith)]
  constructor <;> intro h' <;> linarith

/-- Nosal and Rocheteau (2011), p. 113 (non-vacuity): with `a = 1/2`, `r = 1` and `κ M = 1/16`
there are two monetary steady states. -/
theorem two_roots_instance :
    ∃ q₁ q₂, 0 < q₁ ∧ q₁ < q₂ ∧ Real.sqrt q₁ = (1 + 1) * q₁ + 1 / 16 ∧
      Real.sqrt q₂ = (1 + 1) * q₂ + 1 / 16 :=
  (two_roots_iff_half one_pos (by norm_num)).mpr (by norm_num)

/-- Nosal and Rocheteau (2011), p. 114: a steady-state monetary equilibrium of the example
`u(q) = 2√q`, `c(q) = q`, `σ = 1` (that is, `a = 1/2`) in which an object with `x = κ M` is used
as money: a positive root of `√q = (1 + r) q + x`. -/
def ExistsSS (r x : ℝ) : Prop := ∃ q, 0 < q ∧ Real.sqrt q = (1 + r) * q + x

/-- Nosal and Rocheteau (2011), p. 114: such a steady state exists iff `4(1 + r) κ M ≤ 1` (the
book states the sufficient condition `4(1 + r) κ M < 1`). -/
theorem existsSS_iff (hr : 0 < r) {x : ℝ} : ExistsSS r x ↔ 4 * (1 + r) * x ≤ 1 := by
  constructor
  · rintro ⟨q, hq, h⟩
    have hsq := Real.sq_sqrt hq.le
    have key : (2 * (1 + r) * Real.sqrt q - 1) ^ 2 = 1 - 4 * (1 + r) * x := by
      linear_combination (-4 * (1 + r)) * h + (4 * (1 + r) ^ 2) * hsq
    nlinarith [sq_nonneg (2 * (1 + r) * Real.sqrt q - 1)]
  · intro hD
    refine ⟨qHf r x, ?_, qHf_spec hr hD⟩
    have hd := Real.sqrt_nonneg (1 - 4 * (1 + r) * x)
    have : 0 < (1 + Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r)) :=
      div_pos (by linarith) (by linarith)
    rw [qHf]
    positivity

/-- Nosal and Rocheteau (2011), p. 114 (the two-object corollary): if `κ₂ M₂ > κ₁ M₁`, whenever
there is an equilibrium where object 2 is money there is one where object 1 is money. -/
theorem two_objects (hr : 0 < r) {κ₁ M₁ κ₂ M₂ : ℝ} (h : κ₁ * M₁ < κ₂ * M₂)
    (h2 : ExistsSS r (κ₂ * M₂)) : ExistsSS r (κ₁ * M₁) := by
  rw [existsSS_iff hr] at h2 ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), p. 114 ("but the reverse is not true"): with `r = 1`,
`κ₁ M₁ = 1/16 < κ₂ M₂ = 1`, object 1 can be money and object 2 cannot. -/
theorem two_objects_converse_false :
    ∃ r κ₁ M₁ κ₂ M₂ : ℝ, 0 < r ∧ 0 < κ₁ ∧ 0 < M₁ ∧ 0 < κ₂ ∧ 0 < M₂ ∧ κ₁ * M₁ < κ₂ * M₂ ∧
      ExistsSS r (κ₁ * M₁) ∧ ¬ ExistsSS r (κ₂ * M₂) := by
  refine ⟨1, 1 / 16, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, (existsSS_iff one_pos).mpr (by norm_num), ?_⟩
  rw [existsSS_iff one_pos]
  norm_num

/-! ### Comparative statics -/

/-- Nosal and Rocheteau (2011), p. 114 (T5.11): the high steady state strictly decreases in
`κ M`. -/
theorem highRoot_anti (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x x' q q' : ℝ} (hxx : x < x')
    (h : IsHighRoot a r x q) (h' : IsHighRoot a r x' q') : q' < q := by
  by_contra hle
  push Not at hle
  have hm := (qm_pos ha1 hr).le
  have := (net_strictAntiOn ha0 ha1 hr).antitoneOn ⟨hm.trans h.1, h.1⟩ ⟨hm.trans h'.1, h'.1⟩ hle
  rw [h.2, h'.2] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 114 (T5.11): the low steady state strictly increases in
`κ M`. -/
theorem lowRoot_mono (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x x' q q' : ℝ} (hxx : x < x')
    (h : IsLowRoot a r x q) (h' : IsLowRoot a r x' q') : q < q' := by
  by_contra hle
  push Not at hle
  have := (net_strictMonoOn ha0 ha1 hr).monotoneOn ⟨h'.1, h'.2.1⟩ ⟨h.1, h.2.1⟩ hle
  rw [h.2.2, h'.2.2] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 114 (T5.11): `q_{H}^ss` strictly decreases in `κ`. -/
theorem highRoot_anti_kappa (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {κ κ' M q q' : ℝ}
    (hM : 0 < M) (hκ : κ < κ') (h : IsHighRoot a r (κ * M) q) (h' : IsHighRoot a r (κ' * M) q') :
    q' < q :=
  highRoot_anti ha0 ha1 hr (mul_lt_mul_of_pos_right hκ hM) h h'

/-- Nosal and Rocheteau (2011), p. 114 (T5.11, money is not neutral): `q_{H}^ss` strictly
decreases in `M`. -/
theorem highRoot_anti_M (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {κ M M' q q' : ℝ}
    (hκ : 0 < κ) (hM : M < M') (h : IsHighRoot a r (κ * M) q) (h' : IsHighRoot a r (κ * M') q') :
    q' < q :=
  highRoot_anti ha0 ha1 hr (mul_lt_mul_of_pos_left hM hκ) h h'

/-- Nosal and Rocheteau (2011), p. 114 (T5.11): `q_{L}^ss` strictly increases in `κ`. -/
theorem lowRoot_mono_kappa (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {κ κ' M q q' : ℝ}
    (hM : 0 < M) (hκ : κ < κ') (h : IsLowRoot a r (κ * M) q) (h' : IsLowRoot a r (κ' * M) q') :
    q < q' :=
  lowRoot_mono ha0 ha1 hr (mul_lt_mul_of_pos_right hκ hM) h h'

/-- Nosal and Rocheteau (2011), p. 114 (T5.11): `q_{L}^ss` strictly increases in `M`. -/
theorem lowRoot_mono_M (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {κ M M' q q' : ℝ}
    (hκ : 0 < κ) (hM : M < M') (h : IsLowRoot a r (κ * M) q) (h' : IsLowRoot a r (κ * M') q') :
    q < q' :=
  lowRoot_mono ha0 ha1 hr (mul_lt_mul_of_pos_left hM hκ) h h'

/-- Nosal and Rocheteau (2011), p. 113: for `κ M < κ̄` the low root lies strictly below `q_{m}`. -/
theorem lowRoot_lt_qm (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x q : ℝ} (hxk : x < kbar a r)
    (h : IsLowRoot a r x q) : q < qm a r := by
  refine lt_of_le_of_ne h.2.1 (fun he => ?_)
  have := h.2.2
  rw [he, net_qm ha0 ha1 hr] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 113: for `κ M < κ̄` the high root lies strictly above `q_{m}`. -/
theorem qm_lt_highRoot (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x q : ℝ} (hxk : x < kbar a r)
    (h : IsHighRoot a r x q) : qm a r < q := by
  refine lt_of_le_of_ne h.1 (fun he => ?_)
  have := h.2
  rw [← he, net_qm ha0 ha1 hr] at this
  linarith

/-! ### Dynamics (5.27) -/

/-- Nosal and Rocheteau (2011), p. 114, eq. (5.27): the right side
`G(q_{t+1}) = β q_{t+1}^(1−a) − β κ M` (with `x = κ M`). -/
noncomputable def G (a β x q : ℝ) : ℝ := β * q ^ (1 - a) - β * x

/-- Nosal and Rocheteau (2011), p. 114, eq. (5.27): in the example (`σ = 1`), multiplying (5.24)
by `M` gives (5.27) in `q = φ M`, as long as `q_{t+1} < q* = 1`. -/
theorem eq_527 (ha0 : 0 < a) (ha1 : a < 1) {β κ M φ1 : ℝ} (hM : 0 < M) (hφ1 : 0 < φ1)
    (hlt : φ1 * M < 1) :
    (Gamma (Example419.prefs a ha0 ha1) β 1 M φ1 - β * κ) * M = G a β (κ * M) (φ1 * M) := by
  have hS := Example419.prefs_smooth (a := a) (ha0 := ha0) (ha1 := ha1)
  have hq : 0 < φ1 * M := mul_pos hφ1 hM
  have hc : φ1 * M < (Example419.prefs a ha0 ha1).c (Example419.prefs a ha0 ha1).qstar := by
    rw [Example419.prefs_qstar, Example419.prefs_c]; exact hlt
  rw [Gamma_of_lt hS hq hc, Example419.prefs_cinv hq.le, Example419.prefs_ratio hq, G]
  have hsplit : (φ1 * M) ^ (1 - a) = (φ1 * M) * (φ1 * M) ^ (-a) := by
    rw [show (1 : ℝ) - a = 1 + -a by ring, Real.rpow_add hq, Real.rpow_one]
  rw [hsplit]
  ring

/-- Nosal and Rocheteau (2011), pp. 113–114, eqs. (5.24) and (5.27): for prices with
`0 < φ_t M < 1` the solutions of (5.24) are exactly the paths `q_t = φ_t M` of (5.27). -/
theorem isPortPath_iff_527 (ha0 : 0 < a) (ha1 : a < 1) {β κ M : ℝ} (hM : 0 < M) {φ : ℕ → ℝ}
    (hφ : ∀ t, 0 < φ t ∧ φ t * M < 1) :
    IsPortPath (Example419.prefs a ha0 ha1) β 1 κ M φ ↔
      IsPath (G a β (κ * M)) (fun t => φ t * M) := by
  constructor
  · intro h t
    rw [← eq_527 ha0 ha1 hM (hφ (t + 1)).1 (hφ (t + 1)).2, ← (h t).2]
  · intro h t
    refine ⟨(hφ t).1.le, ?_⟩
    have := h t
    rw [← eq_527 ha0 ha1 hM (hφ (t + 1)).1 (hφ (t + 1)).2] at this
    exact mul_right_cancel₀ hM.ne' this

/-- Nosal and Rocheteau (2011), p. 114: `β (1 + r) = 1` with `r = β⁻¹ − 1`. -/
theorem beta_mul_one_add_rate {β : ℝ} (hβ0 : 0 < β) : β * (1 + Env.rate β) = 1 := by
  rw [Env.rate]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 114: `G(q) − q = β (N(q) − κ M)`, so the fixed points of (5.27)
are the roots of (5.26). -/
theorem G_sub_self {β x q : ℝ} (hβ0 : 0 < β) : G a β x q - q = β * (net a (Env.rate β) q - x) := by
  have := beta_mul_one_add_rate hβ0
  unfold G net
  linear_combination q * this

/-- Nosal and Rocheteau (2011), p. 114: `G` is strictly increasing on `[0, ∞)`. -/
theorem G_strictMonoOn (ha1 : a < 1) {β x : ℝ} (hβ0 : 0 < β) :
    StrictMonoOn (G a β x) (Set.Ici 0) := by
  intro q (hq : 0 ≤ q) q' _ hlt
  have := Real.rpow_lt_rpow hq hlt (by linarith : (0 : ℝ) < 1 - a)
  unfold G
  nlinarith

/-- Nosal and Rocheteau (2011), p. 114: `G` is continuous. -/
theorem G_continuous (ha1 : a < 1) {β x : ℝ} : Continuous (G a β x) :=
  (continuous_const.mul (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 1 - a))).sub
    continuous_const

/-- Nosal and Rocheteau (2011), p. 114, Fig. 5.5: `G(0) = −β κ M`. -/
theorem G_zero (ha1 : a < 1) {β x : ℝ} : G a β x 0 = -(β * x) := by
  simp [G, Real.zero_rpow (by linarith : (1 - a) ≠ 0)]

/-- Nosal and Rocheteau (2011), p. 114: `G'(q) = β (1 − a) q^(−a)` for `q > 0`. -/
theorem hasDerivAt_G {β x q : ℝ} (hq : 0 < q) :
    HasDerivAt (G a β x) (β * (1 - a) * q ^ (-a)) q := by
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl hq.ne')).const_mul β).sub_const
    (β * x)
  rw [show (1 : ℝ) - a - 1 = -a by ring] at h
  change HasDerivAt (fun y => β * y ^ (1 - a) - β * x) _ q
  convert h using 1
  ring

/-- Nosal and Rocheteau (2011), p. 114: `(1 − a) q_{m}^(−a) = 1 + r`. -/
theorem one_sub_mul_qm_rpow (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) :
    (1 - a) * qm a r ^ (-a) = 1 + r := by
  rw [Real.rpow_neg (qm_pos ha1 hr).le, qm_rpow ha0 ha1 hr]
  have : (1 : ℝ) - a ≠ 0 := by linarith
  field_simp

/-- Nosal and Rocheteau (2011), p. 114 (T5.12): `G'(q) > 1` below the peak `q_{m}`; in particular
`G'(q_{L}) > 1`. -/
theorem one_lt_deriv_G_low (ha0 : 0 < a) (ha1 : a < 1) {β q : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hq : 0 < q) (hqm : q < qm a (Env.rate β)) : 1 < β * (1 - a) * q ^ (-a) := by
  have hr := Env.rate_pos hβ0 hβ1
  have h1 := Real.rpow_lt_rpow_of_neg hq hqm (by linarith : -a < 0)
  have h2 := one_sub_mul_qm_rpow ha0 ha1 hr
  have h3 := beta_mul_one_add_rate hβ0
  have : (1 - a) * qm a (Env.rate β) ^ (-a) < (1 - a) * q ^ (-a) :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  nlinarith

/-- Nosal and Rocheteau (2011), p. 114 (T5.12): `G'(q) < 1` above the peak `q_{m}`; in particular
`G'(q_{H}) < 1`. -/
theorem deriv_G_high_lt_one (ha0 : 0 < a) (ha1 : a < 1) {β q : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hqm : qm a (Env.rate β) < q) : β * (1 - a) * q ^ (-a) < 1 := by
  have hr := Env.rate_pos hβ0 hβ1
  have h1 := Real.rpow_lt_rpow_of_neg (qm_pos ha1 hr) hqm (by linarith : -a < 0)
  have h2 := one_sub_mul_qm_rpow ha0 ha1 hr
  have h3 := beta_mul_one_add_rate hβ0
  have : (1 - a) * q ^ (-a) < (1 - a) * qm a (Env.rate β) ^ (-a) :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  nlinarith

/-- Nosal and Rocheteau (2011), p. 114: `N < κ M` strictly below the low root. -/
theorem net_lt_of_lt_low (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x qL q : ℝ}
    (hL : IsLowRoot a r x qL) (hq : 0 ≤ q) (hlt : q < qL) : net a r q < x := by
  have := (net_strictMonoOn ha0 ha1 hr) ⟨hq, (hlt.trans_le hL.2.1).le⟩ ⟨hL.1, hL.2.1⟩ hlt
  rwa [hL.2.2] at this

/-- Nosal and Rocheteau (2011), p. 114: `N < κ M` strictly above the high root. -/
theorem net_lt_of_gt_high (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x qH q : ℝ}
    (hH : IsHighRoot a r x qH) (hlt : qH < q) : net a r q < x := by
  have hm := (qm_pos ha1 hr).le
  have := (net_strictAntiOn ha0 ha1 hr) ⟨hm.trans hH.1, hH.1⟩
    ⟨(hm.trans hH.1).trans hlt.le, hH.1.trans hlt.le⟩ hlt
  rwa [hH.2] at this

/-- Nosal and Rocheteau (2011), p. 114: `N ≥ κ M` between the roots. -/
theorem le_net_of_mem (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x qL qH q : ℝ}
    (hL : IsLowRoot a r x qL) (hH : IsHighRoot a r x qH) (h1 : qL ≤ q) (h2 : q ≤ qH) :
    x ≤ net a r q := by
  have hq : 0 ≤ q := hL.1.trans h1
  rcases le_total q (qm a r) with hm | hm
  · have := (net_strictMonoOn ha0 ha1 hr).monotoneOn ⟨hL.1, hL.2.1⟩ ⟨hq, hm⟩ h1
    rwa [hL.2.2] at this
  · have := (net_strictAntiOn ha0 ha1 hr).antitoneOn ⟨hq, hm⟩ ⟨hq.trans h2, hm.trans h2⟩ h2
    rwa [hH.2] at this

/-- Nosal and Rocheteau (2011), p. 114: `N > κ M` strictly between the roots. -/
theorem lt_net_of_mem (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x qL qH q : ℝ}
    (hL : IsLowRoot a r x qL) (hH : IsHighRoot a r x qH) (h1 : qL < q) (h2 : q < qH) :
    x < net a r q := by
  have hq : 0 ≤ q := hL.1.trans h1.le
  rcases le_total q (qm a r) with hm | hm
  · have := (net_strictMonoOn ha0 ha1 hr) ⟨hL.1, hL.2.1⟩ ⟨hq, hm⟩ h1
    rwa [hL.2.2] at this
  · have := (net_strictAntiOn ha0 ha1 hr) ⟨hq, hm⟩ ⟨hq.trans h2.le, hm.trans h2.le⟩ h2
    rwa [hH.2] at this

/-- Nosal and Rocheteau (2011), p. 114: the roots of (5.26) are fixed points of (5.27). -/
theorem G_root {β x q : ℝ} (hβ0 : 0 < β) (h : net a (Env.rate β) q = x) : G a β x q = q := by
  have := G_sub_self (a := a) (x := x) (q := q) hβ0
  rw [h, sub_self, mul_zero] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 114: the limit of a convergent path of (5.27) is a fixed
point. -/
theorem limit_fixed (ha1 : a < 1) {β x L : ℝ} {p : ℕ → ℝ} (hp : IsPath (G a β x) p)
    (hL : Tendsto p atTop (𝓝 L)) : G a β x L = L := by
  have hshift : Tendsto (fun t => p (t + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have hG : Tendsto (fun t => G a β x (p (t + 1))) atTop (𝓝 (G a β x L)) :=
    ((G_continuous ha1).tendsto L).comp hshift
  exact (tendsto_nhds_unique hL (hG.congr (fun t => (hp t).symm))).symm

/-- Nosal and Rocheteau (2011), p. 114, Fig. 5.5 (T5.12): for `0 < κ M < κ̄`, every nonnegative
path of (5.27) with `q_0 < q_{H}` converges to the low steady state `q_{L}`. -/
theorem tendsto_lowRoot (ha0 : 0 < a) (ha1 : a < 1) {β x qL qH : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hx : 0 < x) (hL : IsLowRoot a (Env.rate β) x qL)
    (hH : IsHighRoot a (Env.rate β) x qH) {p : ℕ → ℝ} (hp : IsPath (G a β x) p)
    (hnn : ∀ t, 0 ≤ p t) (h0 : p 0 < qH) : Tendsto p atTop (𝓝 qL) := by
  have hr := Env.rate_pos hβ0 hβ1
  have hGL := G_root hβ0 hL.2.2
  have hGH := G_root hβ0 hH.2
  have hmono := G_strictMonoOn (x := x) ha1 hβ0
  have hLH : qL ≤ qH := hL.2.1.trans hH.1
  rcases le_or_gt qL (p 0) with hA | hB
  · -- the path decreases to `q_L`
    have hall : ∀ t, qL ≤ p t ∧ p t < qH := by
      intro t
      induction t with
      | zero => exact ⟨hA, h0⟩
      | succ n ih =>
        refine ⟨?_, ?_⟩
        · by_contra hlt
          push Not at hlt
          have := hmono (Set.mem_Ici.mpr (hnn (n + 1))) (Set.mem_Ici.mpr hL.1) hlt
          rw [hGL, ← hp n] at this
          linarith [ih.1]
        · by_contra hge
          push Not at hge
          have := hmono.monotoneOn (Set.mem_Ici.mpr (hL.1.trans hLH)) (Set.mem_Ici.mpr (hnn _)) hge
          rw [hGH, ← hp n] at this
          linarith [ih.2]
    have hanti : Antitone p := antitone_nat_of_succ_le (fun t => by
      have h1 := le_net_of_mem ha0 ha1 hr hL hH (hall (t + 1)).1 (hall (t + 1)).2.le
      have h2 := G_sub_self (a := a) (x := x) (q := p (t + 1)) hβ0
      rw [← hp t] at h2
      nlinarith)
    have hbdd : BddBelow (Set.range p) := ⟨qL, by rintro _ ⟨t, rfl⟩; exact (hall t).1⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ t, p t
    have hL1 : qL ≤ L := le_ciInf (fun t => (hall t).1)
    have hL2 : L < qH := (ciInf_le hbdd 0).trans_lt h0
    have hfix := limit_fixed ha1 hp hlim
    have hnet : net a (Env.rate β) L = x := by
      have := G_sub_self (a := a) (x := x) (q := L) hβ0
      rw [hfix, sub_self] at this
      have : net a (Env.rate β) L - x = 0 := by
        rcases mul_eq_zero.mp this.symm with h | h
        · exact absurd h hβ0.ne'
        · exact h
      linarith
    rcases hL1.lt_or_eq with hlt | heq
    · exact absurd hnet (lt_net_of_mem ha0 ha1 hr hL hH hlt hL2).ne'
    · rw [heq]; exact hlim
  · -- the path increases to `q_L`
    have hall : ∀ t, p t ≤ qL := by
      intro t
      induction t with
      | zero => exact hB.le
      | succ n ih =>
        by_contra hlt
        push Not at hlt
        have := hmono (Set.mem_Ici.mpr hL.1) (Set.mem_Ici.mpr (hnn _)) hlt
        rw [hGL, ← hp n] at this
        linarith
    have hmon : Monotone p := monotone_nat_of_le_succ (fun t => by
      have h1 : net a (Env.rate β) (p (t + 1)) ≤ x := by
        rcases (hall (t + 1)).lt_or_eq with hlt | heq
        · exact (net_lt_of_lt_low ha0 ha1 hr hL (hnn _) hlt).le
        · rw [heq]; exact hL.2.2.le
      have h2 := G_sub_self (a := a) (x := x) (q := p (t + 1)) hβ0
      rw [← hp t] at h2
      nlinarith)
    have hp1 : 0 < p 1 := by
      refine lt_of_le_of_ne (hnn 1) (fun he => ?_)
      have := hp 0
      rw [← he, G_zero ha1] at this
      have := hnn 0
      nlinarith [mul_pos hβ0 hx]
    have hbdd : BddAbove (Set.range p) := ⟨qL, by rintro _ ⟨t, rfl⟩; exact hall t⟩
    have hlim := tendsto_atTop_ciSup hmon hbdd
    set L := ⨆ t, p t
    have hL1 : L ≤ qL := ciSup_le hall
    have hL0 : 0 < L := hp1.trans_le (le_ciSup hbdd 1)
    have hfix := limit_fixed ha1 hp hlim
    have hnet : net a (Env.rate β) L = x := by
      have := G_sub_self (a := a) (x := x) (q := L) hβ0
      rw [hfix, sub_self] at this
      have : net a (Env.rate β) L - x = 0 := by
        rcases mul_eq_zero.mp this.symm with h | h
        · exact absurd h hβ0.ne'
        · exact h
      linarith
    rcases hL1.lt_or_eq with hlt | heq
    · exact absurd hnet (net_lt_of_lt_low ha0 ha1 hr hL hL0.le hlt).ne
    · rw [heq] at hlim; exact hlim

/-- Nosal and Rocheteau (2011), p. 114, Fig. 5.5 (T5.12, a continuum of equilibria): for
`0 < κ M < κ̄`, every `q_0 ∈ (0, q_{H})` starts a path of (5.27) with values in `(0, q_{H})`. -/
theorem exists_path (ha1 : a < 1) {β x qH : ℝ} (hβ0 : 0 < β) (hx : 0 < x)
    (hH : IsHighRoot a (Env.rate β) x qH) (hqH : 0 < qH) {y : ℝ} (hy : y ∈ Set.Ioo 0 qH) :
    ∃ p : ℕ → ℝ, p 0 = y ∧ IsPath (G a β x) p ∧ ∀ t, p t ∈ Set.Ioo 0 qH := by
  have hGH := G_root hβ0 hH.2
  have hpre : ∀ w : Set.Ioo 0 qH, ∃ v : Set.Ioo 0 qH, G a β x v = w := by
    intro w
    have himg := intermediate_value_Ioo hqH.le (G_continuous (β := β) (x := x) ha1).continuousOn
    rw [G_zero ha1, hGH] at himg
    have hw : (w : ℝ) ∈ Set.Ioo (-(β * x)) qH := ⟨by linarith [w.2.1, mul_pos hβ0 hx], w.2.2⟩
    obtain ⟨v, hv, hvw⟩ := himg hw
    exact ⟨⟨v, hv⟩, hvw⟩
  choose f hf using hpre
  refine ⟨fun n => (f^[n] ⟨y, hy⟩ : Set.Ioo 0 qH), rfl, fun t => ?_,
    fun t => (f^[t] ⟨y, hy⟩).2⟩
  change ((f^[t] ⟨y, hy⟩ : Set.Ioo 0 qH) : ℝ) = G a β x (f^[t + 1] ⟨y, hy⟩)
  rw [Function.iterate_succ_apply', hf]

/-- Nosal and Rocheteau (2011), p. 114, Fig. 5.5 (T5.12): for `0 < κ M < κ̄`, a nonnegative path of
(5.27) starting above `q_{H}` is strictly increasing and unbounded (core
`PhaseLine.path_unbounded_of_above`). -/
theorem unbounded_of_gt_high (ha0 : 0 < a) (ha1 : a < 1) {β x qH : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hH : IsHighRoot a (Env.rate β) x qH) {p : ℕ → ℝ} (hp : IsPath (G a β x) p)
    (hnn : ∀ t, 0 ≤ p t) (h0 : qH < p 0) : StrictMono p ∧ Tendsto p atTop atTop := by
  have hr := Env.rate_pos hβ0 hβ1
  have hGH := G_root hβ0 hH.2
  have hqH : 0 ≤ qH := (qm_pos ha1 hr).le.trans hH.1
  refine path_unbounded_of_above (xss := qH) (fun y hy => ?_) (fun y hy => ?_)
    (G_continuous ha1).continuousOn hp hnn h0
  · have := (G_strictMonoOn (x := x) ha1 hβ0).monotoneOn (Set.mem_Ici.mpr hy.1)
      (Set.mem_Ici.mpr hqH) hy.2
    rwa [hGH] at this
  · have h1 := net_lt_of_gt_high ha0 ha1 hr hH hy
    have h2 := G_sub_self (a := a) (x := x) (q := y) hβ0
    nlinarith

/-- Nosal and Rocheteau (2011), p. 114, Fig. 5.5 (T5.12): for `0 < κ M < κ̄`, a nonnegative path
of (5.27) converges to the high steady state `q_{H}` iff it is the stationary path `q_t = q_{H}`. -/
theorem tendsto_highRoot_iff (ha0 : 0 < a) (ha1 : a < 1) {β x qL qH : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hx : 0 < x) (hxk : x < kbar a (Env.rate β))
    (hL : IsLowRoot a (Env.rate β) x qL) (hH : IsHighRoot a (Env.rate β) x qH) {p : ℕ → ℝ}
    (hp : IsPath (G a β x) p) (hnn : ∀ t, 0 ≤ p t) :
    Tendsto p atTop (𝓝 qH) ↔ ∀ t, p t = qH := by
  have hr := Env.rate_pos hβ0 hβ1
  have hGH := G_root hβ0 hH.2
  have hqLH : qL < qH := (lowRoot_lt_qm ha0 ha1 hr hxk hL).trans_le hH.1
  have hqH : 0 ≤ qH := hL.1.trans hqLH.le
  constructor
  · intro hlim
    rcases lt_trichotomy (p 0) qH with hlt | heq | hgt
    · have := tendsto_nhds_unique (tendsto_lowRoot ha0 ha1 hβ0 hβ1 hx hL hH hp hnn hlt) hlim
      linarith
    · intro t
      induction t with
      | zero => exact heq
      | succ n ih =>
        have := hp n
        rw [ih, ← hGH] at this
        exact ((G_strictMonoOn (x := x) ha1 hβ0).injOn (Set.mem_Ici.mpr (hnn _))
          (Set.mem_Ici.mpr hqH) this.symm)
    · exact absurd (unbounded_of_gt_high ha0 ha1 hβ0 hβ1 hH hp hnn hgt).2
        (not_tendsto_atTop_of_tendsto_nhds hlim)
  · intro h
    rw [show p = fun _ => qH from funext h]
    exact tendsto_const_nhds

/-! ### Commodity money, `κ < 0` -/

/-- Nosal and Rocheteau (2011), pp. 114–115 (T5.13): for `κ M < 0`, (5.26) has a unique positive
root. -/
theorem commodity_root (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x : ℝ} (hx : x < 0) :
    ∃! q, 0 < q ∧ net a r q = x := by
  set N := 1 + -x / r with hN
  have hN1 : 1 ≤ N := by
    have : 0 ≤ -x / r := div_nonneg (by linarith) hr.le
    linarith
  have hnetN : net a r N < x := by
    have h1 : N ^ (1 - a) ≤ N := by
      calc N ^ (1 - a) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N := Real.rpow_one N
    have h2 : r * N = r + -x := by rw [hN]; field_simp
    unfold net
    nlinarith
  have hmem : x ∈ Set.Ioo (net a r N) (net a r 0) := by
    rw [net_zero ha1]; exact ⟨hnetN, hx⟩
  obtain ⟨q, hq, hqx⟩ := intermediate_value_Ioo' (by linarith : (0 : ℝ) ≤ N)
    (net_continuous ha1).continuousOn hmem
  refine ⟨q, ⟨hq.1, hqx⟩, fun q' ⟨hq', hq'x⟩ => ?_⟩
  by_contra hne
  have key : ∀ y z : ℝ, 0 < y → y < z → net a r y = x → net a r z = x → False := by
    intro y z hy hyz ey ez
    have := chord_lt (net_strictConcaveOn (r := r) ha0 ha1) le_rfl hy hyz
    rw [net_zero ha1, ey, ez, mul_zero, zero_add] at this
    have hw : 0 < (y - 0) / (z - 0) := div_pos (by linarith) (by linarith)
    have hw1 : (y - 0) / (z - 0) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact key q' q hq' h hq'x hqx
  · exact key q q' hq.1 h hqx hq'x

/-- Nosal and Rocheteau (2011), p. 115: for `κ M < 0` and `q_{c}` the root of (5.26), `N > κ M` on
`[0, q_{c})`. -/
theorem commodity_lt_net (ha0 : 0 < a) (ha1 : a < 1) {x qc q : ℝ} (hx : x < 0)
    (hc : 0 < qc ∧ net a r qc = x) (hq : 0 ≤ q) (hlt : q < qc) : x < net a r q := by
  rcases hq.lt_or_eq with hq0 | hq0
  · have := chord_lt (net_strictConcaveOn (r := r) ha0 ha1) le_rfl hq0 hlt
    rw [net_zero ha1, hc.2, mul_zero, zero_add] at this
    have hw : 0 < (q - 0) / (qc - 0) := div_pos (by linarith) (by linarith)
    have hw1 : (q - 0) / (qc - 0) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  · rw [← hq0, net_zero ha1]; exact hx

/-- Nosal and Rocheteau (2011), p. 115: for `κ M < 0`, `N < κ M` above the root `q_{c}`. -/
theorem commodity_net_lt (ha0 : 0 < a) (ha1 : a < 1) {x qc q : ℝ} (hx : x < 0)
    (hc : 0 < qc ∧ net a r qc = x) (hlt : qc < q) : net a r q < x := by
  have := chord_lt (net_strictConcaveOn (r := r) ha0 ha1) le_rfl hc.1 hlt
  rw [net_zero ha1, hc.2, mul_zero, zero_add] at this
  have hw : 0 < (qc - 0) / (q - 0) := div_pos (by linarith [hc.1]) (by linarith [hc.1])
  have hw1 : (qc - 0) / (q - 0) < 1 := by rw [div_lt_one (by linarith [hc.1])]; linarith
  by_contra hge
  push Not at hge
  nlinarith

/-- Nosal and Rocheteau (2011), p. 115: the commodity-money steady state lies below `q* = 1`
(so (5.27) is the relevant branch of (5.24)) iff `−κ M < r`. -/
theorem commodity_root_lt_one (ha0 : 0 < a) (ha1 : a < 1) {x qc : ℝ} (hx : x < 0)
    (hc : 0 < qc ∧ net a r qc = x) : qc < 1 ↔ -x < r := by
  constructor
  · intro h
    have := commodity_net_lt ha0 ha1 hx hc h
    rw [net_one] at this
    linarith
  · intro h
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with hlt | heq
    · have := commodity_lt_net ha0 ha1 hx hc zero_le_one hlt
      rw [net_one] at this
      linarith
    · have := hc.2
      rw [← heq, net_one] at this
      linarith

/-- Nosal and Rocheteau (2011), p. 115 (T5.13): for `κ M < 0`, the unique bounded nonnegative path
of (5.27) is the stationary one, `q_t = q_{c}`. -/
theorem commodity_unique_path (ha0 : 0 < a) (ha1 : a < 1) {β x qc : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hx : x < 0) (hc : 0 < qc ∧ net a (Env.rate β) qc = x) {p : ℕ → ℝ}
    (hp : IsPath (G a β x) p) (hnn : ∀ t, 0 ≤ p t) (hB : ∃ B, ∀ t, p t ≤ B) (t : ℕ) :
    p t = qc := by
  have hr := Env.rate_pos hβ0 hβ1
  have hGc := G_root hβ0 hc.2
  have hmono := G_strictMonoOn (x := x) ha1 hβ0
  set p' : ℕ → ℝ := fun s => p (t + s) with hp'
  have hp'path : IsPath (G a β x) p' := fun s => by
    simp only [hp']
    rw [show t + (s + 1) = t + s + 1 by ring]
    exact hp (t + s)
  have hnn' : ∀ s, 0 ≤ p' s := fun s => hnn _
  have h0 : p' 0 = p t := by simp [hp']
  rw [← h0]
  rcases lt_trichotomy (p' 0) qc with hlt | heq | hgt
  · exfalso
    have hall : ∀ s, p' s < qc := by
      intro s
      induction s with
      | zero => exact hlt
      | succ n ih =>
        by_contra hge
        push Not at hge
        have := hmono.monotoneOn (Set.mem_Ici.mpr hc.1.le) (Set.mem_Ici.mpr (hnn' _)) hge
        rw [hGc, ← hp'path n] at this
        linarith
    have hanti : Antitone p' := antitone_nat_of_succ_le (fun s => by
      have h1 := commodity_lt_net ha0 ha1 hx hc (hnn' (s + 1)) (hall (s + 1))
      have h2 := G_sub_self (a := a) (x := x) (q := p' (s + 1)) hβ0
      rw [← hp'path s] at h2
      nlinarith)
    have hbdd : BddBelow (Set.range p') := ⟨0, by rintro _ ⟨s, rfl⟩; exact hnn' s⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ s, p' s
    have hL0 : 0 ≤ L := le_ciInf hnn'
    have hL1 : L < qc := (ciInf_le hbdd 0).trans_lt hlt
    have hfix := limit_fixed ha1 hp'path hlim
    have h1 := commodity_lt_net ha0 ha1 hx hc hL0 hL1
    have h2 := G_sub_self (a := a) (x := x) (q := L) hβ0
    rw [hfix, sub_self] at h2
    nlinarith
  · exact heq
  · exfalso
    obtain ⟨B, hB⟩ := hB
    have hu := (path_unbounded_of_above (xss := qc) (fun y hy => by
        have := hmono.monotoneOn (Set.mem_Ici.mpr hy.1) (Set.mem_Ici.mpr hc.1.le) hy.2
        rwa [hGc] at this) (fun y hy => by
        have h1 := commodity_net_lt ha0 ha1 hx hc hy
        have h2 := G_sub_self (a := a) (x := x) (q := y) hβ0
        nlinarith) (G_continuous ha1).continuousOn hp'path hnn' hgt).2
    obtain ⟨s, hs⟩ := (hu.eventually_gt_atTop B).exists
    exact absurd (hB (t + s)) (not_le.mpr hs)

/-! ### The printed error: "`a < 1`" must be `0 < a < 1` -/

/-- Nosal and Rocheteau (2011), p. 113 (printed error): for `a ≤ 0` the left side of (5.26) is
convex, so `N` is convex. -/
theorem net_convexOn_of_nonpos (ha : a ≤ 0) : ConvexOn ℝ (Set.Ici 0) (net a r) := by
  have h1 := convexOn_rpow (p := 1 - a) (by linarith)
  refine ⟨h1.1, fun x hx y hy s t hs ht hst => ?_⟩
  have := h1.2 hx hy hs ht hst
  simp only [net, smul_eq_mul] at this ⊢
  have hlin : (1 + r) * (s * x + t * y) = s * ((1 + r) * x) + t * ((1 + r) * y) := by ring
  nlinarith [hlin]

/-- Nosal and Rocheteau (2011), p. 113 (printed error, correction row): for `a ≤ 0` and any
`κ M > 0`, (5.26) never has two positive roots, so "if `κ` is below a threshold, then there are
two solutions" fails for the printed range `a < 1`. -/
theorem printed_at_most_one_root (ha : a ≤ 0) {x q₁ q₂ : ℝ} (hx : 0 < x) (h1 : 0 < q₁)
    (h12 : q₁ < q₂) (e1 : q₁ ^ (1 - a) = (1 + r) * q₁ + x)
    (e2 : q₂ ^ (1 - a) = (1 + r) * q₂ + x) : False := by
  rw [eq_526_iff] at e1 e2
  have := le_chord (net_convexOn_of_nonpos (r := r) ha) le_rfl h1 h12
  have h0 : net a r 0 = 0 := by
    simp [net, Real.zero_rpow (by linarith : (1 - a) ≠ 0)]
  rw [h0, e1, e2, mul_zero, zero_add] at this
  have hw1 : (q₁ - 0) / (q₂ - 0) < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith

/-- Nosal and Rocheteau (2011), p. 113 (printed error): for `a = 0`, (5.26) reads
`q = (1 + r) q + κ M` and has no positive root when `κ M > 0`. -/
theorem printed_a_zero_no_root {x q : ℝ} (hr : 0 < r) (hx : 0 < x) (hq : 0 < q) :
    q ^ (1 - 0 : ℝ) ≠ (1 + r) * q + x := by
  rw [sub_zero, Real.rpow_one]
  intro h
  nlinarith

/-- Nosal and Rocheteau (2011), p. 113 (printed error): for `a = 0`, `u(q) = q` is not strictly
concave. -/
theorem printed_a_zero_not_strictConcave :
    ¬ StrictConcaveOn ℝ (Set.Ici 0) (fun q : ℝ => q ^ (1 - 0 : ℝ)) := by
  intro h
  have := h.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_two) two_ne_zero.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  norm_num at this

/-- Nosal and Rocheteau (2011), p. 113 (printed error): for `a = −1`, the left side of (5.26),
`q^(1−a) = q²`, is not concave ("the left side is a strictly concave function" fails). -/
theorem printed_a_neg_one_not_concave :
    ¬ ConcaveOn ℝ (Set.Ici 0) (fun q : ℝ => q ^ (1 - (-1) : ℝ)) := by
  intro h
  have := h.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_two)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show (1 : ℝ) - (-1) = 2 by norm_num, Real.rpow_two] at this
  norm_num at this

end NosalRocheteau.PropertiesOfMoney.PortabilityExample

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Recognizability of money: counterfeiting

Nosal and Rocheteau (2011), Chapter 5, Section 5.3, pp. 115–119, eqs. (5.28)–(5.38) (T5.14).

Buyers can counterfeit at a fixed cost `k`; there are no search frictions (`σ = 1`) and buyers
make take-it-or-leave-it offers `(q, d)`; write `y = φ d` for the real transfer and
`r = β⁻¹ − 1`.

* (5.28)–(5.30): accumulating genuine money is (weakly) better than counterfeiting iff
  `φ d ≤ k` (`counterfeit_le_genuine_iff`).
* (5.31)–(5.33): the offer maximises `−(1 − β) φ d + β [u(q) − φ d]` (`offerObj`) subject to the
  seller's participation `c(q) ≤ φ d` and the no-counterfeiting constraint `φ d ≤ k`
  (`CFeas`). The maximiser exists and is unique for every `k ≥ 0` (`cOffer_isMaxOn`,
  `isMaxOn_iff`): with `q_{r}` the solution of (5.34), `u'(q_{r})/c'(q_{r}) = 1 + r`
  (`ratio_qr`), and the threshold `k̄ = c(q_{r})` (`kbar`), it is `(q_{r}, c(q_{r}))`
  ((5.34)–(5.35)) if `k ≥ k̄` and `(c⁻¹(k), k)` ((5.36)–(5.37)) if `k < k̄`.
* (5.38): `k̄` is the unique `k > 0` with `u'(c⁻¹(k))/c'(c⁻¹(k)) = 1 + r` (`eq_538_iff`); at `k̄`
  the two regimes agree (`cinv_kbar`).
* Equilibrium (`d = M`): `q = min(q_{r}, c⁻¹(k))` (`cq_eq_min`), `φ = k/M` below `k̄`
  (`cphi_of_lt`); `q` and `φ` strictly increase in `k` on `[0, k̄]` and are constant above
  (`cq_strictMonoOn`, `cphi_strictMonoOn`, `cq_of_le`, `cphi_of_le`). A monetary equilibrium
  exists for every `k > 0`, with no counterfeiting (`exists_monetary`). For `u = 2√q`, `c = q`:
  `q_{r} = k̄ = (1/(1 + r))²` (`sqrtLinear_kbar`).
-/

namespace NosalRocheteau.PropertiesOfMoney.Counterfeiting

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-- Nosal and Rocheteau (2011), p. 116, eq. (5.28): lifetime utility of a buyer who accumulates
`d` units of genuine money at price `φ` and trades `q` (`Wb0 = W^b(0)`). -/
def genuineValue (β φ d uq Wb0 : ℝ) : ℝ := -φ * d + β * (uq + Wb0)

/-- Nosal and Rocheteau (2011), p. 116, eq. (5.29): lifetime utility of a buyer who instead
counterfeits `d` units at the fixed cost `k`. -/
def counterfeitValue (β k uq Wb0 : ℝ) : ℝ := -k + β * (uq + Wb0)

/-- Nosal and Rocheteau (2011), p. 117, eq. (5.30): genuine money is (weakly) preferred to
counterfeiting iff `φ d ≤ k`. -/
theorem counterfeit_le_genuine_iff {β φ d k uq Wb0 : ℝ} :
    counterfeitValue β k uq Wb0 ≤ genuineValue β φ d uq Wb0 ↔ φ * d ≤ k := by
  unfold counterfeitValue genuineValue
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 117, eq. (5.31): the buyer's objective
`−(1 − β) φ d + β [u(q) − φ d]` in terms of `q` and `y = φ d`. -/
def offerObj (P : DMPrefs) (β q y : ℝ) : ℝ := -(1 - β) * y + β * (P.u q - y)

/-- Nosal and Rocheteau (2011), p. 117, eqs. (5.32)–(5.33): offers `(q, y)`, `y = φ d`, that the
seller accepts, `c(q) ≤ y`, and that do not invite counterfeiting, `y ≤ k`. -/
def CFeas (P : DMPrefs) (k : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ P.c p.1 ≤ p.2 ∧ p.2 ≤ k}

/-- Nosal and Rocheteau (2011), p. 118, eq. (5.34): `q_{r}`, the solution of `u'(q)/c'(q) = 1 + r`
(the Chapter 4 money-demand quantity with `σ = 1`, `i = r`; equal to `SteadyState.qss P 1 r`). -/
noncomputable def qr (P : DMPrefs) (β : ℝ) : ℝ := qD P 1 (Env.rate β)

/-- Nosal and Rocheteau (2011), p. 118, eq. (5.38): the critical counterfeiting cost
`k̄ = c(q_{r})`. -/
noncomputable def kbar (P : DMPrefs) (β : ℝ) : ℝ := P.c (qr P β)

/-- Nosal and Rocheteau (2011), pp. 117–118, eqs. (5.34)–(5.37): the buyer's offer `(q, φ d)`:
`(q_{r}, c(q_{r}))` if `k ≥ k̄`, `(c⁻¹(k), k)` if `k < k̄`. -/
noncomputable def cOffer (P : DMPrefs) (β k : ℝ) : ℝ × ℝ :=
  if kbar P β ≤ k then (qr P β, kbar P β) else (P.cinv k, k)

variable {P : DMPrefs} {β : ℝ}

/-- Nosal and Rocheteau (2011), p. 117: the objective (5.31) is `β u(q) − φ d`. -/
theorem offerObj_eq (q y : ℝ) : offerObj P β q y = β * P.u q - y := by
  unfold offerObj
  ring

/-- Nosal and Rocheteau (2011), p. 117: `1 − β = β r` with `r = β⁻¹ − 1`. -/
theorem one_sub_beta (hβ0 : 0 < β) : 1 - β = β * Env.rate β := by
  rw [Env.rate]
  field_simp

/-- Nosal and Rocheteau (2011), p. 118, eq. (5.34): `0 < q_{r} < q*`. -/
theorem qr_mem (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) : qr P β ∈ Set.Ioo 0 P.qstar :=
  (qD_mem hS one_pos (Env.rate_pos hβ0 hβ1)).1

/-- Nosal and Rocheteau (2011), p. 118, eq. (5.34): `u'(q_{r})/c'(q_{r}) = 1 + r`. -/
theorem ratio_qr (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ratio P (qr P β) = 1 + Env.rate β := by
  rw [qr, ratio_qD hS one_pos (Env.rate_pos hβ0 hβ1), div_one]

/-- Nosal and Rocheteau (2011), p. 118, eq. (5.34): `q_{r}` is the unique positive solution of
`u'(q)/c'(q) = 1 + r`. -/
theorem eq_qr_iff (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {q : ℝ} (hq : 0 < q) :
    ratio P q = 1 + Env.rate β ↔ q = qr P β := by
  rw [qr, ← eq_qD_iff hS one_pos (Env.rate_pos hβ0 hβ1) hq, div_one]

/-- Nosal and Rocheteau (2011), p. 118: `0 < k̄ < c(q*)`. -/
theorem kbar_mem (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < kbar P β ∧ kbar P β < P.c P.qstar := by
  have h := qr_mem (P := P) hS hβ0 hβ1
  exact ⟨P.c_pos h.1, P.c_strictMonoOn (Set.mem_Ici.mpr h.1.le)
    (Set.mem_Ici.mpr P.qstar_pos.le) h.2⟩

/-- Nosal and Rocheteau (2011), p. 118: `c⁻¹(k̄) = q_{r}` (the solutions of (5.34) and (5.36)
coincide at `k̄`). -/
theorem cinv_kbar (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) : P.cinv (kbar P β) = qr P β :=
  P.cinv_c (qr_mem hS hβ0 hβ1).1.le

/-- Nosal and Rocheteau (2011), p. 118, eq. (5.38): `k̄` is the unique `k > 0` with
`u'(c⁻¹(k))/c'(c⁻¹(k)) = 1 + r`. -/
theorem eq_538_iff (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : 0 < k) :
    ratio P (P.cinv k) = 1 + Env.rate β ↔ k = kbar P β := by
  rw [eq_qr_iff hS hβ0 hβ1 (P.cinv_pos hk)]
  constructor
  · intro h
    rw [kbar, ← h, P.c_cinv hk.le]
  · intro h
    rw [h, cinv_kbar hS hβ0 hβ1]

/-- Nosal and Rocheteau (2011), p. 118: `u ∘ c⁻¹(y) − y` never exceeds the take-it-or-leave-it
surplus `S(y)`. -/
theorem g_le_tS {y : ℝ} (hy : 0 ≤ y) : g P y ≤ tS P y := by
  rcases le_total y (P.c P.qstar) with h | h
  · rw [tS_eq_g hy h]
  · rw [tS_of_le h]
    exact g_le hy

/-- Nosal and Rocheteau (2011), p. 117: every accepted offer gives at most `β` times the
money-demand objective `−r y + S(y)` at `y = φ d`. -/
theorem offerObj_le (hβ0 : 0 < β) {q y : ℝ} (hq : 0 ≤ q) (hcy : P.c q ≤ y) :
    offerObj P β q y ≤ β * P.u (P.cinv y) - y ∧
      β * P.u (P.cinv y) - y ≤ β * demandObj (tS P) 1 (Env.rate β) y := by
  have hy : 0 ≤ y := (P.c_nonneg hq).trans hcy
  have hqc : q ≤ P.cinv y := by
    rw [← P.cinv_c hq]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq)) (Set.mem_Ici.mpr hy)
      hcy
  have hu := P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg y))
    hqc
  have hg := g_le_tS (P := P) hy
  have hb := one_sub_beta hβ0
  refine ⟨?_, ?_⟩
  · rw [offerObj_eq]
    nlinarith
  · unfold demandObj
    unfold g at hg
    nlinarith

/-- Nosal and Rocheteau (2011), p. 118: for `0 ≤ y ≤ c(q*)`, the offer `(c⁻¹(y), y)` attains `β`
times the money-demand objective. -/
theorem offerObj_cinv (hβ0 : 0 < β) {y : ℝ} (hy : 0 ≤ y) (hyq : y ≤ P.c P.qstar) :
    offerObj P β (P.cinv y) y = β * demandObj (tS P) 1 (Env.rate β) y := by
  have hb := one_sub_beta hβ0
  rw [offerObj_eq, demandObj, tS_eq_g hy hyq, g]
  linear_combination (-y) * hb

/-- Nosal and Rocheteau (2011), p. 118: if an accepted offer attains `β` times the money-demand
objective, the seller is held to his participation constraint, `q = c⁻¹(y)`. -/
theorem eq_cinv_of_eq (hβ0 : 0 < β) {q y : ℝ} (hq : 0 ≤ q) (hcy : P.c q ≤ y)
    (h : β * demandObj (tS P) 1 (Env.rate β) y ≤ offerObj P β q y) : q = P.cinv y := by
  obtain ⟨h1, h2⟩ := offerObj_le hβ0 hq hcy
  have hy : 0 ≤ y := (P.c_nonneg hq).trans hcy
  have hqc : q ≤ P.cinv y := by
    rw [← P.cinv_c hq]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq)) (Set.mem_Ici.mpr hy)
      hcy
  rw [offerObj_eq] at h1 h
  have hu : P.u (P.cinv y) ≤ P.u q := by
    have : β * P.u (P.cinv y) ≤ β * P.u q := by linarith
    exact le_of_mul_le_mul_left this hβ0
  by_contra hne
  have := P.u_strictMonoOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg y))
    (lt_of_le_of_ne hqc hne)
  linarith

/-- Nosal and Rocheteau (2011), p. 118: the money-demand objective is maximised on `[0, ∞)` exactly
at `k̄ = c(q_{r})`. -/
theorem demand_isMaxOn_iff (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {y : ℝ} (hy : 0 ≤ y) :
    IsMaxOn (demandObj (tS P) 1 (Env.rate β)) (Set.Ici 0) y ↔ y = kbar P β :=
  tioli_isMaxOn_iff hS one_pos (Env.rate_pos hβ0 hβ1) hy

/-- Nosal and Rocheteau (2011), p. 118, Fig. 5.6: the money-demand objective is strictly increasing
on `[0, k̄]`. -/
theorem demand_strictMonoOn (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (demandObj (tS P) 1 (Env.rate β))
      {x | x ∈ Set.Icc 0 (P.c P.qstar) ∧ x ≤ kbar P β} := by
  have hk := kbar_mem (P := P) hS hβ0 hβ1
  have hmax := (demand_isMaxOn_iff (P := P) hS hβ0 hβ1 hk.1.le).mpr rfl
  exact strictMonoOn_of_isMaxOn_strictConcave
    (demandObj_strictConcaveOn tS_demandShape one_pos)
    (fun z hz => hmax (Set.mem_Ici.mpr hz.1)) ⟨hk.1.le, hk.2.le⟩

/-- Nosal and Rocheteau (2011), pp. 117–118, eqs. (5.31)–(5.37) (T5.14): for `k ≥ 0` the offer
`cOffer` is accepted, does not invite counterfeiting, and maximises (5.31) subject to
(5.32)–(5.33). -/
theorem cOffer_isMaxOn (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : 0 ≤ k) :
    cOffer P β k ∈ CFeas P k ∧
      IsMaxOn (fun p : ℝ × ℝ => offerObj P β p.1 p.2) (CFeas P k) (cOffer P β k) := by
  have hkb := kbar_mem (P := P) hS hβ0 hβ1
  have hq := qr_mem (P := P) hS hβ0 hβ1
  by_cases hle : kbar P β ≤ k
  · simp only [cOffer, hle, ↓reduceIte]
    refine ⟨⟨hq.1.le, le_rfl, hle⟩, fun p hp => ?_⟩
    change offerObj P β p.1 p.2 ≤ offerObj P β (qr P β) (kbar P β)
    obtain ⟨h1, h2⟩ := offerObj_le hβ0 hp.1 hp.2.1
    have hmax := (demand_isMaxOn_iff (P := P) hS hβ0 hβ1 hkb.1.le).mpr rfl
    have h3 := hmax (Set.mem_Ici.mpr ((P.c_nonneg hp.1).trans hp.2.1))
    rw [← cinv_kbar hS hβ0 hβ1, offerObj_cinv hβ0 hkb.1.le hkb.2.le]
    have : β * demandObj (tS P) 1 (Env.rate β) p.2 ≤
        β * demandObj (tS P) 1 (Env.rate β) (kbar P β) := mul_le_mul_of_nonneg_left h3 hβ0.le
    linarith
  · push Not at hle
    simp only [cOffer, not_le.mpr hle, ↓reduceIte]
    refine ⟨⟨P.cinv_nonneg k, (P.c_cinv hk).le, le_rfl⟩, fun p hp => ?_⟩
    change offerObj P β p.1 p.2 ≤ offerObj P β (P.cinv k) k
    obtain ⟨h1, h2⟩ := offerObj_le hβ0 hp.1 hp.2.1
    have hy : 0 ≤ p.2 := (P.c_nonneg hp.1).trans hp.2.1
    have hkq : k ≤ P.c P.qstar := (hle.trans hkb.2).le
    have h3 := (demand_strictMonoOn (P := P) hS hβ0 hβ1).monotoneOn
      ⟨⟨hy, hp.2.2.trans hkq⟩, hp.2.2.trans hle.le⟩ ⟨⟨hk, hkq⟩, hle.le⟩ hp.2.2
    rw [offerObj_cinv hβ0 hk hkq]
    have : β * demandObj (tS P) 1 (Env.rate β) p.2 ≤ β * demandObj (tS P) 1 (Env.rate β) k :=
      mul_le_mul_of_nonneg_left h3 hβ0.le
    linarith

/-- Nosal and Rocheteau (2011), pp. 117–118, eqs. (5.31)–(5.37) (T5.14): the maximiser of (5.31)
subject to (5.32)–(5.33) is unique. -/
theorem cOffer_unique (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : 0 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ CFeas P k)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => offerObj P β p.1 p.2) (CFeas P k) p) :
    p = cOffer P β k := by
  have hkb := kbar_mem (P := P) hS hβ0 hβ1
  obtain ⟨hcf, -⟩ := cOffer_isMaxOn (P := P) hS hβ0 hβ1 hk
  have hge : offerObj P β (cOffer P β k).1 (cOffer P β k).2 ≤ offerObj P β p.1 p.2 := hmax hcf
  obtain ⟨h1, h2⟩ := offerObj_le hβ0 hp.1 hp.2.1
  have hy : 0 ≤ p.2 := (P.c_nonneg hp.1).trans hp.2.1
  by_cases hle : kbar P β ≤ k
  · simp only [cOffer, hle, ↓reduceIte] at hge ⊢
    rw [← cinv_kbar hS hβ0 hβ1, offerObj_cinv hβ0 hkb.1.le hkb.2.le] at hge
    have hmaxD := (demand_isMaxOn_iff (P := P) hS hβ0 hβ1 hkb.1.le).mpr rfl
    have hD : demandObj (tS P) 1 (Env.rate β) (kbar P β) ≤
        demandObj (tS P) 1 (Env.rate β) p.2 := by
      have : β * demandObj (tS P) 1 (Env.rate β) (kbar P β) ≤
          β * demandObj (tS P) 1 (Env.rate β) p.2 := by linarith
      exact le_of_mul_le_mul_left this hβ0
    have hpmax : IsMaxOn (demandObj (tS P) 1 (Env.rate β)) (Set.Ici 0) p.2 :=
      fun z hz => (hmaxD hz).trans hD
    have hp2 := (demand_isMaxOn_iff (P := P) hS hβ0 hβ1 hy).mp hpmax
    have hp1 : p.1 = P.cinv p.2 := by
      refine eq_cinv_of_eq hβ0 hp.1 hp.2.1 ?_
      rw [hp2] at hge ⊢
      exact hge
    exact Prod.ext (by rw [hp1, hp2, cinv_kbar hS hβ0 hβ1]) hp2
  · push Not at hle
    simp only [cOffer, not_le.mpr hle, ↓reduceIte] at hge ⊢
    have hkq : k ≤ P.c P.qstar := (hle.trans hkb.2).le
    rw [offerObj_cinv hβ0 hk hkq] at hge
    have hp2 : p.2 = k := by
      by_contra hne
      have hlt : p.2 < k := lt_of_le_of_ne hp.2.2 hne
      have h3 := (demand_strictMonoOn (P := P) hS hβ0 hβ1)
        ⟨⟨hy, hp.2.2.trans hkq⟩, hp.2.2.trans hle.le⟩ ⟨⟨hk, hkq⟩, hle.le⟩ hlt
      have : β * demandObj (tS P) 1 (Env.rate β) p.2 < β * demandObj (tS P) 1 (Env.rate β) k :=
        mul_lt_mul_of_pos_left h3 hβ0
      linarith
    have hp1 : p.1 = P.cinv p.2 := by
      refine eq_cinv_of_eq hβ0 hp.1 hp.2.1 ?_
      rw [hp2] at hge ⊢
      exact hge
    exact Prod.ext (by rw [hp1, hp2]) hp2

/-- Nosal and Rocheteau (2011), pp. 117–118 (T5.14): an accepted, counterfeiting-proof offer solves
(5.31)–(5.33) iff it is `cOffer`. -/
theorem isMaxOn_iff (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : 0 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ CFeas P k) :
    IsMaxOn (fun p : ℝ × ℝ => offerObj P β p.1 p.2) (CFeas P k) p ↔ p = cOffer P β k :=
  ⟨cOffer_unique hS hβ0 hβ1 hk hp, fun h => h ▸ (cOffer_isMaxOn hS hβ0 hβ1 hk).2⟩

/-- Nosal and Rocheteau (2011), p. 118, eqs. (5.34)–(5.35): if `k ≥ k̄` the constraint (5.33) does
not bind: `q = q_{r}` with `u'(q)/c'(q) = 1 + r`, and `φ d = c(q)`. -/
theorem cOffer_of_le (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : kbar P β ≤ k) :
    ratio P (cOffer P β k).1 = 1 + Env.rate β ∧ (cOffer P β k).2 = P.c (cOffer P β k).1 := by
  simp only [cOffer, hk, ↓reduceIte]
  exact ⟨ratio_qr hS hβ0 hβ1, rfl⟩

/-- Nosal and Rocheteau (2011), p. 118, eqs. (5.36)–(5.37): if `k < k̄` the constraint (5.33)
binds: `q = c⁻¹(k)` and `φ d = k`. -/
theorem cOffer_of_lt {k : ℝ} (hk : k < kbar P β) : cOffer P β k = (P.cinv k, k) := by
  simp only [cOffer, not_le.mpr hk, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 118: the equilibrium DM output `q`. -/
noncomputable def cq (P : DMPrefs) (β k : ℝ) : ℝ := (cOffer P β k).1

/-- Nosal and Rocheteau (2011), p. 118: the equilibrium value of money, from `d = M`:
`φ = (φ d)/M`. -/
noncomputable def cphi (P : DMPrefs) (β k M : ℝ) : ℝ := (cOffer P β k).2 / M

/-- Nosal and Rocheteau (2011), p. 118, Fig. 5.6 (T5.14): `q = min(q_{r}, c⁻¹(k))`. -/
theorem cq_eq_min (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : 0 ≤ k) :
    cq P β k = min (qr P β) (P.cinv k) := by
  have hkb := kbar_mem (P := P) hS hβ0 hβ1
  unfold cq cOffer
  by_cases hle : kbar P β ≤ k
  · simp only [hle, ↓reduceIte]
    refine (min_eq_left ?_).symm
    rw [← cinv_kbar hS hβ0 hβ1]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hkb.1.le) (Set.mem_Ici.mpr hk) hle
  · push Not at hle
    simp only [not_le.mpr hle, ↓reduceIte]
    refine (min_eq_right ?_).symm
    rw [← cinv_kbar hS hβ0 hβ1]
    exact (P.cinv_strictMonoOn (Set.mem_Ici.mpr hk) (Set.mem_Ici.mpr hkb.1.le) hle).le

/-- Nosal and Rocheteau (2011), p. 119 (T5.14): for `k < k̄`, `φ = k/M`. -/
theorem cphi_of_lt {k M : ℝ} (hk : k < kbar P β) : cphi P β k M = k / M := by
  rw [cphi, cOffer_of_lt hk]

/-- Nosal and Rocheteau (2011), p. 118 (T5.14): for `k ≥ k̄`, `q = q_{r}` does not depend on `k`. -/
theorem cq_of_le {k : ℝ} (hk : kbar P β ≤ k) : cq P β k = qr P β := by
  simp only [cq, cOffer, hk, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 118 (T5.14): for `k ≥ k̄`, `φ = c(q_{r})/M` does not depend
on `k`. -/
theorem cphi_of_le {k M : ℝ} (hk : kbar P β ≤ k) : cphi P β k M = kbar P β / M := by
  simp only [cphi, cOffer, hk, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 119 (T5.14): `∂q/∂k > 0` below the threshold: `q` is strictly
increasing in `k` on `[0, k̄]`. -/
theorem cq_strictMonoOn (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (cq P β) (Set.Icc 0 (kbar P β)) := by
  have hkb := kbar_mem (P := P) hS hβ0 hβ1
  have heq : ∀ k ∈ Set.Icc 0 (kbar P β), cq P β k = P.cinv k := by
    intro k hk
    rcases hk.2.lt_or_eq with hlt | heq
    · simp only [cq, cOffer_of_lt hlt]
    · rw [heq, cq_of_le le_rfl, cinv_kbar hS hβ0 hβ1]
  intro k hk k' hk' hlt
  rw [heq k hk, heq k' hk']
  exact P.cinv_strictMonoOn (Set.mem_Ici.mpr hk.1) (Set.mem_Ici.mpr hk'.1) hlt

/-- Nosal and Rocheteau (2011), p. 119 (T5.14): `∂φ/∂k > 0` below the threshold: `φ` is strictly
increasing in `k` on `[0, k̄]`. -/
theorem cphi_strictMonoOn {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (fun k => cphi P β k M) (Set.Icc 0 (kbar P β)) := by
  have heq : ∀ k ∈ Set.Icc 0 (kbar P β), cphi P β k M = k / M := by
    intro k hk
    rcases hk.2.lt_or_eq with hlt | heq
    · exact cphi_of_lt hlt
    · rw [heq, cphi_of_le le_rfl]
  intro k hk k' hk' hlt
  simp only
  rw [heq k hk, heq k' hk']
  exact div_lt_div_of_pos_right hlt hM

/-- Nosal and Rocheteau (2011), p. 118 (T5.14): for every `k > 0` and `M > 0` there is a monetary
equilibrium, `q > 0` and `φ > 0`, in which the seller accepts and no counterfeiting takes place
(`φ M ≤ k`, so genuine money is weakly preferred, (5.30)); the existence condition does not
depend on `k`. -/
theorem exists_monetary (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k M : ℝ} (hk : 0 < k)
    (hM : 0 < M) :
    0 < cq P β k ∧ 0 < cphi P β k M ∧ P.c (cq P β k) ≤ cphi P β k M * M ∧
      cphi P β k M * M ≤ k := by
  have hkb := kbar_mem (P := P) hS hβ0 hβ1
  obtain ⟨hf, -⟩ := cOffer_isMaxOn (P := P) hS hβ0 hβ1 hk.le
  have hmul : cphi P β k M * M = (cOffer P β k).2 := by
    rw [cphi, div_mul_cancel₀ _ hM.ne']
  have h2pos : 0 < (cOffer P β k).2 := by
    unfold cOffer
    split_ifs
    · exact hkb.1
    · exact hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cq_eq_min hS hβ0 hβ1 hk.le]
    exact lt_min (qr_mem hS hβ0 hβ1).1 (P.cinv_pos hk)
  · exact div_pos h2pos hM
  · rw [hmul]; exact hf.2.1
  · rw [hmul]; exact hf.2.2

/-- Nosal and Rocheteau (2011), p. 117 ("no counterfeiting ever takes place"): at the equilibrium
offer, accumulating genuine money is weakly better than counterfeiting. -/
theorem no_counterfeiting (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : 0 ≤ k)
    (uq Wb0 : ℝ) :
    counterfeitValue β k uq Wb0 ≤ genuineValue β (cOffer P β k).2 1 uq Wb0 := by
  rw [counterfeit_le_genuine_iff, mul_one]
  exact (cOffer_isMaxOn (P := P) hS hβ0 hβ1 hk).1.2.2

/-- Nosal and Rocheteau (2011), p. 118, with `u = 2√q`, `c = q`: `q_{r} = k̄ = (1/(1 + r))²`. -/
theorem sqrtLinear_kbar (hβ0 : 0 < β) (hβ1 : β < 1) :
    qr Examples.sqrtLinear β = (1 / (1 + Env.rate β)) ^ 2 ∧
      kbar Examples.sqrtLinear β = (1 / (1 + Env.rate β)) ^ 2 := by
  have h := sqrtLinear_qD one_pos (Env.rate_pos hβ0 hβ1)
  exact ⟨h, h⟩

end NosalRocheteau.PropertiesOfMoney.Counterfeiting

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Shi–Trejos–Wright model of indivisible money

Nosal and Rocheteau (2011), Chapter 5, Appendix, pp. 122–125, eqs. (5.39)–(5.45) (T5.16, T5.17).

Continuous time, money holdings in `{0, 1}`, single-coincidence meetings at Poisson rate `σ`,
money supply `M ∈ (0, 1)`; a buyer meets a seller at rate `s = σ(1 − M)` (`s_pos`).

* (5.39)–(5.42): with take-it-or-leave-it offers (5.41), the flow Bellman equations hold iff
  `V₀ = 0`, `V₁ = c(q)` and `c(q) = s u(q)/(r + s)` (`bellman_iff`). For `r > 0` there is a unique
  `q > 0` solving (5.42) (`existsUnique_542`, `qSTW`), and the solutions `q ≥ 0` are exactly `0`
  (the nonmonetary equilibrium) and `qSTW` (`eq_542_iff`). Comparative statics: `∂q/∂σ > 0`,
  `∂q/∂M < 0`, `∂q/∂r < 0` (`qSTW_strictMonoOn_sigma`, `qSTW_strictAntiOn_M`,
  `qSTW_strictAntiOn_r`); (5.42) is the condition (5.7) of Section 5.1.1 with `s` for `σ`
  (`eq_542_iff_57`).
* (5.43)–(5.45): with `c(q) = q`, `V₀ = 0`, `V₁ = q`, (5.43) is the ODE
  `q̇ = f(q) = (r + s) q − s u(q)` (`eq_545_iff`, and (5.44) holds trivially, `eq_544`). The phase
  line `f` passes through the origin and is strictly convex (`f_zero`, `f_strictConvexOn`), is
  negative on `(0, q^ss)` and positive beyond (`f_neg_iff`, `f_pos_iff`), so `q^ss` is its unique
  positive zero (`f_eq_zero_iff`).
* Dynamics (any solution with `HasDerivAt` on `[0, ∞)`, no existence theorem needed): from
  `q(0) ∈ (0, q^ss)` with `q ≥ 0`, the value of money never rises above `q(0)` (`le_init`), is
  nonincreasing (`antitoneOn`), strictly decreasing as long as it is positive
  (`strictly_decreasing_while_pos`, `strictAntiOn_of_pos`), and tends to `0` (`tendsto_zero`).
  From `q(0) > q^ss` it grows at least linearly, is unbounded and the match surplus turns
  negative (`linear_lower_bound`, `tendsto_atTop`, `eventually_surplus_neg`).
* Instance `u = 2√q`, `c = q`, `r = s = 1` (`q^ss = 1`): for every `q₀ ∈ (0, 1)` the explicit
  solution `q(t) = (max(1 − (1 − √q₀) e^t, 0))²` (`sqrtPath`) solves (5.45) for all `t`
  (`sqrtPath_hasDerivAt`), a continuum of nonstationary equilibria; it reaches `0` in finite
  time and stays there (`sqrtPath_eq_zero`), so the decline is not strict for all `t`
  (`sqrtPath_not_strictAntiOn`).
-/

namespace NosalRocheteau.PropertiesOfMoney.ShiTrejosWright

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs

variable {P : DMPrefs}

/-! ### Steady states (5.39)–(5.42) -/

/-- Nosal and Rocheteau (2011), p. 123: the buyer's meeting rate `s = σ(1 − M)` is positive for
`σ > 0` and `M < 1`. -/
theorem s_pos {σ M : ℝ} (hσ : 0 < σ) (hM1 : M < 1) : 0 < σ * (1 - M) :=
  mul_pos hσ (by linarith)

/-- Nosal and Rocheteau (2011), pp. 123–124, eqs. (5.39)–(5.42): for `r > 0` and `s, σM ≥ 0`,
the flow Bellman equations (5.39)–(5.40) with the take-it-or-leave-it offer (5.41) hold iff
`V₀ = 0`, `V₁ = c(q)` and `c(q) = s u(q)/(r + s)` (5.42). -/
theorem bellman_iff {r s σM V₁ V₀ q : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    (r * V₁ = s * (P.u q + V₀ - V₁) ∧ r * V₀ = σM * (-P.c q + V₁ - V₀) ∧ P.c q = V₁ - V₀) ↔
      (V₀ = 0 ∧ V₁ = P.c q ∧ P.c q = s / (r + s) * P.u q) := by
  have hrs : 0 < r + s := by linarith
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hV0 : V₀ = 0 := by
      have : r * V₀ = 0 := by rw [h2, h3]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hr.ne'
      · exact h
    have hV1 : V₁ = P.c q := by rw [h3, hV0, sub_zero]
    refine ⟨hV0, hV1, ?_⟩
    rw [hV0, hV1] at h1
    field_simp
    linarith
  · rintro ⟨h0, h1, h2⟩
    rw [h0, h1]
    refine ⟨?_, by ring, by ring⟩
    rw [h2]
    field_simp
    ring

/-- Nosal and Rocheteau (2011), p. 124: the meeting-rate factor `s/(r + s)` lies in `(0, 1)`. -/
theorem kSTW_mem {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < s / (r + s) ∧ s / (r + s) ≤ 1 :=
  ⟨Env.sigma_div_pos hr.le hs, (Env.sigma_div_lt_one hr hs).le⟩

/-- Nosal and Rocheteau (2011), p. 124: the monetary steady state `q`, the unique positive root
of (5.42) `c(q) = s u(q)/(r + s)`, `s = σ(1 − M)`. -/
noncomputable def qSTW (P : DMPrefs) (r σ M : ℝ) : ℝ := P.qhat (σ * (1 - M) / (r + σ * (1 - M)))

/-- Nosal and Rocheteau (2011), p. 124 (T5.16): `qSTW > 0` solves (5.42). -/
theorem qSTW_spec {r σ M : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hM1 : M < 1) :
    0 < qSTW P r σ M ∧
      P.c (qSTW P r σ M) = σ * (1 - M) / (r + σ * (1 - M)) * P.u (qSTW P r σ M) := by
  have hk := kSTW_mem hr (s_pos hσ hM1)
  exact P.qhat_spec (P.exists_root_of_le_one hk.1 hk.2)

/-- Nosal and Rocheteau (2011), p. 124 (T5.16): (5.42) has a unique solution `q > 0`: a unique
steady-state monetary equilibrium. -/
theorem existsUnique_542 {r σ M : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hM1 : M < 1) :
    ∃! q, 0 < q ∧ P.c q = σ * (1 - M) / (r + σ * (1 - M)) * P.u q :=
  ⟨qSTW P r σ M, qSTW_spec hr hσ hM1, fun _ ⟨hq, e⟩ => P.eq_qhat hq e⟩

/-- Nosal and Rocheteau (2011), p. 124 (T5.16): the solutions `q ≥ 0` of (5.42) are exactly `0`
(there always exists a nonmonetary equilibrium) and the monetary steady state `qSTW`. -/
theorem eq_542_iff {r σ M q : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hM1 : M < 1) (hq : 0 ≤ q) :
    P.c q = σ * (1 - M) / (r + σ * (1 - M)) * P.u q ↔ q = 0 ∨ q = qSTW P r σ M := by
  constructor
  · intro h
    rcases hq.lt_or_eq with hpos | hzero
    · exact Or.inr (P.eq_qhat hpos h)
    · exact Or.inl hzero.symm
  · rintro (h | h)
    · rw [h, P.c_zero, P.u_zero, mul_zero]
    · rw [h]; exact (qSTW_spec hr hσ hM1).2

/-- Nosal and Rocheteau (2011), p. 124 ("the two models have the same equilibrium condition"):
in terms of real balances `φ = c(q)`, (5.42) is (5.7), `φ = s/(r + s) u ∘ c⁻¹(φ)`, with
`s = σ(1 − M)` in place of `σ`. -/
theorem eq_542_iff_57 {k q : ℝ} (hq : 0 ≤ q) :
    P.c q = k * P.u q ↔ P.c q = k * P.u (P.cinv (P.c q)) := by
  rw [P.cinv_c hq]

/-- Nosal and Rocheteau (2011), p. 124 (T5.16): `∂q/∂σ > 0`. -/
theorem qSTW_strictMonoOn_sigma {r M : ℝ} (hr : 0 < r) (hM1 : M < 1) :
    StrictMonoOn (fun σ => qSTW P r σ M) (Set.Ioi 0) := by
  intro σ₁ (h1 : 0 < σ₁) σ₂ (h2 : 0 < σ₂) h12
  have hs1 := s_pos h1 hM1
  have hs2 := s_pos h2 hM1
  have hss : σ₁ * (1 - M) < σ₂ * (1 - M) := mul_lt_mul_of_pos_right h12 (by linarith)
  have hk := Env.sigma_div_strictMonoOn hr (Set.mem_Ioi.mpr hs1) (Set.mem_Ioi.mpr hs2) hss
  have hk2 := kSTW_mem hr hs2
  exact (P.qhat_strictMono (kSTW_mem hr hs1).1 hk (P.exists_root_of_le_one hk2.1 hk2.2)).2

/-- Nosal and Rocheteau (2011), p. 124 (T5.16): `∂q/∂M < 0` on `M ∈ (0, 1)`: unlike in
Section 5.1.1, the quantity traded depends on the money supply. -/
theorem qSTW_strictAntiOn_M {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    StrictAntiOn (fun M => qSTW P r σ M) (Set.Ioo 0 1) := by
  intro M₁ h1 M₂ h2 h12
  have hs1 := s_pos hσ h1.2
  have hs2 := s_pos hσ h2.2
  have hss : σ * (1 - M₂) < σ * (1 - M₁) := mul_lt_mul_of_pos_left (by linarith) hσ
  have hk := Env.sigma_div_strictMonoOn hr (Set.mem_Ioi.mpr hs2) (Set.mem_Ioi.mpr hs1) hss
  have hk1 := kSTW_mem hr hs1
  exact (P.qhat_strictMono (kSTW_mem hr hs2).1 hk (P.exists_root_of_le_one hk1.1 hk1.2)).2

/-- Nosal and Rocheteau (2011), p. 124 (T5.16): `∂q/∂r < 0`. -/
theorem qSTW_strictAntiOn_r {σ M : ℝ} (hσ : 0 < σ) (hM1 : M < 1) :
    StrictAntiOn (fun r => qSTW P r σ M) (Set.Ioi 0) := by
  intro r₁ (h1 : 0 < r₁) r₂ (h2 : 0 < r₂) h12
  have hs := s_pos hσ hM1
  have hk := Env.sigma_div_strictAntiOn hs (Set.mem_Ici.mpr h1.le) (Set.mem_Ici.mpr h2.le) h12
  have hk1 := kSTW_mem h1 hs
  exact (P.qhat_strictMono (kSTW_mem h2 hs).1 hk (P.exists_root_of_le_one hk1.1 hk1.2)).2

/-! ### Dynamics (5.43)–(5.45) -/

/-- Nosal and Rocheteau (2011), p. 124, eq. (5.45): the right side of the ODE,
`f(q) = (r + s) q − s u(q)`, with `s = σ(1 − M)`. -/
noncomputable def f (P : DMPrefs) (r s q : ℝ) : ℝ := (r + s) * q - s * P.u q

/-- Nosal and Rocheteau (2011), p. 124, eqs. (5.43) and (5.45): with `V₀ = 0` and `V₁ = q`, the
buyer's flow Bellman equation `r V₁ = s(u(q) + V₀ − V₁) + V̇₁` holds iff `V̇₁ = f(q)`. -/
theorem eq_545_iff {r s q v : ℝ} : r * q = s * (P.u q + 0 - q) + v ↔ v = f P r s q := by
  unfold f
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 124, eq. (5.44): with `V₀ = 0` (so `V̇₀ = 0`), `V₁ = q` and
`c(q) = q`, the seller's flow Bellman equation holds identically. -/
theorem eq_544 (r σM q : ℝ) : r * (0 : ℝ) = σM * (-q + q - 0) + 0 := by ring

/-- Nosal and Rocheteau (2011), p. 124: the phase line goes through the origin, `f(0) = 0`. -/
theorem f_zero {r s : ℝ} : f P r s 0 = 0 := by simp [f, P.u_zero]

/-- Nosal and Rocheteau (2011), p. 124 (T5.17): the phase line `f` is strictly convex on
`[0, ∞)` for `s > 0`. -/
theorem f_strictConvexOn {r s : ℝ} (hs : 0 < s) : StrictConvexOn ℝ (Set.Ici 0) (f P r s) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h := P.u_strictConcaveOn.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have h' := mul_lt_mul_of_pos_left h hs
  unfold f
  nlinarith [h']

/-- Nosal and Rocheteau (2011), p. 124: with `c(q) = q`, `f(q) = (r + s)(c(q) − s u(q)/(r + s))`
for `q ≥ 0`. -/
theorem f_eq (hc : ∀ q, 0 ≤ q → P.c q = q) {r s q : ℝ} (hr : 0 < r) (hs : 0 < s) (hq : 0 ≤ q) :
    f P r s q = (r + s) * (P.c q - s / (r + s) * P.u q) := by
  rw [hc q hq, f]
  have : r + s ≠ 0 := by linarith
  field_simp

/-- Nosal and Rocheteau (2011), p. 125, Fig. 5.7: with `c(q) = q`, for `q > 0`, `f(q) < 0` iff
`q < q^ss`. -/
theorem f_neg_iff (hc : ∀ q, 0 ≤ q → P.c q = q) {r s q : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : 0 < q) : f P r s q < 0 ↔ q < P.qhat (s / (r + s)) := by
  have hk := kSTW_mem hr hs
  rw [← P.c_lt_mul_u_iff_lt_qhat hq (P.exists_root_of_le_one hk.1 hk.2), f_eq hc hr hs hq.le]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have : 0 ≤ (r + s) * (P.c q - s / (r + s) * P.u q) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- Nosal and Rocheteau (2011), p. 125, Fig. 5.7: with `c(q) = q`, for `q > 0`, `f(q) > 0` iff
`q > q^ss`. -/
theorem f_pos_iff (hc : ∀ q, 0 ≤ q → P.c q = q) {r s q : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : 0 < q) : 0 < f P r s q ↔ P.qhat (s / (r + s)) < q := by
  have hk := kSTW_mem hr hs
  have hiff := P.c_le_mul_u_iff_le_qhat hq (P.exists_root_of_le_one hk.1 hk.2)
  rw [f_eq hc hr hs hq.le]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := hiff.mpr hle
    have : (r + s) * (P.c q - s / (r + s) * P.u q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  · intro h
    have : ¬ P.c q ≤ s / (r + s) * P.u q := fun h' => absurd (hiff.mp h') (not_le.mpr h)
    push Not at this
    exact mul_pos (by linarith) (by linarith)

/-- Nosal and Rocheteau (2011), p. 125, Fig. 5.7 (T5.17): with `c(q) = q`, the zeros `q ≥ 0` of
the phase line are `0` and the unique positive zero `q^ss = q̂(s/(r + s))`, the steady state. -/
theorem f_eq_zero_iff (hc : ∀ q, 0 ≤ q → P.c q = q) {r s q : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : 0 ≤ q) : f P r s q = 0 ↔ q = 0 ∨ q = P.qhat (s / (r + s)) := by
  constructor
  · intro h
    rcases hq.lt_or_eq with hpos | hzero
    · right
      rcases lt_trichotomy q (P.qhat (s / (r + s))) with hlt | heq | hgt
      · exact absurd h ((f_neg_iff hc hr hs hpos).mpr hlt).ne
      · exact heq
      · exact absurd h ((f_pos_iff hc hr hs hpos).mpr hgt).ne'
    · exact Or.inl hzero.symm
  · rintro (h | h)
    · rw [h, f_zero]
    · have hk := kSTW_mem hr hs
      have hsp := P.qhat_spec (P.exists_root_of_le_one hk.1 hk.2)
      rw [h, f_eq hc hr hs hsp.1.le, hsp.2, sub_self, mul_zero]

/-- Nosal and Rocheteau (2011), p. 125: `f(q) ≤ 0` on `[0, q^ss]`. -/
theorem f_nonpos (hc : ∀ q, 0 ≤ q → P.c q = q) {r s q : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : 0 ≤ q) (hqs : q ≤ P.qhat (s / (r + s))) : f P r s q ≤ 0 := by
  rcases hq.lt_or_eq with hpos | hzero
  · rcases hqs.lt_or_eq with hlt | heq
    · exact ((f_neg_iff hc hr hs hpos).mpr hlt).le
    · exact ((f_eq_zero_iff hc hr hs hq).mpr (Or.inr heq)).le
  · rw [← hzero, f_zero]

variable {r s : ℝ} {q : ℝ → ℝ}

/-- Nosal and Rocheteau (2011), p. 125: a differentiable path is continuous on `[a, b] ⊆ [0, ∞)`. -/
theorem continuousOn_of_deriv (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) {a b : ℝ}
    (ha : 0 ≤ a) : ContinuousOn q (Set.Icc a b) := fun t ht =>
  (hd t (ha.trans ht.1)).continuousAt.continuousWithinAt

/-- Nosal and Rocheteau (2011), p. 125, Fig. 5.7 (T5.17): with `c(q) = q`, a solution of (5.45)
starting in `(0, q^ss)` never rises above its initial value. -/
theorem le_init (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t)
    (h0 : q 0 ∈ Set.Ioo 0 (P.qhat (s / (r + s)))) {t : ℝ} (ht : 0 ≤ t) : q t ≤ q 0 := by
  refine image_le_of_deriv_right_lt_deriv_boundary' (f' := fun x => f P r s (q x))
    (B := fun _ => q 0) (B' := fun _ => 0) (continuousOn_of_deriv hd le_rfl)
    (fun x hx => (hd x hx.1).hasDerivWithinAt) le_rfl continuousOn_const
    (fun x _ => hasDerivWithinAt_const _ _ _) (fun x _ hx => ?_) ⟨ht, le_rfl⟩
  have hx' : q x = q 0 := hx
  change f P r s (q x) < 0
  rw [hx']
  exact (f_neg_iff hc hr hs h0.1).mpr h0.2

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, a nonnegative solution of (5.45)
starting in `(0, q^ss)` is nonincreasing on `[0, ∞)`: the value of money decreases over time. -/
theorem antitoneOn (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ q t)
    (h0 : q 0 ∈ Set.Ioo 0 (P.qhat (s / (r + s)))) : AntitoneOn q (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht
    exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at ht
    have ht' : 0 ≤ t := le_of_lt ht
    rw [(hd t ht').deriv]
    exact f_nonpos hc hr hs (hnn t ht') ((le_init hc hr hs hd h0 ht').trans h0.2.le)

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, a nonnegative solution of (5.45)
starting in `(0, q^ss)` is strictly decreasing as long as it is positive. -/
theorem strictly_decreasing_while_pos (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ q t)
    (h0 : q 0 ∈ Set.Ioo 0 (P.qhat (s / (r + s)))) {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ < t₂)
    (hpos : 0 < q t₂) : q t₂ < q t₁ := by
  have hanti := antitoneOn hc hr hs hd hnn h0
  refine strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂) (continuousOn_of_deriv hd h1)
    (fun x hx => ?_) ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12
  rw [interior_Icc] at hx
  have hx0 : 0 ≤ x := h1.trans hx.1.le
  rw [(hd x hx0).deriv]
  have hqx : q t₂ ≤ q x :=
    hanti (Set.mem_Ici.mpr hx0) (Set.mem_Ici.mpr (h1.trans h12.le)) hx.2.le
  exact (f_neg_iff hc hr hs (hpos.trans_le hqx)).mpr ((le_init hc hr hs hd h0 hx0).trans_lt h0.2)

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, a solution of (5.45) starting in
`(0, q^ss)` that stays positive is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_of_pos (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (hpos : ∀ t, 0 ≤ t → 0 < q t)
    (h0 : q 0 ∈ Set.Ioo 0 (P.qhat (s / (r + s)))) : StrictAntiOn q (Set.Ici 0) :=
  fun _ h1 t₂ _ h12 => strictly_decreasing_while_pos hc hr hs hd (fun t ht => (hpos t ht).le) h0
    h1 h12 (hpos t₂ (h1.trans h12.le))

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, a solution of (5.45) starting in
`(0, q^ss)` comes arbitrarily close to `0`. -/
theorem exists_lt (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t)
    (h0 : q 0 ∈ Set.Ioo 0 (P.qhat (s / (r + s)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 ≤ t ∧ q t < ε := by
  by_contra hcon
  push Not at hcon
  -- `q` stays in `[ε, q 0]`, where `f ≤ -δ < 0`
  have hε0 : ε ≤ q 0 := hcon 0 le_rfl
  set δ := -max (f P r s ε) (f P r s (q 0)) with hδ
  have hfε : f P r s ε < 0 := (f_neg_iff hc hr hs hε).mpr (hε0.trans_lt h0.2)
  have hf0 : f P r s (q 0) < 0 := (f_neg_iff hc hr hs h0.1).mpr h0.2
  have hδpos : 0 < δ := by rw [hδ, neg_pos]; exact max_lt hfε hf0
  have hbound : ∀ x, 0 ≤ x → f P r s (q x) ≤ -δ := by
    intro x hx
    rw [hδ, neg_neg]
    exact (f_strictConvexOn hs).convexOn.le_max_of_mem_Icc (Set.mem_Ici.mpr hε.le)
      (Set.mem_Ici.mpr h0.1.le) ⟨hcon x hx, le_init hc hr hs hd h0 hx⟩
  set T := q 0 / δ + 1
  have hT : 0 ≤ T := by
    have := div_nonneg h0.1.le hδpos.le
    simp only [T]
    linarith
  have hlin : q T ≤ q 0 - δ * T :=
    image_le_of_deriv_right_le_deriv_boundary (f' := fun x => f P r s (q x))
      (B := fun x => q 0 - δ * x) (B' := fun _ => -δ) (continuousOn_of_deriv hd le_rfl)
      (fun x hx => (hd x hx.1).hasDerivWithinAt) (by simp)
      ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn)
      (fun x _ => by
        have := ((hasDerivAt_id x).const_mul δ).const_sub (q 0)
        simp only [mul_one] at this
        exact this.hasDerivWithinAt)
      (fun x hx => hbound x hx.1) ⟨hT, le_rfl⟩
  have : δ * T = q 0 + δ := by
    simp only [T]
    field_simp
  have := hcon T hT
  linarith

/-- Nosal and Rocheteau (2011), p. 125, Fig. 5.7 (T5.17): with `c(q) = q`, a nonnegative solution
of (5.45) starting in `(0, q^ss)` tends to `0`: it converges to the nonmonetary equilibrium. -/
theorem tendsto_zero (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ q t)
    (h0 : q 0 ∈ Set.Ioo 0 (P.qhat (s / (r + s)))) : Tendsto q atTop (𝓝 0) := by
  have hanti := antitoneOn hc hr hs hd hnn h0
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact ha.trans_le (hnn t ht)
  · obtain ⟨t₀, ht₀, hlt⟩ := exists_lt hc hr hs hd h0 ha
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (hanti (Set.mem_Ici.mpr ht₀) (Set.mem_Ici.mpr (ht₀.trans ht)) ht).trans_lt hlt

/-- Nosal and Rocheteau (2011), p. 125: with `c(q) = q`, above the steady state the phase line is
at least its value at any larger starting point: `f(y) ≥ f(q₀)` for `y ≥ q₀ > q^ss`. -/
theorem f_le_of_ge (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s) {q₀ y : ℝ}
    (h0 : P.qhat (s / (r + s)) < q₀) (hy : q₀ ≤ y) : f P r s q₀ ≤ f P r s y := by
  have hk := kSTW_mem hr hs
  have hsp := P.qhat_spec (P.exists_root_of_le_one hk.1 hk.2)
  set qs := P.qhat (s / (r + s))
  have hfs : f P r s qs = 0 := (f_eq_zero_iff hc hr hs hsp.1.le).mpr (Or.inr rfl)
  have hf0 : 0 < f P r s q₀ := (f_pos_iff hc hr hs (hsp.1.trans h0)).mpr h0
  rcases hy.lt_or_eq with hlt | heq
  · have hd : 0 < y - qs := by linarith
    have ha : 0 ≤ (y - q₀) / (y - qs) := div_nonneg (by linarith) hd.le
    have hb : 0 ≤ (q₀ - qs) / (y - qs) := div_nonneg (by linarith) hd.le
    have hab : (y - q₀) / (y - qs) + (q₀ - qs) / (y - qs) = 1 := by field_simp; ring
    have key := (f_strictConvexOn (P := P) (r := r) hs).convexOn.2 (Set.mem_Ici.mpr hsp.1.le)
      (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ y)) ha hb hab
    have hpt : ((y - q₀) / (y - qs)) • qs + ((q₀ - qs) / (y - qs)) • y = q₀ := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [hpt] at key
    simp only [smul_eq_mul, hfs, mul_zero, zero_add] at key
    have hb1 : (q₀ - qs) / (y - qs) ≤ 1 := by rw [div_le_one hd]; linarith
    have hfy : 0 < f P r s y := by
      by_contra hneg
      push Not at hneg
      nlinarith
    nlinarith
  · rw [heq]

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, a solution of (5.45) starting at
`q₀ > q^ss` grows at least linearly: `q(t) ≥ q₀ + f(q₀) t/2`. -/
theorem linear_lower_bound (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (h0 : P.qhat (s / (r + s)) < q 0)
    {t : ℝ} (ht : 0 ≤ t) : q 0 + f P r s (q 0) / 2 * t ≤ q t := by
  have hk := kSTW_mem hr hs
  have hsp := P.qhat_spec (P.exists_root_of_le_one hk.1 hk.2)
  have hf0 : 0 < f P r s (q 0) := (f_pos_iff hc hr hs (hsp.1.trans h0)).mpr h0
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun x => q 0 + f P r s (q 0) / 2 * x)
    (f' := fun _ => f P r s (q 0) / 2) (B := q) (B' := fun x => f P r s (q x))
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
    (fun x _ => by
      have := ((hasDerivAt_id x).const_mul (f P r s (q 0) / 2)).const_add (q 0)
      simp only [mul_one] at this
      exact this.hasDerivWithinAt) (by simp) (continuousOn_of_deriv hd le_rfl)
    (fun x hx => (hd x hx.1).hasDerivWithinAt) (fun x hx he => ?_) ⟨ht, le_rfl⟩
  have he' : q 0 + f P r s (q 0) / 2 * x = q x := he
  change f P r s (q 0) / 2 < f P r s (q x)
  have hge : q 0 ≤ q x := by rw [← he']; nlinarith [hx.1]
  have := f_le_of_ge hc hr hs h0 hge
  linarith

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, a solution of (5.45) starting
above `q^ss` is unbounded: the value of money would become unbounded. -/
theorem tendsto_atTop (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (h0 : P.qhat (s / (r + s)) < q 0) :
    Tendsto q atTop atTop := by
  have hk := kSTW_mem hr hs
  have hsp := P.qhat_spec (P.exists_root_of_le_one hk.1 hk.2)
  have hf0 : 0 < f P r s (q 0) := (f_pos_iff hc hr hs (hsp.1.trans h0)).mpr h0
  have hlin : Tendsto (fun t => q 0 + f P r s (q 0) / 2 * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by positivity))
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact linear_lower_bound hc hr hs hd h0 ht

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, along a solution of (5.45)
starting above `q^ss` the match surplus `u(q) − c(q)` eventually becomes negative. -/
theorem eventually_surplus_neg (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (h0 : P.qhat (s / (r + s)) < q 0) :
    ∀ᶠ t in atTop, P.surplus (q t) < 0 := by
  filter_upwards [(tendsto_atTop hc hr hs hd h0).eventually_gt_atTop P.qbar] with t ht
  exact P.surplus_neg ht

/-! ### The instance `u = 2√q`, `c = q`, `r = s = 1` -/

/-- Nosal and Rocheteau (2011), p. 125 (instance): `(max(x, 0))²` has derivative `2 max(x, 0)`
everywhere. -/
theorem hasDerivAt_sq_max (x : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h : (fun y : ℝ => max y 0 ^ 2) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
      simp [max_eq_right hy.le]
    rw [max_eq_right hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h
  · subst hx
    have h1 : HasDerivWithinAt (fun y : ℝ => max y 0 ^ 2) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
        (fun y (hy : y ≤ 0) => by simp [max_eq_right hy]) (by simp)
    have h2 : HasDerivWithinAt (fun y : ℝ => max y 0 ^ 2) 0 (Set.Ici 0) 0 := by
      have h : HasDerivWithinAt (fun y : ℝ => y ^ 2) 0 (Set.Ici 0) 0 := by
        convert (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt using 1
        norm_num
      exact h.congr (fun y (hy : 0 ≤ y) => by simp [max_eq_left hy]) (by simp)
    have := h1.union h2
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    rw [max_self, mul_zero]
    exact this
  · have h : (fun y : ℝ => max y 0 ^ 2) =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      simp [max_eq_left hy.le]
    rw [max_eq_left hx.le]
    have : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      convert hasDerivAt_pow 2 x using 1
      norm_num
    exact this.congr_of_eventuallyEq h

/-- Nosal and Rocheteau (2011), p. 125 (instance): the explicit path
`q(t) = (max(1 − (1 − p₀) e^t, 0))²`, `p₀ = √q(0)`. -/
noncomputable def sqrtPath (p₀ t : ℝ) : ℝ := max (1 - (1 - p₀) * Real.exp t) 0 ^ 2

/-- Nosal and Rocheteau (2011), p. 125 (instance): with `u = 2√q`, `c = q`, `r = s = 1` the steady
state is `q^ss = q̂(1/2) = 1`. -/
theorem sqrtLinear_qss : Examples.sqrtLinear.qhat (1 / (1 + 1)) = 1 := by
  refine (Examples.sqrtLinear.eq_qhat one_pos ?_).symm
  change (1 : ℝ) = 1 / (1 + 1) * (2 * Real.sqrt 1)
  rw [Real.sqrt_one]
  norm_num

/-- Nosal and Rocheteau (2011), p. 125, eq. (5.45) (instance): for every `p₀`, `sqrtPath p₀`
solves `q̇ = 2q − 2√q`, i.e. (5.45) with `u = 2√q`, `r = s = 1`, at every `t`. -/
theorem sqrtPath_hasDerivAt (p₀ t : ℝ) :
    HasDerivAt (sqrtPath p₀) (f Examples.sqrtLinear 1 1 (sqrtPath p₀ t)) t := by
  set g : ℝ → ℝ := fun t => 1 - (1 - p₀) * Real.exp t with hg
  have hgd : HasDerivAt g (-((1 - p₀) * Real.exp t)) t := by
    have := ((Real.hasDerivAt_exp t).const_mul (1 - p₀)).const_sub 1
    simpa using this
  have hcomp := (hasDerivAt_sq_max (g t)).comp t hgd
  have hval : f Examples.sqrtLinear 1 1 (sqrtPath p₀ t) =
      2 * max (g t) 0 * -((1 - p₀) * Real.exp t) := by
    have hm : 0 ≤ max (g t) 0 := le_max_right _ _
    change (1 + 1) * max (g t) 0 ^ 2 - 1 * (2 * Real.sqrt (max (g t) 0 ^ 2)) = _
    rw [Real.sqrt_sq hm]
    have he : -((1 - p₀) * Real.exp t) = g t - 1 := by simp only [hg]; ring
    rw [he]
    rcases le_total (g t) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  rw [hval]
  exact hcomp

/-- Nosal and Rocheteau (2011), p. 125 (instance, a continuum of nonstationary equilibria): for
every `q₀ ∈ (0, q^ss) = (0, 1)` there is a nonnegative solution of (5.45) with `q(0) = q₀`. -/
theorem sqrt_continuum {q₀ : ℝ} (hq : q₀ ∈ Set.Ioo 0 1) :
    ∃ q : ℝ → ℝ, q 0 = q₀ ∧ (∀ t, HasDerivAt q (f Examples.sqrtLinear 1 1 (q t)) t) ∧
      ∀ t, 0 ≤ q t := by
  refine ⟨sqrtPath (Real.sqrt q₀), ?_, sqrtPath_hasDerivAt _, fun t => sq_nonneg _⟩
  have hs := Real.sqrt_nonneg q₀
  simp only [sqrtPath, Real.exp_zero, mul_one, sub_sub_cancel, max_eq_left hs,
    Real.sq_sqrt hq.1.le]

/-- Nosal and Rocheteau (2011), p. 125 (instance): for `p₀ ∈ (0, 1)`, `sqrtPath p₀` reaches `0` at
`T = log(1/(1 − p₀)) > 0` and stays there. -/
theorem sqrtPath_eq_zero {p₀ : ℝ} (hp : p₀ ∈ Set.Ioo 0 1) {t : ℝ}
    (ht : Real.log (1 / (1 - p₀)) ≤ t) : sqrtPath p₀ t = 0 := by
  have h1 : 0 < 1 - p₀ := by linarith [hp.2]
  have hexp : 1 / (1 - p₀) ≤ Real.exp t := by
    rw [← Real.exp_log (by positivity : 0 < 1 / (1 - p₀))]
    exact Real.exp_le_exp.mpr ht
  have : 1 ≤ (1 - p₀) * Real.exp t := by
    rw [div_le_iff₀ h1] at hexp
    linarith
  simp only [sqrtPath, max_eq_right (by linarith : 1 - (1 - p₀) * Real.exp t ≤ 0)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 125 (instance): for `p₀ ∈ (0, 1)` the absorption time
`log(1/(1 − p₀))` is positive. -/
theorem log_pos_absorb {p₀ : ℝ} (hp : p₀ ∈ Set.Ioo 0 1) : 0 < Real.log (1 / (1 - p₀)) := by
  have h1 : 0 < 1 - p₀ := by linarith [hp.2]
  exact Real.log_pos (by rw [lt_div_iff₀ h1]; linarith [hp.1])

/-- Nosal and Rocheteau (2011), p. 125 (instance): the solution `sqrtPath (1/2)` starts at
`q(0) = 1/4 ∈ (0, q^ss)`, solves (5.45) everywhere and is nonnegative, but is not strictly
decreasing on `[0, ∞)`: the value of money decreases (weakly) and is absorbed at `0` in finite
time. -/
theorem sqrtPath_not_strictAntiOn :
    sqrtPath (1 / 2) 0 = 1 / 4 ∧
      sqrtPath (1 / 2) 0 ∈ Set.Ioo 0 (Examples.sqrtLinear.qhat (1 / (1 + 1))) ∧
      (∀ t, HasDerivAt (sqrtPath (1 / 2)) (f Examples.sqrtLinear 1 1 (sqrtPath (1 / 2) t)) t) ∧
      ¬ StrictAntiOn (sqrtPath (1 / 2)) (Set.Ici 0) := by
  have h0 : sqrtPath (1 / 2) 0 = 1 / 4 := by
    simp only [sqrtPath, Real.exp_zero]
    norm_num
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hT := log_pos_absorb hp
  refine ⟨h0, ?_, sqrtPath_hasDerivAt _, fun hanti => ?_⟩
  · rw [h0, sqrtLinear_qss]; norm_num
  · have := hanti (Set.mem_Ici.mpr hT.le) (Set.mem_Ici.mpr (by linarith))
      (lt_add_one (Real.log (1 / (1 - 1 / 2))))
    rw [sqrtPath_eq_zero hp le_rfl, sqrtPath_eq_zero hp (by linarith)] at this
    exact lt_irrefl _ this

end NosalRocheteau.PropertiesOfMoney.ShiTrejosWright

set_option linter.style.longLine false
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.ucinv
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.epsR
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.ucinv_pos
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.ucinv_zero
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.epsR_pos
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.epsR_eq_c_div_u
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.epsR_mul_ucinv
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.isGreatest_offer
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.epsR_strictMonoOn
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.epsR_continuousOn
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.tendsto_epsR_zero
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.surplus_nonneg_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.epsR_eq_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Rule.epsR_c
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Degenerate.Eq56
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Degenerate.Eq57
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Degenerate.phi57
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Degenerate.eq56_iff_eq57
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Degenerate.eq57_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Degenerate.existsUnique_eq57
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Degenerate.phi57_strictMonoOn_sigma
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Degenerate.phi57_strictAntiOn_r
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.ShockDist
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.ShockDist.mk
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.ShockDist.isProb
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.ShockDist.nonneg
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.ShockDist.integrable
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.ShockDist.mean_pos
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.tailInt
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.integrable_posPart
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.tailInt_eq_setIntegral
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.tailInt_nonneg
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.tailInt_antitone
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.tailInt_zero
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.tailInt_le_mean
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.tailInt_le_add
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.tailInt_continuous
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.tendsto_tailInt_atTop
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.tailInt_eq_layercake
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.diracOne
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Shock.tailInt_dirac
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.Eq55
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.Eq58
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.Eq59
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.resUtil
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.phi55
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.AllRoots
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.IsSS
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.eq58_iff_tailInt
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.eq55_iff_eq58
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.eq58_iff_eq59
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.existsUnique_eq58
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.resUtil_spec
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.eq_resUtil
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.resUtil_strictMonoOn_sigma
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.resUtil_strictAntiOn_r
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.eq55_iff_epsR_eq
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.eq55_unique
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.exists_eq55_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.phi55_spec
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.existsUnique_eq55
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.phi55_strictMonoOn_sigma
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.phi55_strictAntiOn_r
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.resUtil_diracOne
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.phi55_diracOne
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.eq55_diracOne_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Value.isSS_indep_M
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.HasRoot
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.epsPrefs
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.qstarEps
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.epsTilde
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.qstarEps_eq
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.qstarEps_pos
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.qstarEps_isMaxOn
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.eq_qstarEps
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.planner_surplus_pos
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.planner_trades_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.hasRoot_of_allRoots
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.qstarEps_mono
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.epsPrefs_smooth
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.qstarEps_foc
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.qstarEps_strictMonoOn
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.foc_neg_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.foc_pos_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.no_trade_inefficiency
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.too_much_trade_at_epsR
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.qstarEps_lt_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.lt_qstarEps_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Planner.epsR_lt_epsTilde
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Welfare.welfare
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Welfare.welfare_eq
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Welfare.welfare_strictMonoOn
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Instances.sqrtLinear_allRoots
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Instances.sqrtLinear_qstarEps
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Instances.boundedPrefs
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Instances.boundedPrefs_epsR_lt_two
#print axioms NosalRocheteau.PropertiesOfMoney.Reservation.Instances.no_monetary_eq_counterexample
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Offer.lotQ
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Offer.lotProb
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Offer.LotFeasible
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Offer.lotObj
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Offer.epsPrefs_cinv
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Offer.lotQ_eq_tq
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Offer.lottery_isMaxOn
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Offer.lottery_unique
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Offer.lotQ_of_le
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Offer.lotQ_of_lt
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Offer.lotQ_pos
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Offer.lotQ_le_qstarEps
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.L
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.qstarEps_of_not
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.qstarEps_nonneg
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotQ_nonneg
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS_of_nonpos
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS_eq_tS
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS_ge_of_hasRoot
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS_nonneg
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS_le
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS_ge
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS_mono_eps
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS_of_not
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS_zero
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS_monotoneOn
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS_concaveOn
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.lotS_measurable
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.integrable_lotS
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.L_zero
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.L_nonneg
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.L_le
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.L_ge
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.L_monotoneOn
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.L_concaveOn
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.L_continuousOn_Ioi
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.L_continuousOn
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.tendsto_L_div
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus.exists_gt_mul_ucinv
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.Eq511
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.Eq512
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.satSet
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.eq511_iff_eq512
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.lotS_eq_ite
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.qstarEps_monotone
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.c_qstarEps_monotone
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.isLowerSet_satiated
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.measurableSet_satSet
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.L_eq_split
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.existsUnique_eq512
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.L_not_strictMono
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.hasRoot_one
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.qstarEps_one
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.eq514_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Lotteries.Equilibrium.lotQ_eq_qstar_iff
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.DivOffer.DivFeasible
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.DivOffer.divObj
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.DivOffer.divD
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.DivOffer.divOffer_isMaxOn
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.DivOffer.divOffer_unique
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.DivOffer.divOffer_cases
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.DivOffer.divQ_pos_le
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Demand.demandObj
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Demand.eq516_bracket
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Demand.demandObj_concave
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Demand.exists_isMaxOn_demand
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Demand.lotS_of_le_c
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Demand.lotS_mid_gt
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Demand.isMaxOn_demand_unique
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Demand.zstar
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Demand.zstar_spec
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Demand.isMaxOn_m_iff
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Demand.existsUnique_phi
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.gd
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.lotD
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.intD
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.Eq518
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.intD_eq
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.hasDerivAt_lotS
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.gd_pos
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.gd_antitoneOn
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.lotD_nonneg
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.lotD_antitone
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.hasDerivAt_L
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.eq518_of_isMaxOn
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.isMaxOn_of_eq518
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.intD_antitoneOn
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.FOC.too_little_trade
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Limit.lotQ_eq_cinv_min
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Limit.L_gap
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Limit.tendsto_divQ
#print axioms NosalRocheteau.PropertiesOfMoney.DivisibleShocks.Limit.eventually_uniform_divQ
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.gstep
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.epsRd
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.payoff
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.delta
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.best
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.upsilon
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.epsRd_succ
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.epsRd_one
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.gstep_pos
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.gstep_succ_lt
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.gstep_antitone
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.epsRd_lt_succ
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.epsRd_strictMono
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.payoff_succ
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.payoff_zero
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.spend_iff
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.delta_antitone
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.best_succ
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.best_attained
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.payoff_le_best
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.best_isGreatest
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.best_eq_of_mem
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.integrable_gain
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.integrable_best
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.upsilon_succ_sub
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.upsilon_succ_sub_tail
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.upsilon_succ_sub_layercake
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.marginal_antitone
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.marginal_strictAnti
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.marginal_ge_iff
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.marginal_le_iff
#print axioms NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings.holdings_optimal
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.tS_zero
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.eq_520
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portObj
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.cm_objective_eq
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portObj_eq_521
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portObj_eq_buyerObj
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portObj_zero_kappa
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portArgmax
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portArgmax_eq
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.cost_pos_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portObj_eq_522
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portArgmax_eq_empty
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portArgmax_of_eq
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portArgmax_of_gt
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.foc_523
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.PortMarketClears
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portMarketClears_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.Gamma_eq_524
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.IsPortPath
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.isPortPath_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.zero_not_solves_524
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.zero_not_isPortPath
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.not_portMarketClears_zero
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portArgmax_zero
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portAggDemand_zero
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.steady_iff_525
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.fundamental_le_of_le
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.IsPortPath.fundamental_le
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.fundamental_pos
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.zero_not_isPortPath_of_neg
#print axioms NosalRocheteau.PropertiesOfMoney.Portability.portArgmax_zero_of_neg
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.chord_lt
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.le_chord
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.qm
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.kbar
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.eq_526_iff
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net_zero
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net_one
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net_continuous
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net_strictConcaveOn
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.qm_pos
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.qm_rpow
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.qm_lt_one
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.rpow_one_sub
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.kbar_pos
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net_qm
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net_le_kbar
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net_isMaxOn
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.eq_qm_of_net_eq
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net_strictMonoOn
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net_strictAntiOn
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.not_three_roots
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.IsLowRoot
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.IsHighRoot
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.lowRoot_unique
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.highRoot_unique
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.root_cases
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.exists_roots
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.no_root_of_gt
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.roots_of_eq_kbar
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.two_roots_iff
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.eq_525_iff_526
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.steady_iff_526
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.rpow_half
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.kbar_half
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.qHf
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.qLf
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.qHf_spec
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.qLf_spec
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.sqrt_root_iff
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.qLf_pos_lt_qHf
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.two_roots_iff_half
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.two_roots_instance
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.ExistsSS
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.existsSS_iff
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.two_objects
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.two_objects_converse_false
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.highRoot_anti
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.lowRoot_mono
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.highRoot_anti_kappa
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.highRoot_anti_M
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.lowRoot_mono_kappa
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.lowRoot_mono_M
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.lowRoot_lt_qm
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.qm_lt_highRoot
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.G
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.eq_527
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.isPortPath_iff_527
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.beta_mul_one_add_rate
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.G_sub_self
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.G_strictMonoOn
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.G_continuous
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.G_zero
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.hasDerivAt_G
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.one_sub_mul_qm_rpow
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.one_lt_deriv_G_low
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.deriv_G_high_lt_one
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net_lt_of_lt_low
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net_lt_of_gt_high
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.le_net_of_mem
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.lt_net_of_mem
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.G_root
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.limit_fixed
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.tendsto_lowRoot
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.exists_path
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.unbounded_of_gt_high
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.tendsto_highRoot_iff
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.commodity_root
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.commodity_lt_net
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.commodity_net_lt
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.commodity_root_lt_one
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.commodity_unique_path
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.net_convexOn_of_nonpos
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.printed_at_most_one_root
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.printed_a_zero_no_root
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.printed_a_zero_not_strictConcave
#print axioms NosalRocheteau.PropertiesOfMoney.PortabilityExample.printed_a_neg_one_not_concave
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.genuineValue
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.counterfeitValue
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.counterfeit_le_genuine_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.offerObj
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.CFeas
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.qr
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.kbar
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cOffer
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.offerObj_eq
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.one_sub_beta
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.qr_mem
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.ratio_qr
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.eq_qr_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.kbar_mem
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cinv_kbar
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.eq_538_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.g_le_tS
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.offerObj_le
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.offerObj_cinv
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.eq_cinv_of_eq
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.demand_isMaxOn_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.demand_strictMonoOn
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cOffer_isMaxOn
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cOffer_unique
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.isMaxOn_iff
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cOffer_of_le
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cOffer_of_lt
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cq
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cphi
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cq_eq_min
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cphi_of_lt
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cq_of_le
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cphi_of_le
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cq_strictMonoOn
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.cphi_strictMonoOn
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.exists_monetary
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.no_counterfeiting
#print axioms NosalRocheteau.PropertiesOfMoney.Counterfeiting.sqrtLinear_kbar
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.s_pos
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.bellman_iff
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.kSTW_mem
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.qSTW
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.qSTW_spec
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.existsUnique_542
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.eq_542_iff
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.eq_542_iff_57
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.qSTW_strictMonoOn_sigma
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.qSTW_strictAntiOn_M
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.qSTW_strictAntiOn_r
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.f
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.eq_545_iff
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.eq_544
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.f_zero
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.f_strictConvexOn
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.f_eq
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.f_neg_iff
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.f_pos_iff
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.f_eq_zero_iff
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.f_nonpos
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.continuousOn_of_deriv
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.le_init
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.antitoneOn
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.strictly_decreasing_while_pos
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.strictAntiOn_of_pos
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.exists_lt
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.tendsto_zero
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.f_le_of_ge
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.linear_lower_bound
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.tendsto_atTop
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.eventually_surplus_neg
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.hasDerivAt_sq_max
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.sqrtPath
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.sqrtLinear_qss
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.sqrtPath_hasDerivAt
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.sqrt_continuum
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.sqrtPath_eq_zero
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.log_pos_absorb
#print axioms NosalRocheteau.PropertiesOfMoney.ShiTrejosWright.sqrtPath_not_strictAntiOn
