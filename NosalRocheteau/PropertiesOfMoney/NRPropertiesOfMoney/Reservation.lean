/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Examples
import NREnvironment.Env
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF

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
