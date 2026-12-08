/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRPropertiesOfMoney.Lotteries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic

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
