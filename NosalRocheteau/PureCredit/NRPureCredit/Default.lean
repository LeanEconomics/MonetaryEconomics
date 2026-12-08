/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRPureCredit.Commitment

/-!
# Credit default

Nosal and Rocheteau (2011), Chapter 2, Section 2.2, pp. 26–31. Buyers repay with probability
`δ`. With homogeneous `δ` the values (2.9)–(2.10) replace `y` by `δy`, and the incentive-feasible
set is `A^C` rescaled (`default_rescale_bijOn`): default risk is irrelevant unless general-good
production is bounded, in which case the set shrinks as `δ` falls
(`rescale_ADeltaBdd_mono`, `bounded_default_reduces`). With two privately known types
`δ_L < δ_H` (values (2.11)–(2.12), constraints (2.13)–(2.16)):

* pooling menus: (2.13)–(2.16) ⇔ `c(q)/δ̄ ≤ y ≤ u(q)/δ_H` (`pooling_iff`); `q*` can be pooled
  iff `c(q*) ≤ (1 − π_L(δ_H − δ_L)/δ_H) u(q*)` (`pooling_efficient_iff`), a factor equal to
  `π_H + π_L/(δ_H/δ_L)`, strictly decreasing in `δ_H/δ_L` (`poolingFactor_strictAntiOn`), so
  the (rescaled) pooling set shrinks as `δ_H/δ_L` rises (`rescale_AP_eq`, `APscaled_mono`);
* separating menus: (2.15)–(2.16) ⇔ (2.17), (2.13)–(2.14) ⇔ (2.18); `y_L ≥ y_H` and
  `q_L ≥ q_H` (`separating_order`), strictly when the menu separates and `δ_L > 0`
  (`separating_strict`); separating menus are never efficient (`separating_not_efficient`);
  with a bound on `y_L` trade shuts down as `δ_L → 0` (`separating_shutdown`, a genuine
  `Tendsto`), and not without one (`no_shutdown_without_bound`).

Printed-error note (p. 31): the claim that `q_L > q_H` strictly for every separating menu needs
`δ_L > 0`; with `δ_L = 0` the separating menu `{(0, 1), (0, 0)}` is incentive-feasible and has
`q_L = q_H` (`separating_not_strict_deltaL_zero`).
-/

namespace NosalRocheteau.PureCredit.Default

open Filter Topology NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Allocations
  NosalRocheteau.Environment.Env NosalRocheteau.Environment.Examples
  NosalRocheteau.PureCredit.Commitment

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 27, eq. (2.9): `V^b = σ[u(q) − δy] + βV^b` iff
`V^b = σ(u(q) − δy)/(1 − β)`. -/
theorem eq_2_9_iff {β σ δ q y V : ℝ} (h1 : β < 1) :
    V = σ * (P.u q - δ * y) + β * V ↔ V = σ * (P.u q - δ * y) / (1 - β) :=
  stationary_value_iff h1

/-- Nosal and Rocheteau (2011), p. 27, eq. (2.10): `V^s = σ[−c(q) + δy] + βV^s` iff
`V^s = σ(−c(q) + δy)/(1 − β)`. -/
theorem eq_2_10_iff {β σ δ q y V : ℝ} (h1 : β < 1) :
    V = σ * (-P.c q + δ * y) + β * V ↔ V = σ * (-P.c q + δ * y) / (1 - β) :=
  stationary_value_iff h1

/-- Nosal and Rocheteau (2011), p. 28: the incentive-feasible set with repayment probability
`δ`, `{(q, y) : q ≥ 0, c(q) ≤ δy ≤ u(q)}` (the participation constraints with `y` replaced by
`δy`). -/
def ADelta (δ : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ P.c x.1 ≤ δ * x.2 ∧ δ * x.2 ≤ P.u x.1}

/-- Nosal and Rocheteau (2011), p. 28: `(q, y)` is incentive-feasible with default risk iff
`(q, δy) ∈ A^C`. -/
theorem mem_ADelta_iff {δ : ℝ} {x : ℝ × ℝ} : x ∈ ADelta P δ ↔ (x.1, δ * x.2) ∈ AC P := by
  rw [mem_AC_iff]
  rfl

/-- Nosal and Rocheteau (2011), p. 28: for `δ > 0`, `(q, y) ↦ (q, δy)` is a bijection from the
incentive-feasible set with default risk onto `A^C`: the promised payment is simply scaled up
to compensate for default, and default risk has no real effect. -/
theorem default_rescale_bijOn {δ : ℝ} (hδ : 0 < δ) :
    Set.BijOn (fun x : ℝ × ℝ => (x.1, δ * x.2)) (ADelta P δ) (AC P) := by
  refine ⟨fun x hx => (mem_ADelta_iff P).mp hx, ?_, ?_⟩
  · intro x _ x' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (mul_left_cancel₀ hδ.ne' h.2)
  · intro z hz
    refine ⟨(z.1, z.2 / δ), (mem_ADelta_iff P).mpr ?_, ?_⟩
    · simp only
      rw [mul_div_cancel₀ _ hδ.ne']
      exact hz
    · simp only
      rw [mul_div_cancel₀ _ hδ.ne']

/-- Nosal and Rocheteau (2011), p. 28: for `δ > 0` the traded quantities are the same as under
commitment; in particular `q*` is incentive-feasible for every `δ > 0`. -/
theorem fst_image_ADelta {δ : ℝ} (hδ : 0 < δ) : Prod.fst '' ADelta P δ = Prod.fst '' AC P := by
  rw [← (default_rescale_bijOn P hδ).image_eq, Set.image_image]

/-- Nosal and Rocheteau (2011), p. 28: with an upper bound `ȳ` on general-good production, the
incentive-feasible set with repayment probability `δ`. -/
def ADeltaBdd (δ ybar : ℝ) : Set (ℝ × ℝ) := {x | x ∈ ADelta P δ ∧ x.2 ≤ ybar}

/-- Nosal and Rocheteau (2011), p. 28: with the bound `ȳ`, the rescaled set is
`{(q, z) ∈ A^C : z ≤ δȳ}` (`δ > 0`). -/
theorem rescale_ADeltaBdd {δ ybar : ℝ} (hδ : 0 < δ) :
    (fun x : ℝ × ℝ => (x.1, δ * x.2)) '' ADeltaBdd P δ ybar = {z | z ∈ AC P ∧ z.2 ≤ δ * ybar} := by
  ext ⟨q, z⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨q', y⟩, ⟨hx, hy⟩, rfl, rfl⟩
    exact ⟨(mem_ADelta_iff P).mp hx, mul_le_mul_of_nonneg_left hy hδ.le⟩
  · rintro ⟨hz, hzb⟩
    refine ⟨(q, z / δ), ⟨(mem_ADelta_iff P).mpr ?_, ?_⟩, rfl, ?_⟩
    · simp only
      rw [mul_div_cancel₀ _ hδ.ne']
      exact hz
    · simp only
      rw [div_le_iff₀ hδ, mul_comm]
      exact hzb
    · simp only
      rw [mul_div_cancel₀ _ hδ.ne']

/-- Nosal and Rocheteau (2011), p. 28: with a bound `ȳ ≥ 0`, the (rescaled) incentive-feasible
set shrinks as the repayment probability `δ` falls. -/
theorem rescale_ADeltaBdd_mono {δ₁ δ₂ ybar : ℝ} (h₁ : 0 < δ₁) (h : δ₁ ≤ δ₂) (hy : 0 ≤ ybar) :
    (fun x : ℝ × ℝ => (x.1, δ₁ * x.2)) '' ADeltaBdd P δ₁ ybar ⊆
      (fun x : ℝ × ℝ => (x.1, δ₂ * x.2)) '' ADeltaBdd P δ₂ ybar := by
  rw [rescale_ADeltaBdd P h₁, rescale_ADeltaBdd P (h₁.trans_le h)]
  rintro z ⟨hz, hzb⟩
  exact ⟨hz, hzb.trans (mul_le_mul_of_nonneg_right h hy)⟩

/-- Nosal and Rocheteau (2011), p. 28: with the bound `ȳ`, `q*` is incentive-feasible iff
`c(q*) ≤ δȳ` (`δ > 0`). -/
theorem qstar_mem_ADeltaBdd_iff {δ ybar : ℝ} (hδ : 0 < δ) :
    (∃ y, (P.qstar, y) ∈ ADeltaBdd P δ ybar) ↔ P.c P.qstar ≤ δ * ybar := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  constructor
  · rintro ⟨y, ⟨_, hc, _⟩, hy⟩
    exact hc.trans (mul_le_mul_of_nonneg_left hy hδ.le)
  · intro h
    refine ⟨P.c P.qstar / δ, ⟨P.qstar_pos.le, ?_, ?_⟩, ?_⟩
    · simp only
      rw [mul_div_cancel₀ _ hδ.ne']
    · simp only
      rw [mul_div_cancel₀ _ hδ.ne']
      linarith
    · simp only
      rw [div_le_iff₀ hδ, mul_comm]
      exact h

/-- Nosal and Rocheteau (2011), p. 28: with a bound `ȳ ≥ c(q*)`, `q*` is incentive-feasible
without default (`δ = 1`) but not once the default probability is high enough that
`δȳ < c(q*)`. -/
theorem bounded_default_reduces {δ ybar : ℝ} (hδ : 0 < δ) (hy : P.c P.qstar ≤ ybar)
    (hlow : δ * ybar < P.c P.qstar) :
    (∃ y, (P.qstar, y) ∈ ADeltaBdd P 1 ybar) ∧ ¬ ∃ y, (P.qstar, y) ∈ ADeltaBdd P δ ybar := by
  rw [qstar_mem_ADeltaBdd_iff P hδ, qstar_mem_ADeltaBdd_iff P one_pos, one_mul]
  exact ⟨hy, not_le.mpr hlow⟩

/-- Nosal and Rocheteau (2011), p. 28: with the bound `ȳ ≥ 0` and `δ ≥ 0`, every incentive-
feasible quantity satisfies `q ≤ c⁻¹(δȳ)`. -/
theorem fst_le_cinv_of_mem_ADeltaBdd {δ ybar : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ ybar) {x : ℝ × ℝ}
    (hx : x ∈ ADeltaBdd P δ ybar) : x.1 ≤ P.cinv (δ * ybar) := by
  obtain ⟨⟨hq, hc, _⟩, hyb⟩ := hx
  have hcb : P.c x.1 ≤ δ * ybar := hc.trans (mul_le_mul_of_nonneg_left hyb hδ)
  by_contra hlt
  push Not at hlt
  have := (P.cinv_lt_iff (mul_nonneg hδ hy) hq).mp hlt
  linarith

/-- Nosal and Rocheteau (2011), pp. 28 and 31: `c⁻¹(δȳ) → 0` as `δ → 0⁺` (`ȳ ≥ 0`). -/
theorem tendsto_cinv_mul {ybar : ℝ} (hy : 0 ≤ ybar) :
    Tendsto (fun d => P.cinv (d * ybar)) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousWithinAt P.cinv (Set.Ici 0) 0 :=
    P.cinv_continuousOn 0 (Set.mem_Ici.mpr le_rfl)
  have ht : Tendsto (fun d : ℝ => d * ybar) (𝓝[>] 0) (𝓝[Set.Ici 0] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun d : ℝ => d * ybar) (𝓝 0) (𝓝 (0 * ybar)) :=
        tendsto_id.mul_const ybar
      rw [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
      exact Set.mem_Ici.mpr (mul_nonneg hd.le hy)
  have h := hc.tendsto.comp ht
  rw [P.cinv_zero] at h
  exact h

/-- Nosal and Rocheteau (2011), p. 28: the average repayment probability
`δ̄ = π_H δ_H + π_L δ_L`, `π_L = 1 − π_H`. -/
def dbar (piH δL δH : ℝ) : ℝ := piH * δH + (1 - piH) * δL

/-- Nosal and Rocheteau (2011), p. 28: `0 < δ̄ ≤ δ_H` for `0 ≤ δ_L ≤ δ_H`, `δ_H > 0`,
`π_H ∈ (0, 1]`. -/
theorem dbar_pos_le {piH δL δH : ℝ} (hp0 : 0 < piH) (hp1 : piH ≤ 1) (hL : 0 ≤ δL)
    (hLH : δL ≤ δH) (hH : 0 < δH) : 0 < dbar piH δL δH ∧ dbar piH δL δH ≤ δH := by
  unfold dbar
  constructor <;> nlinarith

/-- Nosal and Rocheteau (2011), p. 28, eq. (2.11): the value of a type-`χ` buyer,
`V^b_χ = σ[u(q_χ) − δ_χ y_χ] + βV^b_χ` iff `V^b_χ = σ(u(q_χ) − δ_χ y_χ)/(1 − β)`. -/
theorem eq_2_11_iff {β σ δχ q y V : ℝ} (h1 : β < 1) :
    V = σ * (P.u q - δχ * y) + β * V ↔ V = σ * (P.u q - δχ * y) / (1 - β) :=
  stationary_value_iff h1

/-- Nosal and Rocheteau (2011), p. 28, eq. (2.12): the seller's value with the expectation over
the buyer's type, `V^s = σ E[−c(q_χ) + δ_χ y_χ] + βV^s`, iff
`V^s = σ E[−c(q_χ) + δ_χ y_χ]/(1 − β)`. -/
theorem eq_2_12_iff {β σ piH δL δH qL yL qH yH V : ℝ} (h1 : β < 1) :
    V = σ * (piH * (-P.c qH + δH * yH) + (1 - piH) * (-P.c qL + δL * yL)) + β * V ↔
      V = σ * (piH * (-P.c qH + δH * yH) + (1 - piH) * (-P.c qL + δL * yL)) / (1 - β) :=
  stationary_value_iff h1

/-- Nosal and Rocheteau (2011), p. 29, eq. (2.13): the buyer's participation constraint
`u(q) − δ_χ y ≥ 0`. -/
def eq_2_13 (δχ q y : ℝ) : Prop := 0 ≤ P.u q - δχ * y

/-- Nosal and Rocheteau (2011), p. 29, eq. (2.14): the seller's participation constraint
`−c(q) + y E[δ | (q, y)] ≥ 0`, with `Eδ` the seller's expectation of `δ` given the choice. -/
def eq_2_14 (Eδ q y : ℝ) : Prop := 0 ≤ -P.c q + y * Eδ

/-- Nosal and Rocheteau (2011), p. 29, eqs. (2.15)–(2.16): the type-`χ` buyer weakly prefers
`(q, y)` to `(q', y')`: `u(q) − δ_χ y ≥ u(q') − δ_χ y'`. -/
def prefers (δχ q y q' y' : ℝ) : Prop := P.u q' - δχ * y' ≤ P.u q - δχ * y

/-- Nosal and Rocheteau (2011), p. 29: for pooling menus the incentive constraints (2.15)–(2.16)
hold automatically. -/
theorem pooling_IC_auto (δχ q y : ℝ) : prefers P δχ q y q y :=
  le_refl _

/-- Nosal and Rocheteau (2011), p. 29: for `y ≥ 0` and `δ_L ≤ δ_H`, (2.13) for the `H` type
implies (2.13) for the `L` type. -/
theorem eq_2_13_H_imp_L {δL δH q y : ℝ} (hLH : δL ≤ δH) (hy : 0 ≤ y)
    (h : eq_2_13 P δH q y) : eq_2_13 P δL q y := by
  unfold eq_2_13 at *
  nlinarith

/-- Nosal and Rocheteau (2011), p. 29: the set of incentive-feasible pooling allocations
`A^P = {(q, y) ∈ ℝ²₊ : c(q)/δ̄ ≤ y ≤ u(q)/δ_H}`. -/
def AP (db δH : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ P.c x.1 / db ≤ x.2 ∧ x.2 ≤ P.u x.1 / δH}

/-- Nosal and Rocheteau (2011), p. 29: a pooling allocation `(q, y)` with `q ≥ 0` satisfies
(2.13) for both types and (2.14) with `E[δ | (q, y)] = δ̄` iff it lies in `A^P`
(`0 ≤ δ_L ≤ δ_H`, `δ̄ > 0`, `δ_H > 0`). -/
theorem pooling_iff {δL δH db q y : ℝ} (hLH : δL ≤ δH) (hb : 0 < db) (hH : 0 < δH) :
    (0 ≤ q ∧ eq_2_13 P δL q y ∧ eq_2_13 P δH q y ∧ eq_2_14 P db q y) ↔ (q, y) ∈ AP P db δH := by
  unfold eq_2_14
  constructor
  · rintro ⟨hq, _, hH', hs⟩
    unfold eq_2_13 at hH'
    have hy : P.c q / db ≤ y := by rw [div_le_iff₀ hb]; linarith
    refine ⟨hq, (div_nonneg (P.c_nonneg hq) hb.le).trans hy, hy, ?_⟩
    rw [le_div_iff₀ hH]
    linarith
  · rintro ⟨hq, hy0, hc, hu⟩
    rw [div_le_iff₀ hb] at hc
    rw [le_div_iff₀ hH] at hu
    have hHc : eq_2_13 P δH q y := by unfold eq_2_13; linarith
    exact ⟨hq, eq_2_13_H_imp_L P hLH hy0 hHc, hHc, by linarith⟩

/-- Nosal and Rocheteau (2011), p. 30: the pooling factor `1 − π_L(δ_H − δ_L)/δ_H` equals
`δ̄/δ_H = π_H + π_L δ_L/δ_H`. -/
theorem poolingFactor_eq {piH δL δH : ℝ} (hH : 0 < δH) :
    1 - (1 - piH) * (δH - δL) / δH = dbar piH δL δH / δH ∧
      1 - (1 - piH) * (δH - δL) / δH = piH + (1 - piH) * (δL / δH) := by
  unfold dbar
  constructor <;> field_simp <;> ring

/-- Nosal and Rocheteau (2011), p. 30: `q*` can be traded in a pooling menu iff
`c(q*) ≤ (1 − π_L(δ_H − δ_L)/δ_H) u(q*)`. -/
theorem pooling_efficient_iff {piH δL δH : ℝ} (hp0 : 0 < piH) (hp1 : piH ≤ 1) (hL : 0 ≤ δL)
    (hLH : δL ≤ δH) (hH : 0 < δH) :
    (∃ y, (P.qstar, y) ∈ AP P (dbar piH δL δH) δH) ↔
      P.c P.qstar ≤ (1 - (1 - piH) * (δH - δL) / δH) * P.u P.qstar := by
  obtain ⟨hb, _⟩ := dbar_pos_le hp0 hp1 hL hLH hH
  rw [(poolingFactor_eq hH).1, div_mul_eq_mul_div, le_div_iff₀ hH]
  have hc := P.c_nonneg P.qstar_pos.le
  constructor
  · rintro ⟨y, _, _, h1, h2⟩
    have := h1.trans h2
    rw [div_le_div_iff₀ hb hH] at this
    linarith
  · intro h
    refine ⟨P.c P.qstar / dbar piH δL δH, P.qstar_pos.le, div_nonneg hc hb.le, le_rfl, ?_⟩
    rw [div_le_div_iff₀ hb hH]
    linarith

/-- Nosal and Rocheteau (2011), p. 30: if `δ_H = δ_L` the pooling-efficiency condition always
holds. -/
theorem pooling_efficient_of_eq {piH δ : ℝ} :
    P.c P.qstar ≤ (1 - (1 - piH) * (δ - δ) / δ) * P.u P.qstar := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  rw [sub_self, mul_zero, zero_div, sub_zero, one_mul]
  linarith

/-- Nosal and Rocheteau (2011), p. 30: as a function of the ratio `ρ = δ_H/δ_L`, the pooling
factor is `π_H + π_L/ρ`. -/
theorem poolingFactor_ratio {piH δL δH : ℝ} (hH : 0 < δH) :
    1 - (1 - piH) * (δH - δL) / δH = piH + (1 - piH) / (δH / δL) := by
  rw [(poolingFactor_eq hH).2]
  field_simp

/-- Nosal and Rocheteau (2011), p. 30: the pooling factor `π_H + π_L/ρ` is strictly decreasing
in the ratio `ρ = δ_H/δ_L > 0` when `π_L > 0`, so the efficiency condition becomes harder to
satisfy as `δ_H/δ_L` increases. -/
theorem poolingFactor_strictAntiOn {piH : ℝ} (hp1 : piH < 1) :
    StrictAntiOn (fun ρ => piH + (1 - piH) / ρ) (Set.Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  simp only
  have : (1 - piH) / b < (1 - piH) / a := div_lt_div_of_pos_left (by linarith) ha hab
  linarith

/-- Nosal and Rocheteau (2011), p. 29, Figure 2.4: the pooling set in the coordinates
`(q, δ_H y)`, `{c(q) ≤ f·z, z ≤ u(q)}` with `f = δ̄/δ_H`. -/
def APscaled (f : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ P.c x.1 ≤ f * x.2 ∧ x.2 ≤ P.u x.1}

/-- Nosal and Rocheteau (2011), p. 29, Figure 2.4: in the coordinates `(q, δ_H y)` the pooling
set is `APscaled (δ̄/δ_H)`; it depends on the types only through the pooling factor. -/
theorem rescale_AP_eq {db δH : ℝ} (hb : 0 < db) (hH : 0 < δH) :
    (fun x : ℝ × ℝ => (x.1, δH * x.2)) '' AP P db δH = APscaled P (db / δH) := by
  ext ⟨q, z⟩
  simp only [Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨q', y⟩, ⟨hq, _, hc, hu⟩, rfl, rfl⟩
    rw [div_le_iff₀ hb] at hc
    rw [le_div_iff₀ hH] at hu
    refine ⟨hq, ?_, ?_⟩
    · have e : db / δH * (δH * y) = db * y := by field_simp
      simp only
      rw [e]
      linarith
    · simp only
      linarith
  · rintro ⟨hq, hc, hu⟩
    simp only at hq hc hu
    have hz : 0 ≤ z := by
      have := P.c_nonneg hq
      by_contra hneg
      push Not at hneg
      have : db / δH * z < 0 := mul_neg_of_pos_of_neg (div_pos hb hH) hneg
      linarith
    refine ⟨(q, z / δH), ⟨hq, div_nonneg hz hH.le, ?_, ?_⟩, rfl, ?_⟩
    · simp only
      rw [div_le_div_iff₀ hb hH]
      rw [div_mul_eq_mul_div, le_div_iff₀ hH] at hc
      linarith
    · simp only
      rw [le_div_iff₀ hH, div_mul_cancel₀ _ hH.ne']
      linarith
    · simp only
      rw [mul_div_cancel₀ _ hH.ne']

/-- Nosal and Rocheteau (2011), p. 29: the rescaled pooling set grows with the pooling factor,
hence (`poolingFactor_strictAntiOn`) shrinks as `δ_H/δ_L` increases. -/
theorem APscaled_mono {f₁ f₂ : ℝ} (h₁ : 0 < f₁) (h : f₁ ≤ f₂) :
    APscaled P f₁ ⊆ APscaled P f₂ := by
  rintro ⟨q, z⟩ ⟨hq, hc, hu⟩
  simp only at hq hc hu
  have hz : 0 ≤ z := by
    have := P.c_nonneg hq
    by_contra hneg
    push Not at hneg
    have : f₁ * z < 0 := mul_neg_of_pos_of_neg h₁ hneg
    linarith
  exact ⟨hq, hc.trans (mul_le_mul_of_nonneg_right h hz), hu⟩

/-- Nosal and Rocheteau (2011), pp. 29–31, eqs. (2.13)–(2.16): an incentive-feasible separating
menu `{(q_L, y_L), (q_H, y_H)}`: the seller's expectation after the choice of `(q_χ, y_χ)` is
`δ_χ`. -/
def SepIF (δL δH qL yL qH yH : ℝ) : Prop :=
  0 ≤ qL ∧ 0 ≤ qH ∧ eq_2_13 P δL qL yL ∧ eq_2_13 P δH qH yH ∧ eq_2_14 P δL qL yL ∧
    eq_2_14 P δH qH yH ∧ prefers P δL qL yL qH yH ∧ prefers P δH qH yH qL yL

/-- Nosal and Rocheteau (2011), p. 30, eq. (2.17): the incentive constraints (2.15)–(2.16) iff
`δ_L(y_L − y_H) ≤ u(q_L) − u(q_H) ≤ δ_H(y_L − y_H)`. -/
theorem eq_2_17 (δL δH qL yL qH yH : ℝ) :
    (prefers P δL qL yL qH yH ∧ prefers P δH qH yH qL yL) ↔
      (δL * (yL - yH) ≤ P.u qL - P.u qH ∧ P.u qL - P.u qH ≤ δH * (yL - yH)) := by
  unfold prefers
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Nosal and Rocheteau (2011), p. 30, eq. (2.18): the participation constraints (2.13)–(2.14)
of type `χ` (with `E[δ | (q_χ, y_χ)] = δ_χ`) iff `c(q_χ) ≤ δ_χ y_χ ≤ u(q_χ)`. -/
theorem eq_2_18 (δχ q y : ℝ) :
    (eq_2_13 P δχ q y ∧ eq_2_14 P δχ q y) ↔ (P.c q ≤ δχ * y ∧ δχ * y ≤ P.u q) := by
  unfold eq_2_13 eq_2_14
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Nosal and Rocheteau (2011), p. 30, eqs. (2.17)–(2.18): a separating menu is
incentive-feasible iff (2.17) and (2.18) for both types hold. -/
theorem sepIF_iff (δL δH qL yL qH yH : ℝ) :
    SepIF P δL δH qL yL qH yH ↔ 0 ≤ qL ∧ 0 ≤ qH ∧
      (δL * (yL - yH) ≤ P.u qL - P.u qH ∧ P.u qL - P.u qH ≤ δH * (yL - yH)) ∧
      (P.c qL ≤ δL * yL ∧ δL * yL ≤ P.u qL) ∧ (P.c qH ≤ δH * yH ∧ δH * yH ≤ P.u qH) := by
  rw [← eq_2_17, ← eq_2_18, ← eq_2_18]
  unfold SepIF
  tauto

/-- Nosal and Rocheteau (2011), p. 31: with `0 ≤ δ_L < δ_H`, (2.17) forces `y_L ≥ y_H` and
`q_L ≥ q_H`. -/
theorem separating_order {δL δH qL yL qH yH : ℝ} (hL : 0 ≤ δL) (hLH : δL < δH)
    (hqL : 0 ≤ qL) (hqH : 0 ≤ qH)
    (h : δL * (yL - yH) ≤ P.u qL - P.u qH ∧ P.u qL - P.u qH ≤ δH * (yL - yH)) :
    yH ≤ yL ∧ qH ≤ qL := by
  obtain ⟨h1, h2⟩ := h
  have hy : yH ≤ yL := by
    by_contra hlt
    push Not at hlt
    nlinarith
  refine ⟨hy, ?_⟩
  by_contra hlt
  push Not at hlt
  have := P.u_strictMonoOn (Set.mem_Ici.mpr hqL) (Set.mem_Ici.mpr hqH) hlt
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hy)]

/-- Nosal and Rocheteau (2011), p. 31: in a separating menu (`(q_L, y_L) ≠ (q_H, y_H)`) with
`0 < δ_L < δ_H`, (2.17) gives `y_L > y_H` and `q_L > q_H`: the low-repayment type consumes and
promises more. -/
theorem separating_strict {δL δH qL yL qH yH : ℝ} (hL : 0 < δL) (hLH : δL < δH)
    (hqL : 0 ≤ qL) (hqH : 0 ≤ qH)
    (h : δL * (yL - yH) ≤ P.u qL - P.u qH ∧ P.u qL - P.u qH ≤ δH * (yL - yH))
    (hsep : (qL, yL) ≠ (qH, yH)) : yH < yL ∧ qH < qL := by
  obtain ⟨hy, hq⟩ := separating_order P hL.le hLH hqL hqH h
  have hylt : yH < yL := by
    rcases hy.lt_or_eq with hy | hy
    · exact hy
    · exfalso
      have hu : P.u qL ≤ P.u qH := by rw [hy, sub_self, mul_zero] at h; linarith [h.2]
      have hqq : qL = qH := by
        rcases hq.lt_or_eq with hq | hq
        · exact absurd hu (not_le.mpr
            (P.u_strictMonoOn (Set.mem_Ici.mpr hqH) (Set.mem_Ici.mpr hqL) hq))
        · exact hq.symm
      exact hsep (by rw [hqq, hy])
  refine ⟨hylt, ?_⟩
  rcases hq.lt_or_eq with hq | hq
  · exact hq
  · exfalso
    rw [hq, sub_self] at h
    have : 0 < δL * (yL - yH) := mul_pos hL (by linarith)
    linarith [h.1]

/-- Nosal and Rocheteau (2011), p. 31 (printed-error counterexample): with `δ_L = 0` the strict
inequality `q_L > q_H` fails: the separating menu `{(0, 1), (0, 0)}` is incentive-feasible
(`δ_H = 1`) and has `q_L = q_H = 0`. -/
theorem separating_not_strict_deltaL_zero :
    SepIF P 0 1 0 1 0 0 ∧ ((0 : ℝ), (1 : ℝ)) ≠ (0, 0) ∧ ¬ ((0 : ℝ) < 0) := by
  refine ⟨?_, by simp, lt_irrefl 0⟩
  rw [sepIF_iff]
  simp [P.c_zero, P.u_zero]

/-- Nosal and Rocheteau (2011), p. 31: an incentive-feasible separating menu (`0 ≤ δ_L < δ_H`)
never trades `q*` with both types: separating menus are never efficient. -/
theorem separating_not_efficient {δL δH qL yL qH yH : ℝ} (hL : 0 ≤ δL) (hLH : δL < δH)
    (hIF : SepIF P δL δH qL yL qH yH) (hsep : (qL, yL) ≠ (qH, yH)) :
    ¬ (qL = P.qstar ∧ qH = P.qstar) := by
  rintro ⟨hqL, hqH⟩
  obtain ⟨h0L, h0H, h17, ⟨hcL, _⟩, _⟩ := (sepIF_iff P _ _ _ _ _ _).mp hIF
  rcases hL.lt_or_eq with hL | hL
  · have := (separating_strict P hL hLH h0L h0H h17 hsep).2
    rw [hqL, hqH] at this
    exact lt_irrefl _ this
  · subst hL
    rw [zero_mul, hqL] at hcL
    exact absurd hcL (not_le.mpr (P.c_pos P.qstar_pos))

/-- Nosal and Rocheteau (2011), p. 31: with a bound `ȳ ≥ 0` on the general good produced by
`L` buyers, any family of incentive-feasible separating menus indexed by `δ_L ∈ (0, δ_H)` has
`q_L → 0` and `q_H → 0` as `δ_L → 0⁺`: trade shuts down. -/
theorem separating_shutdown {δH ybar : ℝ} (hH : 0 < δH) (hy : 0 ≤ ybar)
    (qL yL qH yH : ℝ → ℝ)
    (hIF : ∀ d ∈ Set.Ioo 0 δH, SepIF P d δH (qL d) (yL d) (qH d) (yH d))
    (hbd : ∀ d ∈ Set.Ioo 0 δH, yL d ≤ ybar) :
    Tendsto qL (𝓝[>] 0) (𝓝 0) ∧ Tendsto qH (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Set.Ioo 0 δH := Ioo_mem_nhdsGT hH
  have hbounds : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      0 ≤ qH d ∧ qH d ≤ qL d ∧ qL d ≤ P.cinv (d * ybar) := by
    filter_upwards [hev] with d hd
    obtain ⟨h0L, h0H, h17, ⟨hcL, _⟩, _⟩ := (sepIF_iff P _ _ _ _ _ _).mp (hIF d hd)
    have hord := (separating_order P hd.1.le hd.2 h0L h0H h17).2
    refine ⟨h0H, hord, ?_⟩
    have hmem : (qL d, yL d) ∈ ADeltaBdd P d ybar :=
      ⟨⟨h0L, hcL, (((sepIF_iff P _ _ _ _ _ _).mp (hIF d hd)).2.2.2.1).2⟩, hbd d hd⟩
    exact fst_le_cinv_of_mem_ADeltaBdd P hd.1.le hy hmem
  have hlim := tendsto_cinv_mul P hy
  have hL : Tendsto qL (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hbounds.mono fun _ h => h.1.trans h.2.1) (hbounds.mono fun _ h => h.2.2)
  exact ⟨hL, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2.1)⟩

/-- Nosal and Rocheteau (2011), p. 31 (the bound is needed): without a bound on `y_L`, the
separating menus `{(q*, c(q*)/δ_L), (0, 0)}` are incentive-feasible for all small `δ_L > 0` and
`q_L = q*` does not tend to `0`. -/
theorem no_shutdown_without_bound {δH : ℝ} (hH : 0 < δH) :
    ∃ d₀ > 0, (∀ d ∈ Set.Ioo 0 d₀, SepIF P d δH P.qstar (P.c P.qstar / d) 0 0) ∧
      ¬ Tendsto (fun _ : ℝ => P.qstar) (𝓝[>] 0) (𝓝 0) := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  have hc := P.c_pos P.qstar_pos
  have hu := P.u_pos P.qstar_pos
  refine ⟨δH * P.c P.qstar / P.u P.qstar, by positivity, fun d hd => ?_, fun h => ?_⟩
  · obtain ⟨hd0, hd1⟩ := hd
    have hdc : d * (P.c P.qstar / d) = P.c P.qstar := mul_div_cancel₀ _ hd0.ne'
    have hdu : d * P.u P.qstar < δH * P.c P.qstar := by
      rwa [lt_div_iff₀ hu] at hd1
    have hHy : P.u P.qstar ≤ δH * (P.c P.qstar / d) := by
      rw [mul_div_assoc', le_div_iff₀ hd0]
      linarith
    rw [sepIF_iff]
    simp only [P.u_zero, P.c_zero, mul_zero, sub_zero, le_refl, and_true, true_and]
    refine ⟨P.qstar_pos.le, ?_, ⟨by rw [hdc], by rw [hdc]; linarith⟩⟩
    rw [hdc]
    exact ⟨by linarith, hHy⟩
  · exact P.qstar_pos.ne' (tendsto_nhds_unique tendsto_const_nhds h)

/-- Nosal and Rocheteau (2011), p. 31 with `u = 2√q`, `c = q` (instance, non-vacuity): with
`δ_L = 1/2`, `δ_H = 1` the separating menu `{(1, 2), (0, 0)}` is incentive-feasible. -/
theorem sqrtLinear_separating : SepIF sqrtLinear (1 / 2) 1 1 2 0 0 := by
  have hu1 : sqrtLinear.u 1 = 2 := by
    change 2 * Real.sqrt 1 = 2
    rw [Real.sqrt_one, mul_one]
  have hc1 : sqrtLinear.c 1 = 1 := rfl
  rw [sepIF_iff, hu1, hc1, sqrtLinear.u_zero, sqrtLinear.c_zero]
  norm_num

/-- Nosal and Rocheteau (2011), p. 30 with `u = 2√q`, `c = q` (instance): with `π_H = 1/2`,
`δ_L = 1/2`, `δ_H = 1` the pooling factor is `3/4` and `q*` can be pooled; with `π_H = 1/4`,
`δ_L = 0`, `δ_H = 1` the factor is `1/4` and it cannot. -/
theorem sqrtLinear_pooling :
    (∃ y, (sqrtLinear.qstar, y) ∈ AP sqrtLinear (dbar (1 / 2) (1 / 2) 1) 1) ∧
      ¬ ∃ y, (sqrtLinear.qstar, y) ∈ AP sqrtLinear (dbar (1 / 4) 0 1) 1 := by
  have hu : sqrtLinear.u sqrtLinear.qstar = 2 := by
    rw [sqrtLinear_qstar]
    change 2 * Real.sqrt 1 = 2
    rw [Real.sqrt_one, mul_one]
  have hc : sqrtLinear.c sqrtLinear.qstar = 1 := by
    rw [sqrtLinear_qstar]
    rfl
  rw [pooling_efficient_iff sqrtLinear (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_pos, pooling_efficient_iff sqrtLinear (by norm_num) (by norm_num) le_rfl
    (by norm_num) one_pos, hu, hc]
  norm_num

end NosalRocheteau.PureCredit.Default
