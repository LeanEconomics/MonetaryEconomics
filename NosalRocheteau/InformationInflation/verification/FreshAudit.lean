import NRMoneyInEquilibrium.MoneyDemand
import NRMoneyInEquilibrium.TakeItOrLeaveIt
import NREnvironment.Examples
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Stochastic money growth with symmetrically informed agents

Nosal and Rocheteau (2011), Chapter 7 "Information, Monetary Policy, and the Inflation–Output
Trade-Off", Section 7.1 "Stochastic Money Growth", pp. 162–167, eqs. (7.1)–(7.6).

Money grows at the gross rate `γ̄` with probability `α` and `γ̲ < γ̄` with probability `1 − α`.
The expected gross return on money is `R̄ = (1 − α)/γ̲ + α/γ̄` (`Rbar`, p. 163), which lies
strictly between `1/γ̄` and `1/γ̲` (`Rbar_mem_Ioo`). The cost of holding money is
`ı̂ = β⁻¹ − R̄` (`ihat`, p. 166) and the nominal rate of §7.1.1 is `i = 1/(β R̄) − 1` (`iU`,
p. 165), with the book's identity `i R̄ = ı̂` (`iU_mul_Rbar`).

**Uninformed agents, §7.1.1, (7.3)–(7.4).** With take-it-or-leave-it offers at the expected
value of money `φᵉ = R̄ φ_{t−1}`, the buyer's problem (7.3) is `β` times Ch 4's money-demand
problem with `i = 1/(βR̄) − 1` in real balances `z = φᵉ m` (`obj73_eq`, `obj73_isMaxOn_iff`),
and it becomes the choice of `q ∈ [0, q*]` of p. 165 (`demandObj_c_eq`). For `ı̂ > 0` the solution
is unique and the quantity is the Ch 4 quantity `q(i)` with `u'(q)/c'(q) = 1 + i/σ`, (7.4)
(`uninformed_existsUnique`, `uninformed_q_eq`, `uninformed_foc`); `q = q*` iff `R̄ = β⁻¹`
(`uninformed_q_eq_qstar_iff`). Many pairs `(γ̲, γ̄)` give the Friedman rule: for every `γ̄ > αβ`
there is exactly one `γ̲ > 0` with `R̄ = β⁻¹` (`friedman_rule_existsUnique`).

**Informed agents, §7.1.2, (7.5)–(7.6).** If the money growth rate is announced before the DM,
the buyer obtains `q_H(m) = q(φ_{t−1}m/γ̲)` and `q_L(m) = q(φ_{t−1}m/γ̄)` with
`q_L(m) ≤ q_H(m)` (`qL_le_qH`). The problem (7.5) is `β` times a money-demand problem with
cost `ı̂` and surplus `S_inf(z) = (1 − α) S(z/γ̲) + α S(z/γ̄)` (`obj75_eq`), which has the
`DemandShape` of Ch 4 with threshold `γ̄ c(q*)` (`Sinf_demandShape`, `Sinf_demandSmooth`). Hence
for `ı̂ > 0` there is a unique solution (`informed_existsUnique`); a positive `z` solves (7.5)
iff the first-order condition (7.6) holds (`informed_isMaxOn_iff_foc`), so **(7.6) has exactly
one root**, a claim the book makes without proof (`foc76_unique`). At `ı̂ = 0` every solution
has `q_L = q_H = q*` (`informed_friedman_rule`).
-/

namespace NosalRocheteau.InformationInflation.Uninformed

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

/-! ### Expected return and the cost of holding money -/

/-- Nosal and Rocheteau (2011), p. 163: the expected gross rate of return on money,
`R̄ = E_{t−1}[φ_t/φ_{t−1}] = (1 − α)/γ̲ + α/γ̄`. -/
noncomputable def Rbar (α γL γH : ℝ) : ℝ := (1 - α) / γL + α / γH

/-- Nosal and Rocheteau (2011), p. 166, below (7.6), and (7.23), p. 175: the cost of holding
money `ı̂ = β⁻¹ − R̄`. -/
noncomputable def ihat (β α γL γH : ℝ) : ℝ := β⁻¹ - Rbar α γL γH

/-- Nosal and Rocheteau (2011), p. 165: the nominal interest rate of §7.1.1,
`i = 1/(β R̄) − 1`. -/
noncomputable def iU (β α γL γH : ℝ) : ℝ := 1 / (β * Rbar α γL γH) - 1

variable {β α γL γH : ℝ}

/-- Nosal and Rocheteau (2011), p. 163: `R̄ > 0` for positive growth rates and `α ∈ [0, 1]`. -/
theorem Rbar_pos (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hL : 0 < γL) (hH : 0 < γH) :
    0 < Rbar α γL γH := by
  unfold Rbar
  rcases hα0.lt_or_eq with h | h
  · have : 0 < α / γH := div_pos h hH
    have : 0 ≤ (1 - α) / γL := div_nonneg (by linarith) hL.le
    linarith
  · subst h
    simp only [sub_zero, zero_div, add_zero]
    exact one_div_pos.mpr hL

/-- Nosal and Rocheteau (2011), p. 163 and p. 184: for `α ∈ (0, 1)` and `0 < γ̲ < γ̄`, the expected
return is a strict average, `1/γ̄ < R̄ < 1/γ̲`. -/
theorem Rbar_mem_Ioo (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < γL) (hLH : γL < γH) :
    Rbar α γL γH ∈ Set.Ioo (1 / γH) (1 / γL) := by
  have hH : 0 < γH := hL.trans hLH
  have hinv : 1 / γH < 1 / γL := one_div_lt_one_div_of_lt hL hLH
  unfold Rbar
  rw [div_eq_mul_one_div (1 - α), div_eq_mul_one_div α]
  constructor <;> nlinarith

/-- Nosal and Rocheteau (2011), p. 166, below (7.6): `i R̄ = ı̂`. -/
theorem iU_mul_Rbar (hβ : 0 < β) (hR : 0 < Rbar α γL γH) :
    iU β α γL γH * Rbar α γL γH = ihat β α γL γH := by
  unfold iU ihat
  field_simp

/-- Nosal and Rocheteau (2011), p. 166: `i` and `ı̂` have the same sign: `0 < i ↔ 0 < ı̂`. -/
theorem iU_pos_iff (hβ : 0 < β) (hR : 0 < Rbar α γL γH) :
    0 < iU β α γL γH ↔ 0 < ihat β α γL γH := by
  rw [← iU_mul_Rbar hβ hR]
  exact (mul_pos_iff_of_pos_right hR).symm

/-- Nosal and Rocheteau (2011), p. 165: `i = 0` iff `R̄ = β⁻¹` (the Friedman rule). -/
theorem iU_eq_zero_iff (hβ : 0 < β) (hR : 0 < Rbar α γL γH) :
    iU β α γL γH = 0 ↔ Rbar α γL γH = β⁻¹ := by
  unfold iU
  rw [sub_eq_zero, div_eq_one_iff_eq (mul_pos hβ hR).ne']
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h, mul_inv_cancel₀ hβ.ne']

/-- Nosal and Rocheteau (2011), p. 166: `ı̂ = 0` iff `R̄ = β⁻¹`. -/
theorem ihat_eq_zero_iff : ihat β α γL γH = 0 ↔ Rbar α γL γH = β⁻¹ := by
  unfold ihat
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 165: many pairs `(γ̲, γ̄)` implement the Friedman rule
`R̄ = β⁻¹`: for `α ∈ (0, 1)`, `β > 0` and each `γ̄ > αβ` there is exactly one `γ̲ > 0` with
`R̄ = β⁻¹`. -/
theorem friedman_rule_existsUnique (hβ : 0 < β) (hα0 : 0 < α) (hα1 : α < 1) (hH : α * β < γH) :
    ∃! γL, 0 < γL ∧ Rbar α γL γH = β⁻¹ := by
  have hH0 : 0 < γH := lt_of_le_of_lt (mul_pos hα0 hβ).le hH
  have hden : 0 < β⁻¹ - α / γH := by
    rw [sub_pos, div_lt_iff₀ hH0, ← div_eq_inv_mul, lt_div_iff₀ hβ]
    linarith
  refine ⟨(1 - α) / (β⁻¹ - α / γH), ⟨div_pos (by linarith) hden, ?_⟩, ?_⟩
  · unfold Rbar
    rw [div_div_eq_mul_div, mul_div_assoc, mul_div_cancel₀ _
      (by linarith : (1 : ℝ) - α ≠ 0)]
    ring
  · rintro γ ⟨hγ, hR⟩
    unfold Rbar at hR
    have h1 : (1 - α) / γ = β⁻¹ - α / γH := by linarith
    rw [← h1, div_div_cancel₀ (by linarith : (1 : ℝ) - α ≠ 0)]

/-! ### Uninformed agents, (7.3)–(7.4) -/

variable {P : DMPrefs} {σ : ℝ}

/-- Nosal and Rocheteau (2011), (7.3), p. 165: the buyer's CM objective when nobody knows `γ_t`
in the DM, `−φ_{t−1} m + β [σ (u(q) − c(q)) + φᵉ m]` with take-it-or-leave-it quantity
`q = q(φᵉ m)`, i.e. `c(q) = min(c(q*), φᵉ m)`. -/
noncomputable def obj73 (P : DMPrefs) (β σ φ φe m : ℝ) : ℝ :=
  -φ * m + β * (σ * tS P (φe * m) + φe * m)

/-- Nosal and Rocheteau (2011), (7.3), p. 165: with `φᵉ = R̄ φ_{t−1}`, the objective (7.3) is `β`
times Ch 4's money-demand objective with `i = 1/(βR̄) − 1` at real balances `z = φᵉ m`. -/
theorem obj73_eq (hβ : 0 < β) (hR : 0 < Rbar α γL γH) (φ m : ℝ) :
    obj73 P β σ φ (Rbar α γL γH * φ) m =
      β * demandObj (tS P) σ (iU β α γL γH) (Rbar α γL γH * φ * m) := by
  unfold obj73 demandObj iU
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (7.3), p. 165: `m ≥ 0` solves (7.3) iff the real balances
`z = φᵉ m` solve the money-demand problem `max_{z ≥ 0} −i z + σ S(z)`. -/
theorem obj73_isMaxOn_iff (hβ : 0 < β) (hR : 0 < Rbar α γL γH) {φ : ℝ} (hφ : 0 < φ) {m : ℝ} :
    IsMaxOn (obj73 P β σ φ (Rbar α γL γH * φ)) (Set.Ici 0) m ↔
      IsMaxOn (demandObj (tS P) σ (iU β α γL γH)) (Set.Ici 0) (Rbar α γL γH * φ * m) := by
  have hk : 0 < Rbar α γL γH * φ := mul_pos hR hφ
  constructor
  · intro h z (hz : 0 ≤ z)
    have := h (show z / (Rbar α γL γH * φ) ∈ Set.Ici 0 from div_nonneg hz hk.le)
    simp only [Set.mem_ofPred_eq, obj73_eq hβ hR] at this ⊢
    rw [mul_div_cancel₀ z hk.ne'] at this
    exact le_of_mul_le_mul_left this hβ
  · intro h m' (hm' : 0 ≤ m')
    have := h (show Rbar α γL γH * φ * m' ∈ Set.Ici 0 from mul_nonneg hk.le hm')
    simp only [Set.mem_ofPred_eq, obj73_eq hβ hR] at this ⊢
    exact mul_le_mul_of_nonneg_left this hβ.le

/-- Nosal and Rocheteau (2011), p. 165: on `[0, c(q*)]` the money-demand objective at `z = c(q)`
is the objective of the choice of `q ∈ [0, q*]`, `−i c(q) + σ (u(q) − c(q))`. -/
theorem demandObj_c_eq {i q : ℝ} (hq : 0 ≤ q) (hqs : q ≤ P.qstar) :
    demandObj (tS P) σ i (P.c q) = -i * P.c q + σ * (P.u q - P.c q) := by
  have hle : P.c q ≤ P.c P.qstar := P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq)
    (Set.mem_Ici.mpr P.qstar_pos.le) hqs
  rw [demandObj, tS_eq_g (P.c_nonneg hq) hle, g_c hq]
  rfl

/-- Nosal and Rocheteau (2011), (7.3)–(7.4), p. 165: if `ı̂ > 0` the uninformed buyer's problem
(7.3) has a unique solution `m ≥ 0`. -/
theorem uninformed_existsUnique (hβ : 0 < β) (hσ : 0 < σ) (hR : 0 < Rbar α γL γH)
    (hi : 0 < ihat β α γL γH) {φ : ℝ} (hφ : 0 < φ) :
    ∃! m, 0 ≤ m ∧ IsMaxOn (obj73 P β σ φ (Rbar α γL γH * φ)) (Set.Ici 0) m := by
  have hk : 0 < Rbar α γL γH * φ := mul_pos hR hφ
  obtain ⟨z, ⟨hz0, hz⟩, hu⟩ :=
    existsUnique_isMaxOn (σ := σ) (tS_demandShape (P := P)) hσ ((iU_pos_iff hβ hR).mpr hi)
  refine ⟨z / (Rbar α γL γH * φ), ⟨div_nonneg hz0 hk.le, ?_⟩, ?_⟩
  · rw [obj73_isMaxOn_iff hβ hR hφ, mul_div_cancel₀ z hk.ne']
    exact hz
  · rintro m ⟨hm0, hm⟩
    rw [obj73_isMaxOn_iff hβ hR hφ] at hm
    rw [← hu _ ⟨mul_nonneg hk.le hm0, hm⟩, mul_div_cancel_left₀ m hk.ne']

/-- Nosal and Rocheteau (2011), (7.4), p. 165: if `ı̂ > 0` the quantity traded by an uninformed
buyer at a solution of (7.3) is Ch 4's `q(i)`, `i = 1/(βR̄) − 1`, which lies in `(0, q*)`. -/
theorem uninformed_q_eq (hS : P.Smooth) (hβ : 0 < β) (hσ : 0 < σ) (hR : 0 < Rbar α γL γH)
    (hi : 0 < ihat β α γL γH) {φ m : ℝ} (hφ : 0 < φ) (hm0 : 0 ≤ m)
    (hm : IsMaxOn (obj73 P β σ φ (Rbar α γL γH * φ)) (Set.Ici 0) m) :
    tq P (Rbar α γL γH * φ * m) = qD P σ (iU β α γL γH) ∧
      qD P σ (iU β α γL γH) ∈ Set.Ioo 0 P.qstar := by
  have hiU := (iU_pos_iff hβ hR).mpr hi
  have hk : 0 < Rbar α γL γH * φ := mul_pos hR hφ
  rw [obj73_isMaxOn_iff hβ hR hφ, tioli_isMaxOn_iff hS hσ hiU (mul_nonneg hk.le hm0)] at hm
  have hmem := qD_mem (P := P) hS hσ hiU
  refine ⟨?_, hmem.1⟩
  rw [hm, tq_of_lt]
  · exact P.cinv_c hmem.1.1.le
  · exact P.c_strictMonoOn (Set.mem_Ici.mpr hmem.1.1.le) (Set.mem_Ici.mpr P.qstar_pos.le)
      hmem.1.2

/-- Nosal and Rocheteau (2011), (7.4), p. 165: the first-order condition `u'(q)/c'(q) = 1 + i/σ`,
whose root is unique (`eq_qD_iff` of Ch 4) and does not depend on the realised growth rate. -/
theorem uninformed_foc (hS : P.Smooth) (hβ : 0 < β) (hσ : 0 < σ) (hR : 0 < Rbar α γL γH)
    (hi : 0 < ihat β α γL γH) {q : ℝ} (hq : 0 < q) :
    ratio P q = 1 + iU β α γL γH / σ ↔ q = qD P σ (iU β α γL γH) :=
  eq_qD_iff hS hσ ((iU_pos_iff hβ hR).mpr hi) hq

/-- Nosal and Rocheteau (2011), p. 165: at a solution of (7.3) the uninformed buyer trades `q*`
iff `R̄ = β⁻¹` (a solution exists only if `ı̂ ≥ 0`). -/
theorem uninformed_q_eq_qstar_iff (hS : P.Smooth) (hβ : 0 < β) (hσ : 0 < σ)
    (hR : 0 < Rbar α γL γH) {φ m : ℝ} (hφ : 0 < φ) (hm0 : 0 ≤ m)
    (hm : IsMaxOn (obj73 P β σ φ (Rbar α γL γH * φ)) (Set.Ici 0) m) :
    tq P (Rbar α γL γH * φ * m) = P.qstar ↔ Rbar α γL γH = β⁻¹ := by
  have hk : 0 < Rbar α γL γH * φ := mul_pos hR hφ
  have hz0 : 0 ≤ Rbar α γL γH * φ * m := mul_nonneg hk.le hm0
  rcases lt_trichotomy (iU β α γL γH) 0 with hneg | hzero | hpos
  · exact absurd ⟨_, (obj73_isMaxOn_iff hβ hR hφ).mp hm⟩ (tioli_not_exists_of_neg hσ.le hneg)
  · rw [← iU_eq_zero_iff hβ hR]
    simp only [hzero, iff_true]
    have hm' := (obj73_isMaxOn_iff hβ hR hφ).mp hm
    rw [hzero, tioli_isMaxOn_zero_iff hσ hz0] at hm'
    exact tq_of_le hm'
  · have hi : 0 < ihat β α γL γH := (iU_pos_iff hβ hR).mp hpos
    obtain ⟨h1, h2⟩ := uninformed_q_eq hS hβ hσ hR hi hφ hm0 hm
    rw [h1]
    constructor
    · intro h
      exact absurd h h2.2.ne
    · intro h
      exact absurd ((iU_eq_zero_iff hβ hR).mpr h) hpos.ne'

/-- Nosal and Rocheteau (2011), (7.4), p. 165, with `u = 2√q`, `c = q` (`q* = 1`): for `ı̂ > 0`
an uninformed buyer at a solution of (7.3) trades `q = (σ/(σ + i))²`, `i = 1/(βR̄) − 1`. -/
theorem sqrtLinear_uninformed_q (hβ : 0 < β) (hσ : 0 < σ) (hR : 0 < Rbar α γL γH)
    (hi : 0 < ihat β α γL γH) {φ m : ℝ} (hφ : 0 < φ) (hm0 : 0 ≤ m)
    (hm : IsMaxOn (obj73 Examples.sqrtLinear β σ φ (Rbar α γL γH * φ)) (Set.Ici 0) m) :
    tq Examples.sqrtLinear (Rbar α γL γH * φ * m) =
      (σ / (σ + iU β α γL γH)) ^ 2 := by
  rw [(uninformed_q_eq Examples.sqrtLinear_smooth hβ hσ hR hi hφ hm0 hm).1,
    sqrtLinear_qD hσ ((iU_pos_iff hβ hR).mpr hi)]

/-! ### Informed agents, (7.5)–(7.6) -/

/-- Nosal and Rocheteau (2011), p. 166: the quantity an informed buyer with `m` asks for when
`γ_t = γ̲` is announced, `c(q_H) = min(φ_{t−1} m/γ̲, c(q*))`. -/
noncomputable def qHm (P : DMPrefs) (γL φ m : ℝ) : ℝ := tq P (φ * m / γL)

/-- Nosal and Rocheteau (2011), p. 166: the quantity when `γ_t = γ̄` is announced,
`c(q_L) = min(φ_{t−1} m/γ̄, c(q*))`. -/
noncomputable def qLm (P : DMPrefs) (γH φ m : ℝ) : ℝ := tq P (φ * m / γH)

/-- Nosal and Rocheteau (2011), p. 166: since `γ̄ > γ̲`, `q_L(m) ≤ q_H(m)`. -/
theorem qL_le_qH (hL : 0 < γL) (hLH : γL ≤ γH) {φ m : ℝ} (hφ : 0 ≤ φ) (hm : 0 ≤ m) :
    qLm P γH φ m ≤ qHm P γL φ m := by
  have hz : 0 ≤ φ * m := mul_nonneg hφ hm
  exact tioli_qMonotone (P := P) (Set.mem_Ici.mpr (div_nonneg hz (hL.trans_le hLH).le))
    (Set.mem_Ici.mpr (div_nonneg hz hL.le)) (div_le_div_of_nonneg_left hz hL hLH)

/-- Nosal and Rocheteau (2011), (7.6), p. 166: the expected DM surplus of an informed buyer
with real balances `z = φ_{t−1} m`, `S_inf(z) = (1 − α) S(z/γ̲) + α S(z/γ̄)`. -/
noncomputable def Sinf (P : DMPrefs) (α γL γH z : ℝ) : ℝ :=
  (1 - α) * tS P (z / γL) + α * tS P (z / γH)

/-- Nosal and Rocheteau (2011), (7.5), p. 166: the informed buyer's CM objective
`−φ_{t−1} m + βσ(1 − α)[u(q_H) − c(q_H)] + βσα[u(q_L) − c(q_L)] + β φᵉ m`. -/
noncomputable def obj75 (P : DMPrefs) (β σ α γL γH φ m : ℝ) : ℝ :=
  -φ * m + β * σ * (1 - α) * tS P (φ * m / γL) + β * σ * α * tS P (φ * m / γH) +
    β * (Rbar α γL γH * φ) * m

/-- Nosal and Rocheteau (2011), (7.5)–(7.6), p. 166: (7.5) is `β` times the money-demand
objective with cost `ı̂` and surplus `S_inf` at `z = φ_{t−1} m`. -/
theorem obj75_eq (hβ : 0 < β) (φ m : ℝ) :
    obj75 P β σ α γL γH φ m = β * demandObj (Sinf P α γL γH) σ (ihat β α γL γH) (φ * m) := by
  unfold obj75 demandObj Sinf ihat
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (7.5), p. 166: `m ≥ 0` solves (7.5) iff `z = φ_{t−1} m` solves
`max_{z ≥ 0} −ı̂ z + σ S_inf(z)`. -/
theorem obj75_isMaxOn_iff (hβ : 0 < β) {φ : ℝ} (hφ : 0 < φ) {m : ℝ} :
    IsMaxOn (obj75 P β σ α γL γH φ) (Set.Ici 0) m ↔
      IsMaxOn (demandObj (Sinf P α γL γH) σ (ihat β α γL γH)) (Set.Ici 0) (φ * m) := by
  constructor
  · intro h z (hz : 0 ≤ z)
    have := h (show z / φ ∈ Set.Ici 0 from div_nonneg hz hφ.le)
    simp only [Set.mem_ofPred_eq, obj75_eq hβ] at this ⊢
    rw [mul_div_cancel₀ z hφ.ne'] at this
    exact le_of_mul_le_mul_left this hβ
  · intro h m' (hm' : 0 ≤ m')
    have := h (show φ * m' ∈ Set.Ici 0 from mul_nonneg hφ.le hm')
    simp only [Set.mem_ofPred_eq, obj75_eq hβ] at this ⊢
    exact mul_le_mul_of_nonneg_left this hβ.le

/-- Nosal and Rocheteau (2011), Ch 4, p. 17 and (4.14): under `DMPrefs.Smooth`,
`u'(q*)/c'(q*) = 1`. -/
theorem ratio_qstar (hS : P.Smooth) : ratio P P.qstar = 1 := by
  rw [ratio, hS.deriv_u_qstar, div_self (hS.deriv_c_pos P.qstar_pos).ne']

/-- Nosal and Rocheteau (2011), (4.14), p. 67, used in (7.6): under `DMPrefs.Smooth`, the
take-it-or-leave-it surplus has derivative `u'(q(z))/c'(q(z)) − 1` at every `z > 0` (zero from
`c(q*)` on, including the kink at `c(q*)`). -/
theorem hasDerivAt_tS_of_pos (hS : P.Smooth) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (tS P) (ratio P (tq P z) - 1) z := by
  rcases lt_trichotomy z (P.c P.qstar) with hlt | heq | hgt
  · rw [tq_of_lt hlt]
    exact hasDerivAt_tS hS hz hlt
  · rw [tq_of_le heq.ge, ratio_qstar hS, sub_self, heq]
    have hzb := zbar_pos P
    have hL : HasDerivWithinAt (tS P) 0 (Set.Ioc 0 (P.c P.qstar)) (P.c P.qstar) :=
      (hasDerivAt_g_zbar hS).hasDerivWithinAt.congr (fun y hy => tS_eq_g hy.1.le hy.2)
        (tS_eq_g hzb.le le_rfl)
    have hR : HasDerivWithinAt (tS P) 0 (Set.Ici (P.c P.qstar)) (P.c P.qstar) :=
      (hasDerivWithinAt_const (P.c P.qstar) _ (P.surplus P.qstar)).congr
        (fun y hy => tS_of_le hy) (tS_of_le le_rfl)
    have hU := hL.union hR
    rw [Set.Ioc_union_Ici_eq_Ioi hzb] at hU
    exact hU.hasDerivAt (Ioi_mem_nhds hzb)
  · rw [tq_of_le hgt.le, ratio_qstar hS, sub_self]
    refine (hasDerivAt_const z (P.surplus P.qstar)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    exact tS_of_le (le_of_lt hy)

/-- Nosal and Rocheteau (2011), (7.6), p. 166: a strictly concave function on `[0, b]`, composed
with `z ↦ z/a` (`a > 0`), is strictly concave on `[0, a b]`. -/
theorem strictConcaveOn_comp_div {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hf : StrictConcaveOn ℝ (Set.Icc 0 b) f) :
    StrictConcaveOn ℝ (Set.Icc 0 (a * b)) (fun z => f (z / a)) := by
  have hmem : ∀ x ∈ Set.Icc 0 (a * b), x / a ∈ Set.Icc 0 b := fun x hx =>
    ⟨div_nonneg hx.1 ha.le, (div_le_iff₀ ha).mpr (by linarith [hx.2])⟩
  refine ⟨convex_Icc _ _, fun x hx y hy hxy s t hs ht hst => ?_⟩
  have hne : x / a ≠ y / a := fun h => hxy (by field_simp at h; exact h)
  have := hf.2 (hmem x hx) (hmem y hy) hne hs ht hst
  simp only [smul_eq_mul] at this ⊢
  have he : (s * x + t * y) / a = s * (x / a) + t * (y / a) := by ring
  rw [he]
  exact this

/-- Nosal and Rocheteau (2011), (7.6), p. 166: a concave function on `[0, ∞)`, composed with
`z ↦ z/a` (`a > 0`), is concave on `[0, ∞)`. -/
theorem concaveOn_comp_div {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hf : ConcaveOn ℝ (Set.Ici 0) f) :
    ConcaveOn ℝ (Set.Ici 0) (fun z => f (z / a)) := by
  refine ⟨convex_Ici _, fun x hx y hy s t hs ht hst => ?_⟩
  have := hf.2 (Set.mem_Ici.mpr (div_nonneg (Set.mem_Ici.mp hx) ha.le))
    (Set.mem_Ici.mpr (div_nonneg (Set.mem_Ici.mp hy) ha.le)) hs ht hst
  simp only [smul_eq_mul] at this ⊢
  have he : (s * x + t * y) / a = s * (x / a) + t * (y / a) := by ring
  rw [he]
  exact this

/-- Nosal and Rocheteau (2011), (7.5)–(7.6), p. 166: for `α ∈ (0, 1)` and `0 < γ̲ < γ̄`, the
informed surplus `S_inf` has the `DemandShape` of Ch 4 with threshold `γ̄ c(q*)`: `S_inf(0) = 0`,
continuous and strictly concave on `[0, γ̄ c(q*)]`, constant beyond, and the Inada condition. -/
theorem Sinf_demandShape (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < γL) (hLH : γL < γH) :
    DemandShape (Sinf P α γL γH) (γH * P.c P.qstar) where
  zbar_pos := mul_pos (hL.trans hLH) (zbar_pos P)
  map_zero := by
    simp only [Sinf, zero_div]
    have h0 : tS P 0 = 0 := (tioli P).Sb_zero
    rw [h0]
    ring
  continuousOn := by
    have hH : 0 < γH := hL.trans hLH
    have hc := (tS_demandShape (P := P)).continuousOn_Ici
    have h1 : ContinuousOn (fun z => tS P (z / γL)) (Set.Icc 0 (γH * P.c P.qstar)) :=
      hc.comp (continuousOn_id.div_const γL) (fun z hz => div_nonneg hz.1 hL.le)
    have h2 : ContinuousOn (fun z => tS P (z / γH)) (Set.Icc 0 (γH * P.c P.qstar)) :=
      hc.comp (continuousOn_id.div_const γH) (fun z hz => div_nonneg hz.1 hH.le)
    exact (continuousOn_const.mul h1).add (continuousOn_const.mul h2)
  strictConcaveOn := by
    have hH : 0 < γH := hL.trans hLH
    have hB : StrictConcaveOn ℝ (Set.Icc 0 (γH * P.c P.qstar)) (fun z => α * tS P (z / γH)) :=
      Examples.strictConcaveOn_const_mul hα0 (strictConcaveOn_comp_div hH tS_strictConcaveOn)
    have hA : ConcaveOn ℝ (Set.Icc 0 (γH * P.c P.qstar)) (fun z => (1 - α) * tS P (z / γL)) :=
      ((concaveOn_comp_div hL tS_concaveOn).smul (by linarith : (0 : ℝ) ≤ 1 - α)).subset
        Set.Icc_subset_Ici_self (convex_Icc _ _)
    exact hA.add_strictConcaveOn hB
  eq_of_le z hz := by
    have hH : 0 < γH := hL.trans hLH
    have hzH : P.c P.qstar ≤ z / γH := (le_div_iff₀ hH).mpr (by linarith)
    have hzL : P.c P.qstar ≤ z / γL :=
      hzH.trans (div_le_div_of_nonneg_left ((mul_nonneg hH.le (zbar_pos P).le).trans hz) hL
        hLH.le)
    have hbH : P.c P.qstar ≤ γH * P.c P.qstar / γH := by rw [mul_div_cancel_left₀ _ hH.ne']
    have hbL : P.c P.qstar ≤ γH * P.c P.qstar / γL :=
      hbH.trans (div_le_div_of_nonneg_left (mul_nonneg hH.le (zbar_pos P).le) hL hLH.le)
    simp only [Sinf, tS_of_le hzH, tS_of_le hzL, tS_of_le hbH, tS_of_le hbL]
  inada := by
    have hH : 0 < γH := hL.trans hLH
    have ht : Tendsto (fun z : ℝ => z / γH) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := ((continuous_id.div_const γH).tendsto 0)
        simp only [id, zero_div] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
        exact div_pos hz hH
    have hlim := ((tS_demandShape (P := P)).inada.comp ht).const_mul_atTop
      (div_pos hα0 hH)
    refine tendsto_atTop_mono' _ ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    simp only [Function.comp_apply, Sinf]
    have h1 : 0 ≤ tS P (z / γL) := (tioli P).Sb_nonneg (div_nonneg hz.le hL.le)
    have h2 : α / γH * (tS P (z / γH) / (z / γH)) = α * tS P (z / γH) / z := by
      field_simp
    rw [h2]
    have h3 : 0 ≤ (1 - α) * tS P (z / γL) / z := div_nonneg (mul_nonneg (by linarith) h1) hz.le
    rw [add_div]
    linarith

/-- Nosal and Rocheteau (2011), (7.6), p. 166: the right side of (7.6),
`(1 − α)/γ̲ · (u'(q_H)/c'(q_H) − 1) + α/γ̄ · (u'(q_L)/c'(q_L) − 1)`, at real balances `z`. -/
noncomputable def foc76 (P : DMPrefs) (α γL γH z : ℝ) : ℝ :=
  (1 - α) / γL * (ratio P (tq P (z / γL)) - 1) + α / γH * (ratio P (tq P (z / γH)) - 1)

/-- Nosal and Rocheteau (2011), (7.6), p. 166: under `DMPrefs.Smooth`, `S_inf'(z)` is the right
side of (7.6) for every `z > 0`. -/
theorem hasDerivAt_Sinf (hS : P.Smooth) (hL : 0 < γL) (hH : 0 < γH) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (Sinf P α γL γH) (foc76 P α γL γH z) z := by
  have h1 : HasDerivAt (fun y => tS P (y / γL)) ((ratio P (tq P (z / γL)) - 1) * (1 / γL)) z :=
    (hasDerivAt_tS_of_pos hS (div_pos hz hL)).comp z ((hasDerivAt_id z).div_const γL)
  have h2 : HasDerivAt (fun y => tS P (y / γH)) ((ratio P (tq P (z / γH)) - 1) * (1 / γH)) z :=
    (hasDerivAt_tS_of_pos hS (div_pos hz hH)).comp z ((hasDerivAt_id z).div_const γH)
  have h3 := (h1.const_mul (1 - α)).add (h2.const_mul α)
  refine h3.congr_deriv ?_
  simp only [foc76]
  ring

/-- Nosal and Rocheteau (2011), (7.6), p. 166: `S_inf` is a `DemandSmooth` with left derivative
`0` at `γ̄ c(q*)` (both quantities equal `q*` there). -/
theorem Sinf_demandSmooth (hS : P.Smooth) (hL : 0 < γL) (hLH : γL < γH) :
    DemandSmooth (Sinf P α γL γH) (γH * P.c P.qstar) where
  differentiableAt z hz _ := (hasDerivAt_Sinf hS hL (hL.trans hLH) hz).differentiableAt
  leftDeriv_nonpos := by
    have hH : 0 < γH := hL.trans hLH
    have hzb : 0 < γH * P.c P.qstar := mul_pos hH (zbar_pos P)
    refine ⟨foc76 P α γL γH (γH * P.c P.qstar), le_of_eq ?_,
      (hasDerivAt_Sinf hS hL hH hzb).hasDerivWithinAt⟩
    have hbH : P.c P.qstar ≤ γH * P.c P.qstar / γH := by rw [mul_div_cancel_left₀ _ hH.ne']
    have hbL : P.c P.qstar ≤ γH * P.c P.qstar / γL :=
      hbH.trans (div_le_div_of_nonneg_left hzb.le hL hLH.le)
    simp only [foc76, tq_of_le hbH, tq_of_le hbL, ratio_qstar hS, sub_self, mul_zero, add_zero]

/-- Nosal and Rocheteau (2011), (7.5)–(7.6), p. 166: if `ı̂ > 0` the informed buyer's problem
(7.5) has a unique solution `m ≥ 0`. -/
theorem informed_existsUnique (hβ : 0 < β) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    (hL : 0 < γL) (hLH : γL < γH) (hi : 0 < ihat β α γL γH) {φ : ℝ} (hφ : 0 < φ) :
    ∃! m, 0 ≤ m ∧ IsMaxOn (obj75 P β σ α γL γH φ) (Set.Ici 0) m := by
  obtain ⟨z, ⟨hz0, hz⟩, hu⟩ :=
    existsUnique_isMaxOn (σ := σ) (Sinf_demandShape (P := P) hα0 hα1 hL hLH) hσ hi
  refine ⟨z / φ, ⟨div_nonneg hz0 hφ.le, ?_⟩, ?_⟩
  · rw [obj75_isMaxOn_iff hβ hφ, mul_div_cancel₀ z hφ.ne']
    exact hz
  · rintro m ⟨hm0, hm⟩
    rw [obj75_isMaxOn_iff hβ hφ] at hm
    rw [← hu _ ⟨mul_nonneg hφ.le hm0, hm⟩, mul_div_cancel_left₀ m hφ.ne']

/-- Nosal and Rocheteau (2011), (7.6), p. 166: for `ı̂ > 0`, real balances `z > 0` solve the
informed money-demand problem iff the first-order condition (7.6) holds,
`ı̂/σ = (1 − α)/γ̲ (u'(q_H)/c'(q_H) − 1) + α/γ̄ (u'(q_L)/c'(q_L) − 1)`. -/
theorem informed_isMaxOn_iff_foc (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    (hL : 0 < γL) (hLH : γL < γH) (hi : 0 < ihat β α γL γH) {z : ℝ} (hz : 0 < z) :
    IsMaxOn (demandObj (Sinf P α γL γH) σ (ihat β α γL γH)) (Set.Ici 0) z ↔
      ihat β α γL γH / σ = foc76 P α γL γH z := by
  have hsh := Sinf_demandShape (P := P) hα0 hα1 hL hLH
  have hsm := Sinf_demandSmooth (α := α) hS hL hLH
  have hd := hasDerivAt_Sinf (α := α) hS hL (hL.trans hLH) hz
  constructor
  · intro hmax
    have hlt := lt_zbar_of_isMaxOn hsh hsm hσ hi hmax
    have := foc_of_isMaxOn hsm hmax hz hlt
    rw [hd.deriv] at this
    rw [← this]
    field_simp
  · intro hfoc
    have hfoc' : σ * foc76 P α γL γH z = ihat β α γL γH := by
      rw [← hfoc]
      field_simp
    rcases lt_or_ge z (γH * P.c P.qstar) with hlt | hge
    · exact isMaxOn_of_hasDerivAt hsh hσ hi hz hlt hd hfoc'
    · exfalso
      have hH : 0 < γH := hL.trans hLH
      have hbH : P.c P.qstar ≤ z / γH := (le_div_iff₀ hH).mpr (by linarith)
      have hbL : P.c P.qstar ≤ z / γL :=
        hbH.trans (div_le_div_of_nonneg_left hz.le hL hLH.le)
      simp only [foc76, tq_of_le hbH, tq_of_le hbL, ratio_qstar hS, sub_self, mul_zero,
        add_zero] at hfoc'
      linarith

/-- Nosal and Rocheteau (2011), (7.6), p. 166 (a gap: the book asserts uniqueness without proof):
for `ı̂ > 0` the first-order condition (7.6) has at most one positive root. -/
theorem foc76_unique (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    (hL : 0 < γL) (hLH : γL < γH) (hi : 0 < ihat β α γL γH) {z₁ z₂ : ℝ} (h₁ : 0 < z₁)
    (h₂ : 0 < z₂) (e₁ : ihat β α γL γH / σ = foc76 P α γL γH z₁)
    (e₂ : ihat β α γL γH / σ = foc76 P α γL γH z₂) : z₁ = z₂ :=
  isMaxOn_unique (Sinf_demandShape (P := P) hα0 hα1 hL hLH) hσ hi
    ((informed_isMaxOn_iff_foc hS hσ hα0 hα1 hL hLH hi h₁).mpr e₁)
    ((informed_isMaxOn_iff_foc hS hσ hα0 hα1 hL hLH hi h₂).mpr e₂) h₁.le h₂.le

/-- Nosal and Rocheteau (2011), (7.6), p. 166: for `ı̂ > 0` the first-order condition (7.6) has
exactly one positive root, and at it `0 < q_L < q*`. -/
theorem foc76_existsUnique (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    (hL : 0 < γL) (hLH : γL < γH) (hi : 0 < ihat β α γL γH) :
    ∃! z, 0 < z ∧ ihat β α γL γH / σ = foc76 P α γL γH z := by
  have hsh := Sinf_demandShape (P := P) hα0 hα1 hL hLH
  obtain ⟨z, hz, hmax⟩ := exists_isMaxOn (σ := σ) hsh hi
  have hz0 := pos_of_isMaxOn hsh hσ hmax hz.1
  exact ⟨z, ⟨hz0, (informed_isMaxOn_iff_foc hS hσ hα0 hα1 hL hLH hi hz0).mp hmax⟩,
    fun y hy => foc76_unique hS hσ hα0 hα1 hL hLH hi hy.1 hz0 hy.2
      ((informed_isMaxOn_iff_foc hS hσ hα0 hα1 hL hLH hi hz0).mp hmax)⟩

/-- Nosal and Rocheteau (2011), p. 166: at the Friedman rule `R̄ = β⁻¹` (`ı̂ = 0`) every solution
`m` of the informed buyer's problem (7.5) gives `q_L = q_H = q*`: the efficient quantity is
traded in both states. -/
theorem informed_friedman_rule (hβ : 0 < β) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    (hL : 0 < γL) (hLH : γL < γH) (hFR : Rbar α γL γH = β⁻¹) {φ m : ℝ} (hφ : 0 < φ)
    (hm0 : 0 ≤ m) (hm : IsMaxOn (obj75 P β σ α γL γH φ) (Set.Ici 0) m) :
    qLm P γH φ m = P.qstar ∧ qHm P γL φ m = P.qstar := by
  have hsh := Sinf_demandShape (P := P) hα0 hα1 hL hLH
  have hH : 0 < γH := hL.trans hLH
  rw [obj75_isMaxOn_iff hβ hφ, ihat_eq_zero_iff.mpr hFR] at hm
  have hmono : StrictMonoOn (Sinf P α γL γH) (Set.Icc 0 (γH * P.c P.qstar)) := by
    intro x hx y hy hxy
    have hcL : StrictMonoOn (tS P) (Set.Icc 0 (P.c P.qstar)) := tS_strictMonoOn
    have hxH : x / γH ∈ Set.Icc 0 (P.c P.qstar) :=
      ⟨div_nonneg hx.1 hH.le, (div_le_iff₀ hH).mpr (by linarith [hx.2])⟩
    have hyH : y / γH ∈ Set.Icc 0 (P.c P.qstar) :=
      ⟨div_nonneg hy.1 hH.le, (div_le_iff₀ hH).mpr (by linarith [hy.2])⟩
    have h1 := hcL hxH hyH (div_lt_div_of_pos_right hxy hH)
    have h2 : tS P (x / γL) ≤ tS P (y / γL) := by
      have hx' : x / γL ≤ y / γL := div_le_div_of_nonneg_right hxy.le hL.le
      rw [tS_eq_surplus, tS_eq_surplus]
      exact P.surplus_strictMonoOn.monotoneOn ⟨tq_nonneg _, tq_le_qstar (div_nonneg hx.1 hL.le)⟩
        ⟨tq_nonneg _, tq_le_qstar (div_nonneg hy.1 hL.le)⟩
        (tioli_qMonotone (P := P) (Set.mem_Ici.mpr (div_nonneg hx.1 hL.le))
          (Set.mem_Ici.mpr (div_nonneg hy.1 hL.le)) hx')
    simp only [Sinf]
    nlinarith
  rw [isMaxOn_zero_iff hsh hmono hσ (mul_nonneg hφ.le hm0)] at hm
  have hbH : P.c P.qstar ≤ φ * m / γH := (le_div_iff₀ hH).mpr (by linarith)
  have hbL : P.c P.qstar ≤ φ * m / γL :=
    hbH.trans (div_le_div_of_nonneg_left (mul_nonneg hφ.le hm0) hL hLH.le)
  exact ⟨tq_of_le hbH, tq_of_le hbL⟩

end NosalRocheteau.InformationInflation.Uninformed

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The separating offers of the signalling game

Nosal and Rocheteau (2011), Chapter 7, Section 7.2 "Bargaining under Asymmetric Information",
pp. 171–174, eqs. (7.12)–(7.20), Fig. 7.4.

A buyer who knows the value of money `φ ∈ {φ_L, φ_H}`, `0 < φ_L < φ_H`, holds `m ≥ 0`.

**L-type offer (7.12)–(7.14).** It is the complete-information take-it-or-leave-it offer of
Ch 4: `q_L = min(q*, c⁻¹(φ_L m))`, `d_L = min(c(q*)/φ_L, m)` (`qL`, `dL`, `qL_eq_min`,
`dL_eq_min`); it uniquely solves (7.12) (`offerL_isMaxOn`, `offerL_unique`) and gives
`U_L^b = u(q_L) − c(q_L)` (`UL`).

**H-type offer (7.15)–(7.19).** For `k ≤ 1` the function `u(q) − k c(q)` (`lhs717`) is
strictly increasing on `[0, q*]` (`lhs717_strictMonoOn`), and `hinv k` is its inverse there.
The H quantity is `q_H = hinv (φ_L/φ_H) (u(q_L) − c(q_L))` (`qHof`, `qH`), the root of (7.17)
`u(q_H) − (φ_L/φ_H) c(q_H) = u(q_L) − c(q_L)` in `[0, q_L]` (`lhs717_qHof`, `qHof_le`), and
it is the **smallest** nonnegative root (`qHof_le_of_root`). With `d_H = (u(q_H) − U_L^b)/φ_L`
(7.18) (`dH`, which equals `c(q_H)/φ_H`, `dH_eq`), the offer `(q_H, d_H)` is the unique solution
of (7.15)–(7.16) (`offerH_isMaxOn`, `offerH_unique`) and **both constraints bind** at every
solution (`offerH_binds`). The book's two steps: the complete-information H offer violates the
incentive constraint (7.16) when `m > 0` (`completeInfo_violates_ic`), and with (7.15) slack the
solution `d = 0` violates the seller's participation (`relaxed_violates_pc`). The H payoff is
(7.19) `U_H^b = U_L^b − (φ_H − φ_L) d_H = (φ_H/φ_L) U_L^b − ((φ_H − φ_L)/φ_L) u(q_H)`
(`UH_eq_719`, `UH_eq_of_ic_binds`), strictly decreasing in the quantity
(`payoff_strictAnti_of_ic_binds`).

**Separation (T7.8).** For `m > 0`: `0 < q_H < q_L`, `q_H` is the unique root of (7.17) in
`(0, q_L)` (`qH_mem_Ioo`, `qH_unique_root`), `c(q_H) = φ_H d_H < c(q_L) = φ_L d_L` and
`d_H < d_L ≤ m` (`c_qH_lt`, `dH_lt_dL`, `dL_le_m`). With `φ_H = φ_L`, `q_H = q_L` (`qHof_one`).

**Closed form (7.20).** For `u = 2√q`, `c = q`: `q_L = min(1, φ_L m)` and
`q_H = ((φ_H/φ_L)(1 − √(1 − (φ_L/φ_H)(2√q_L − q_L))))²` (`sqrtLinear_qL`, `sqrtLinear_qHof`,
`sqrtLinear_qH`), which reduces to `q_L` when `φ_H = φ_L` (`qH720_one`).
-/

namespace NosalRocheteau.InformationInflation.SeparatingOffer

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

/-! ### The left side of (7.17) and its inverse on `[0, q*]` -/

/-- Nosal and Rocheteau (2011), (7.17), p. 173: the left side `u(q) − k c(q)`, with
`k = φ_L/φ_H`. -/
noncomputable def lhs717 (P : DMPrefs) (k q : ℝ) : ℝ := P.u q - k * P.c q

variable {P : DMPrefs} {k : ℝ}

/-- Nosal and Rocheteau (2011), (7.17), p. 173: `u(0) − k c(0) = 0`. -/
theorem lhs717_zero : lhs717 P k 0 = 0 := by simp [lhs717, P.u_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), (7.17), p. 173: `u − k c = (u − c) + (1 − k) c`. -/
theorem lhs717_eq (q : ℝ) : lhs717 P k q = P.surplus q + (1 - k) * P.c q := by
  simp only [lhs717, DMPrefs.surplus]
  ring

/-- Nosal and Rocheteau (2011), p. 173: "for all `q_H ≤ q*`, the left side is increasing": for
`k ≤ 1`, `u − k c` is strictly increasing on `[0, q*]`. -/
theorem lhs717_strictMonoOn (hk : k ≤ 1) : StrictMonoOn (lhs717 P k) (Set.Icc 0 P.qstar) := by
  intro x hx y hy hxy
  rw [lhs717_eq, lhs717_eq]
  have h1 := P.surplus_strictMonoOn hx hy hxy
  have h2 : P.c x ≤ P.c y :=
    P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy.le
  have h3 : (1 - k) * P.c x ≤ (1 - k) * P.c y := mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), (7.17), p. 173: `u − k c` is continuous on `[0, ∞)`. -/
theorem lhs717_continuousOn : ContinuousOn (lhs717 P k) (Set.Ici 0) :=
  P.u_continuousOn.sub (continuousOn_const.mul P.c_continuousOn)

/-- Nosal and Rocheteau (2011), (7.17), p. 173: for `k ≤ 1`, `u(q) − c(q) ≤ u(q) − k c(q)` for
`q ≥ 0`. -/
theorem surplus_le_lhs717 (hk : k ≤ 1) {q : ℝ} (hq : 0 ≤ q) : P.surplus q ≤ lhs717 P k q := by
  rw [lhs717_eq]
  have := mul_nonneg (by linarith : 0 ≤ 1 - k) (P.c_nonneg hq)
  linarith

/-- Nosal and Rocheteau (2011), (7.17), p. 173: the inverse of `u − k c` on `[0, q*]`. -/
noncomputable def hinv (P : DMPrefs) (k y : ℝ) : ℝ :=
  Function.invFunOn (lhs717 P k) (Set.Icc 0 P.qstar) y

/-- Nosal and Rocheteau (2011), (7.17), p. 173: for `0 ≤ y ≤ u(q*) − k c(q*)`,
`hinv k y ∈ [0, q*]` solves `u(q) − k c(q) = y` (intermediate value theorem). -/
theorem hinv_spec {y : ℝ} (hy : y ∈ Set.Icc 0 (lhs717 P k P.qstar)) :
    hinv P k y ∈ Set.Icc 0 P.qstar ∧ lhs717 P k (hinv P k y) = y := by
  have hex : ∃ a ∈ Set.Icc 0 P.qstar, lhs717 P k a = y := by
    have := intermediate_value_Icc P.qstar_pos.le
      (lhs717_continuousOn.mono Set.Icc_subset_Ici_self) (f := lhs717 P k)
    rw [lhs717_zero] at this
    exact this hy
  exact Function.invFunOn_pos hex

/-- Nosal and Rocheteau (2011), (7.17), p. 173: `hinv k` inverts `u − k c` on `[0, q*]`. -/
theorem hinv_lhs717 (hk : k ≤ 1) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) :
    hinv P k (lhs717 P k q) = q :=
  (lhs717_strictMonoOn hk).injOn.leftInvOn_invFunOn hq

/-- Nosal and Rocheteau (2011), (7.17), p. 173: a root in `[0, q*]` of `u − k c = y` is
`hinv k y`. -/
theorem eq_hinv (hk : k ≤ 1) {q y : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) (h : lhs717 P k q = y) :
    q = hinv P k y := by
  rw [← h, hinv_lhs717 hk hq]

/-! ### The H quantity as a function of `q_L` -/

/-- Nosal and Rocheteau (2011), (7.17), p. 173, and (7.22), p. 175: the H quantity as a function
of `k = φ_L/φ_H = γ̲/γ̄` and the L quantity, the root in `[0, q*]` of
`u(q_H) − k c(q_H) = u(q_L) − c(q_L)`. -/
noncomputable def qHof (P : DMPrefs) (k qL : ℝ) : ℝ := hinv P k (P.surplus qL)

/-- Nosal and Rocheteau (2011), (7.17), p. 173: for `q_L ∈ [0, q*]`, the right side
`u(q_L) − c(q_L)` lies in the range `[0, u(q*) − k c(q*)]` of the left side (`k ≤ 1`). -/
theorem surplus_mem_range (hk : k ≤ 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) :
    P.surplus qL ∈ Set.Icc 0 (lhs717 P k P.qstar) := by
  refine ⟨?_, ?_⟩
  · rcases hqL.1.lt_or_eq with h | h
    · exact (P.surplus_pos h (hqL.2.trans_lt P.qstar_lt_qbar)).le
    · rw [← h, P.surplus_zero]
  · exact (P.qstar_isMaxOn (Set.mem_Ici.mpr hqL.1)).trans (surplus_le_lhs717 hk P.qstar_pos.le)

/-- Nosal and Rocheteau (2011), (7.17), p. 173: `q_H ∈ [0, q*]` and it solves (7.17). -/
theorem qHof_spec (hk : k ≤ 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) :
    qHof P k qL ∈ Set.Icc 0 P.qstar ∧ lhs717 P k (qHof P k qL) = P.surplus qL :=
  hinv_spec (surplus_mem_range hk hqL)

/-- Nosal and Rocheteau (2011), (7.17), p. 173: (7.17) holds at `q_H`,
`u(q_H) − k c(q_H) = u(q_L) − c(q_L)`. -/
theorem lhs717_qHof (hk : k ≤ 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) :
    P.u (qHof P k qL) - k * P.c (qHof P k qL) = P.u qL - P.c qL :=
  (qHof_spec hk hqL).2

/-- Nosal and Rocheteau (2011), p. 173: `0 ≤ q_H`. -/
theorem qHof_nonneg (hk : k ≤ 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) : 0 ≤ qHof P k qL :=
  (qHof_spec hk hqL).1.1

/-- Nosal and Rocheteau (2011), p. 173: `q_H ≤ q_L`. -/
theorem qHof_le (hk : k ≤ 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) : qHof P k qL ≤ qL := by
  have hs := qHof_spec hk hqL
  by_contra hlt
  have := lhs717_strictMonoOn hk hqL hs.1 (not_le.mp hlt)
  rw [hs.2] at this
  exact absurd (surplus_le_lhs717 hk hqL.1) (not_le.mpr this)

/-- Nosal and Rocheteau (2011), p. 173: if `q_L > 0` and `k < 1`, then `0 < q_H < q_L`: the left
side of (7.17) is below the right at `0` and above it at `q_L`. -/
theorem qHof_mem_Ioo (hk : k < 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) (hq0 : 0 < qL) :
    qHof P k qL ∈ Set.Ioo 0 qL := by
  have hs := qHof_spec hk.le hqL
  refine ⟨?_, lt_of_le_of_ne (qHof_le hk.le hqL) ?_⟩
  · rcases hs.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 := hs.2
      rw [← h, lhs717_zero] at h2
      exact absurd h2.symm (P.surplus_pos hq0 (hqL.2.trans_lt P.qstar_lt_qbar)).ne'
  · intro heq
    have h2 := hs.2
    rw [heq, lhs717_eq] at h2
    have : 0 < (1 - k) * P.c qL := mul_pos (by linarith) (P.c_pos hq0)
    linarith

/-- Nosal and Rocheteau (2011), p. 173: `q_H` is the only root of (7.17) in `[0, q*]` (in
particular in `[0, q_L]`). -/
theorem qHof_unique (hk : k ≤ 1) {qL q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar)
    (h : P.u q - k * P.c q = P.u qL - P.c qL) : q = qHof P k qL :=
  eq_hinv hk hq h

/-- Nosal and Rocheteau (2011), p. 173: "the solution corresponds to the lowest `q_H` that solves
(7.17)": every nonnegative root of (7.17) is at least `q_H`. -/
theorem qHof_le_of_root (hk : k ≤ 1) {qL q : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) (hq : 0 ≤ q)
    (h : P.u q - k * P.c q = P.u qL - P.c qL) : qHof P k qL ≤ q := by
  have hs := qHof_spec hk hqL
  by_contra hlt
  have hq' : q ∈ Set.Icc 0 P.qstar := ⟨hq, (not_le.mp hlt).le.trans hs.1.2⟩
  have := lhs717_strictMonoOn hk hq' hs.1 (not_le.mp hlt)
  have h2 : lhs717 P k q = P.surplus qL := h
  rw [h2, hs.2] at this
  exact lt_irrefl _ this

/-- Nosal and Rocheteau (2011), p. 174: with `φ_H = φ_L` (`k = 1`), `q_H = q_L`. -/
theorem qHof_one {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) : qHof P 1 qL = qL :=
  (qHof_unique le_rfl hqL (by ring)).symm

/-! ### The L-type offer (7.12)–(7.14) -/

/-- Nosal and Rocheteau (2011), (7.13), p. 171: the L-type quantity
`q_L = min(q*, c⁻¹(φ_L m))`. -/
noncomputable def qL (P : DMPrefs) (φL m : ℝ) : ℝ := tq P (φL * m)

/-- Nosal and Rocheteau (2011), (7.14), p. 171: the L-type payment `d_L = c(q_L)/φ_L`. -/
noncomputable def dL (P : DMPrefs) (φL m : ℝ) : ℝ := P.c (qL P φL m) / φL

/-- Nosal and Rocheteau (2011), (7.12) and (7.16), p. 171: the L-type buyer's payoff
`U_L^b = u(q_L) − c(q_L)`. -/
noncomputable def UL (P : DMPrefs) (φL m : ℝ) : ℝ := P.u (qL P φL m) - P.c (qL P φL m)

/-- Nosal and Rocheteau (2011), (7.12), p. 171: the offers `(q, d)` with `q ≥ 0`, `0 ≤ d ≤ m`
acceptable to a seller who values money at `φ`: `−c(q) + φ d ≥ 0`. -/
def Accept (P : DMPrefs) (φ m : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ m ∧ P.c p.1 ≤ φ * p.2}

variable {φL φH m : ℝ}

/-- Nosal and Rocheteau (2011), (7.13), p. 171: `q_L = min(q*, c⁻¹(φ_L m))`. -/
theorem qL_eq_min (hφL : 0 ≤ φL) (hm : 0 ≤ m) : qL P φL m = min P.qstar (P.cinv (φL * m)) :=
  tq_eq_min (mul_nonneg hφL hm)

/-- Nosal and Rocheteau (2011), (7.13), p. 171: `q_L ∈ [0, q*]`. -/
theorem qL_mem (hφL : 0 ≤ φL) (hm : 0 ≤ m) : qL P φL m ∈ Set.Icc 0 P.qstar :=
  ⟨tq_nonneg _, tq_le_qstar (mul_nonneg hφL hm)⟩

/-- Nosal and Rocheteau (2011), (7.13), p. 171: `q_L > 0` when `φ_L, m > 0`. -/
theorem qL_pos (hφL : 0 < φL) (hm : 0 < m) : 0 < qL P φL m := by
  rw [qL_eq_min hφL.le hm.le]
  exact lt_min P.qstar_pos (P.cinv_pos (mul_pos hφL hm))

/-- Nosal and Rocheteau (2011), (7.14), p. 171: `d_L = min(c(q*)/φ_L, m)`. -/
theorem dL_eq_min (hφL : 0 < φL) (hm : 0 ≤ m) : dL P φL m = min (P.c P.qstar / φL) m := by
  unfold dL qL
  by_cases h : P.c P.qstar ≤ φL * m
  · rw [tq_of_le h, min_eq_left]
    rwa [div_le_iff₀ hφL, mul_comm]
  · have hlt := not_le.mp h
    rw [tq_of_lt hlt, P.c_cinv (mul_nonneg hφL.le hm), min_eq_right, mul_div_cancel_left₀ _
      hφL.ne']
    rw [le_div_iff₀ hφL, mul_comm]
    exact hlt.le

/-- Nosal and Rocheteau (2011), (7.14), p. 171: `d_L ≤ m`. -/
theorem dL_le_m (hφL : 0 < φL) (hm : 0 ≤ m) : dL P φL m ≤ m := by
  rw [dL_eq_min hφL hm]
  exact min_le_right _ _

/-- Nosal and Rocheteau (2011), (7.12)–(7.14), p. 171: the L-type offer `(q_L, d_L)` solves
(7.12), `max u(q) − φ_L d` over offers acceptable to a seller who knows that `φ = φ_L`. -/
theorem offerL_isMaxOn (hφL : 0 < φL) (hm : 0 ≤ m) :
    (qL P φL m, dL P φL m) ∈ Accept P φL m ∧
      IsMaxOn (fun p : ℝ × ℝ => P.u p.1 - φL * p.2) (Accept P φL m) (qL P φL m, dL P φL m) := by
  have hz : 0 ≤ φL * m := mul_nonneg hφL.le hm
  obtain ⟨_, hmax⟩ := tioli_isMaxOn (P := P) hz
  refine ⟨⟨tq_nonneg _, div_nonneg (P.c_nonneg (tq_nonneg _)) hφL.le, dL_le_m hφL hm, ?_⟩, ?_⟩
  · simp only [dL, qL]
    rw [mul_div_cancel₀ _ hφL.ne']
  · rintro ⟨q, d⟩ ⟨hq, _, hdm, hc⟩
    have := hmax (show Feasible (P := P) (φL * m) (q, φL * d) from
      ⟨hq, hc, mul_le_mul_of_nonneg_left hdm hφL.le⟩)
    simp only [Set.mem_ofPred_eq] at this ⊢
    simp only [dL, qL]
    rw [mul_div_cancel₀ _ hφL.ne']
    exact this

/-- Nosal and Rocheteau (2011), (7.12)–(7.14), p. 171: the solution of (7.12) is unique, and the
seller's participation binds, `φ_L d_L = c(q_L)`. -/
theorem offerL_unique (hφL : 0 < φL) (hm : 0 ≤ m) {p : ℝ × ℝ} (hp : p ∈ Accept P φL m)
    (hmax : P.u (qL P φL m) - φL * dL P φL m ≤ P.u p.1 - φL * p.2) :
    p = (qL P φL m, dL P φL m) := by
  obtain ⟨hq, hd, hdm, hc⟩ := hp
  have hz : 0 ≤ φL * m := mul_nonneg hφL.le hm
  have hφd : φL * dL P φL m = P.c (tq P (φL * m)) := by
    simp only [dL, qL]
    rw [mul_div_cancel₀ _ hφL.ne']
  have := tioli_unique (P := P) hz (p := (p.1, φL * p.2))
    ⟨hq, hc, mul_le_mul_of_nonneg_left hdm hφL.le⟩ (by
      simp only [qL] at hmax hφd
      rw [hφd] at hmax
      exact hmax)
  simp only [Prod.mk.injEq] at this
  ext
  · exact this.1
  · simp only [dL, qL]
    rw [← this.2, mul_div_cancel_left₀ _ hφL.ne']

/-- Nosal and Rocheteau (2011), p. 171: `U_L^b = u(q_L) − φ_L d_L ≥ 0`. -/
theorem UL_eq (hφL : 0 < φL) : UL P φL m = P.u (qL P φL m) - φL * dL P φL m := by
  simp only [UL, dL]
  rw [mul_div_cancel₀ _ hφL.ne']

/-- Nosal and Rocheteau (2011), p. 171: `U_L^b ≥ 0`. -/
theorem UL_nonneg (hφL : 0 ≤ φL) (hm : 0 ≤ m) : 0 ≤ UL P φL m :=
  (tioli P).Sb_nonneg (mul_nonneg hφL hm)

/-- Nosal and Rocheteau (2011), p. 173: `U_L^b > 0` when `φ_L, m > 0`. -/
theorem UL_pos (hφL : 0 < φL) (hm : 0 < m) : 0 < UL P φL m :=
  P.surplus_pos (qL_pos hφL hm) ((qL_mem hφL.le hm.le).2.trans_lt P.qstar_lt_qbar)

/-! ### The H-type offer (7.15)–(7.19) -/

/-- Nosal and Rocheteau (2011), (7.17), p. 173: the H-type quantity, the smallest root of
`u(q_H) − (φ_L/φ_H) c(q_H) = u(q_L) − c(q_L)`. -/
noncomputable def qH (P : DMPrefs) (φL φH m : ℝ) : ℝ := qHof P (φL / φH) (qL P φL m)

/-- Nosal and Rocheteau (2011), (7.18), p. 173: the H-type payment `d_H = (u(q_H) − U_L^b)/φ_L`. -/
noncomputable def dH (P : DMPrefs) (φL φH m : ℝ) : ℝ := (P.u (qH P φL φH m) - UL P φL m) / φL

/-- Nosal and Rocheteau (2011), (7.15)–(7.16), p. 171: the feasible set of the H-type problem:
offers with `q ≥ 0`, `0 ≤ d ≤ m`, accepted by a seller who knows `φ = φ_H` (7.15), and not
preferred by the L type to his own offer (7.16), `u(q) − φ_L d ≤ U_L^b`. -/
def HSet (P : DMPrefs) (φL φH m : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ Accept P φH m ∧ P.u p.1 - φL * p.2 ≤ UL P φL m}

/-- Nosal and Rocheteau (2011), standing assumption of §7.2, p. 167: `k = φ_L/φ_H ≤ 1`. -/
theorem ratio_le_one (hφL : 0 < φL) (hLH : φL ≤ φH) : φL / φH ≤ 1 :=
  (div_le_one (hφL.trans_le hLH)).mpr hLH

/-- Nosal and Rocheteau (2011), (7.17), p. 173: (7.17) at the H offer,
`u(q_H) − (φ_L/φ_H) c(q_H) = U_L^b`. -/
theorem qH_717 (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    P.u (qH P φL φH m) - φL / φH * P.c (qH P φL φH m) = UL P φL m :=
  lhs717_qHof (ratio_le_one hφL hLH) (qL_mem hφL.le hm)

/-- Nosal and Rocheteau (2011), (7.17)–(7.18), p. 173: `d_H = c(q_H)/φ_H`, i.e. the seller's
participation constraint (7.15) binds. -/
theorem dH_eq (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    dH P φL φH m = P.c (qH P φL φH m) / φH := by
  have h := qH_717 (P := P) hφL hLH hm
  have hH : 0 < φH := hφL.trans_le hLH
  unfold dH
  rw [← h]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (7.16), p. 173: the incentive constraint binds at the H offer,
`u(q_H) − φ_L d_H = U_L^b`. -/
theorem ic_binds (hφL : 0 < φL) : P.u (qH P φL φH m) - φL * dH P φL φH m = UL P φL m := by
  unfold dH
  rw [mul_div_cancel₀ _ hφL.ne']
  ring

/-- Nosal and Rocheteau (2011), (7.15), p. 173: the participation constraint binds at the H
offer, `c(q_H) = φ_H d_H`. -/
theorem pc_binds (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    P.c (qH P φL φH m) = φH * dH P φL φH m := by
  rw [dH_eq hφL hLH hm, mul_div_cancel₀ _ (hφL.trans_le hLH).ne']

/-- Nosal and Rocheteau (2011), p. 173: `q_H ∈ [0, q_L]`. -/
theorem qH_mem (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    qH P φL φH m ∈ Set.Icc 0 (qL P φL m) :=
  ⟨qHof_nonneg (ratio_le_one hφL hLH) (qL_mem hφL.le hm),
    qHof_le (ratio_le_one hφL hLH) (qL_mem hφL.le hm)⟩

/-- Nosal and Rocheteau (2011), p. 173: `d_H ≤ d_L`. -/
theorem dH_le_dL (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) : dH P φL φH m ≤ dL P φL m := by
  have hH : 0 < φH := hφL.trans_le hLH
  have hq := qH_mem (P := P) hφL hLH hm
  have hc : P.c (qH P φL φH m) ≤ P.c (qL P φL m) :=
    P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq.1) (Set.mem_Ici.mpr (hq.1.trans hq.2)) hq.2
  rw [dH_eq hφL hLH hm, dL]
  calc P.c (qH P φL φH m) / φH ≤ P.c (qL P φL m) / φH := div_le_div_of_nonneg_right hc hH.le
    _ ≤ P.c (qL P φL m) / φL :=
      div_le_div_of_nonneg_left (P.c_nonneg (hq.1.trans hq.2)) hφL hLH

/-- Nosal and Rocheteau (2011), (7.15)–(7.16), p. 173: the offer `(q_H, d_H)` is feasible for the
H-type problem. -/
theorem offerH_mem (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    (qH P φL φH m, dH P φL φH m) ∈ HSet P φL φH m := by
  have hH : 0 < φH := hφL.trans_le hLH
  refine ⟨⟨(qH_mem hφL hLH hm).1, ?_, (dH_le_dL hφL hLH hm).trans (dL_le_m hφL hm), ?_⟩, ?_⟩
  · rw [dH_eq hφL hLH hm]
    exact div_nonneg (P.c_nonneg (qH_mem hφL hLH hm).1) hH.le
  · exact (pc_binds hφL hLH hm).le
  · exact (ic_binds hφL).le

/-- Nosal and Rocheteau (2011), (7.19), p. 173 (T7.9): when the incentive constraint binds,
`u(q) − φ_L d = U_L^b`, the H payoff is
`u(q) − φ_H d = (φ_H/φ_L) U_L^b − ((φ_H − φ_L)/φ_L) u(q)`. -/
theorem UH_eq_of_ic_binds (hφL : 0 < φL) {q d : ℝ} (h : P.u q - φL * d = UL P φL m) :
    P.u q - φH * d = φH / φL * UL P φL m - (φH - φL) / φL * P.u q := by
  rw [← h]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 173: "which is decreasing in `q_H`": along the binding
incentive constraint, the H payoff is strictly decreasing in the quantity. -/
theorem payoff_strictAnti_of_ic_binds (hφL : 0 < φL) (hLH : φL < φH) :
    StrictAntiOn (fun q => φH / φL * UL P φL m - (φH - φL) / φL * P.u q) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hu := P.u_strictMonoOn hx hy hxy
  have hpos : 0 < (φH - φL) / φL := div_pos (by linarith) hφL
  simp only
  nlinarith

/-- Nosal and Rocheteau (2011), (7.19), p. 173: `U_H^b = u(q_H) − φ_H d_H = U_L^b − (φ_H − φ_L) d_H
= (φ_H/φ_L) U_L^b − ((φ_H − φ_L)/φ_L) u(q_H)`. -/
theorem UH_eq_719 (hφL : 0 < φL) :
    P.u (qH P φL φH m) - φH * dH P φL φH m = UL P φL m - (φH - φL) * dH P φL φH m ∧
      P.u (qH P φL φH m) - φH * dH P φL φH m =
        φH / φL * UL P φL m - (φH - φL) / φL * P.u (qH P φL φH m) := by
  have h := ic_binds (P := P) (φH := φH) (m := m) hφL
  refine ⟨by linarith, UH_eq_of_ic_binds hφL h⟩

/-- Nosal and Rocheteau (2011), (7.15)–(7.19), pp. 171–173 (T7.7): the offer `(q_H, d_H)` solves
the H-type problem (7.15)–(7.16). -/
theorem offerH_isMaxOn (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    IsMaxOn (fun p : ℝ × ℝ => P.u p.1 - φH * p.2) (HSet P φL φH m)
      (qH P φL φH m, dH P φL φH m) := by
  have hqs := qH_mem (P := P) hφL hLH hm
  have hqL := qL_mem (P := P) hφL.le hm
  have hval : P.u (qH P φL φH m) - φH * dH P φL φH m = P.surplus (qH P φL φH m) := by
    rw [← pc_binds hφL hLH hm]
    rfl
  rintro ⟨q, d⟩ ⟨⟨hq, _, _, hc⟩, hic⟩
  simp only [Set.mem_ofPred_eq] at hc hic ⊢
  rw [hval]
  rcases le_or_gt (qH P φL φH m) q with hge | hlt
  · have hu : P.u (qH P φL φH m) ≤ P.u q :=
      P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hqs.1) (Set.mem_Ici.mpr hq) hge
    have h1 : P.u q - φH * d ≤ φH / φL * UL P φL m - (φH - φL) / φL * P.u q := by
      have he : P.u q - φH * d = φH / φL * (P.u q - φL * d) - (φH - φL) / φL * P.u q := by
        field_simp
        ring
      rw [he]
      have := mul_le_mul_of_nonneg_left hic (div_nonneg (hφL.le.trans hLH) hφL.le)
      linarith
    have h2 := (UH_eq_719 (P := P) (φH := φH) (m := m) hφL).2
    rw [hval] at h2
    have h3 : (φH - φL) / φL * P.u (qH P φL φH m) ≤ (φH - φL) / φL * P.u q :=
      mul_le_mul_of_nonneg_left hu (div_nonneg (by linarith) hφL.le)
    linarith
  · have hle : P.u q - φH * d ≤ P.surplus q := by
      unfold DMPrefs.surplus
      linarith
    exact hle.trans (P.surplus_strictMonoOn.monotoneOn ⟨hq, hlt.le.trans (hqs.2.trans hqL.2)⟩
      ⟨hqs.1, hqs.2.trans hqL.2⟩ hlt.le)

/-- Nosal and Rocheteau (2011), (7.15)–(7.19), pp. 171–173 (T7.7): the solution of the H-type
problem is unique. -/
theorem offerH_unique (hφL : 0 < φL) (hLH : φL < φH) (hm : 0 ≤ m) {p : ℝ × ℝ}
    (hp : p ∈ HSet P φL φH m)
    (hmax : P.u (qH P φL φH m) - φH * dH P φL φH m ≤ P.u p.1 - φH * p.2) :
    p = (qH P φL φH m, dH P φL φH m) := by
  have hqs := qH_mem (P := P) hφL hLH.le hm
  have hqL := qL_mem (P := P) hφL.le hm
  have hval : P.u (qH P φL φH m) - φH * dH P φL φH m = P.surplus (qH P φL φH m) := by
    rw [← pc_binds hφL hLH.le hm]
    rfl
  obtain ⟨q, d⟩ := p
  obtain ⟨⟨hq, _, _, hc⟩, hic⟩ := hp
  simp only at hc hic hmax ⊢
  rw [hval] at hmax
  rcases le_or_gt (qH P φL φH m) q with hge | hlt
  · have hpos : 0 < (φH - φL) / φL := div_pos (by linarith) hφL
    have he : P.u q - φH * d = φH / φL * (P.u q - φL * d) - (φH - φL) / φL * P.u q := by
      field_simp
      ring
    have h2 := (UH_eq_719 (P := P) (φH := φH) (m := m) hφL).2
    rw [hval] at h2
    have hk0 : 0 < φH / φL := div_pos (hφL.trans hLH) hφL
    have hic' := mul_le_mul_of_nonneg_left hic hk0.le
    have hu : P.u q ≤ P.u (qH P φL φH m) := by nlinarith
    have hqe : q = qH P φL φH m := by
      by_contra hne
      have := P.u_strictMonoOn (Set.mem_Ici.mpr hqs.1) (Set.mem_Ici.mpr hq)
        (lt_of_le_of_ne hge (Ne.symm hne))
      linarith
    subst hqe
    have hb : P.u (qH P φL φH m) - φL * d = UL P φL m := by nlinarith
    have := ic_binds (P := P) (φH := φH) (m := m) hφL
    have hd : d = dH P φL φH m := by
      have h3 : φL * d = φL * dH P φL φH m := by linarith
      exact mul_left_cancel₀ hφL.ne' h3
    rw [hd]
  · exfalso
    have hle : P.u q - φH * d ≤ P.surplus q := by
      unfold DMPrefs.surplus
      linarith
    have := P.surplus_strictMonoOn ⟨hq, hlt.le.trans (hqs.2.trans hqL.2)⟩
      ⟨hqs.1, hqs.2.trans hqL.2⟩ hlt
    linarith

/-- Nosal and Rocheteau (2011), p. 172–173 (T7.7): "the solution to (7.15)–(7.16) has both
constraints binding": at every solution, `c(q) = φ_H d` and `u(q) − φ_L d = U_L^b`. -/
theorem offerH_binds (hφL : 0 < φL) (hLH : φL < φH) (hm : 0 ≤ m) {p : ℝ × ℝ}
    (hp : p ∈ HSet P φL φH m) (hmax : IsMaxOn (fun p : ℝ × ℝ => P.u p.1 - φH * p.2)
      (HSet P φL φH m) p) :
    P.c p.1 = φH * p.2 ∧ P.u p.1 - φL * p.2 = UL P φL m := by
  have := offerH_unique hφL hLH hm hp (hmax (offerH_mem hφL hLH.le hm))
  rw [this]
  exact ⟨pc_binds hφL hLH.le hm, ic_binds hφL⟩

/-- Nosal and Rocheteau (2011), p. 172 (first step of the binding argument): for `m > 0` the
complete-information H offer `(q, c(q)/φ_H)`, `q = min(q*, c⁻¹(φ_H m))`, violates the incentive
constraint (7.16): the L type strictly prefers it to his own offer. -/
theorem completeInfo_violates_ic (hφL : 0 < φL) (hLH : φL < φH) (hm : 0 < m) :
    UL P φL m < P.u (tq P (φH * m)) - φL * (P.c (tq P (φH * m)) / φH) := by
  have hH : 0 < φH := hφL.trans hLH
  have hq0 : 0 < tq P (φH * m) := by
    rw [tq_eq_min (mul_pos hH hm).le]
    exact lt_min P.qstar_pos (P.cinv_pos (mul_pos hH hm))
  have hS : UL P φL m ≤ P.surplus (tq P (φH * m)) := by
    have hmono := tioli_qMonotone (P := P) (Set.mem_Ici.mpr (mul_pos hφL hm).le)
      (Set.mem_Ici.mpr (mul_pos hH hm).le) (mul_le_mul_of_nonneg_right hLH.le hm.le)
    exact P.surplus_strictMonoOn.monotoneOn ⟨tq_nonneg _, tq_le_qstar (mul_pos hφL hm).le⟩
      ⟨tq_nonneg _, tq_le_qstar (mul_pos hH hm).le⟩ hmono
  have hc := P.c_pos hq0
  have he : P.u (tq P (φH * m)) - φL * (P.c (tq P (φH * m)) / φH) =
      P.surplus (tq P (φH * m)) + (φH - φL) * (P.c (tq P (φH * m)) / φH) := by
    unfold DMPrefs.surplus
    field_simp
    ring
  rw [he]
  have : 0 < (φH - φL) * (P.c (tq P (φH * m)) / φH) := mul_pos (by linarith) (div_pos hc hH)
  linarith

/-- Nosal and Rocheteau (2011), p. 173 (second step of the binding argument): with the seller's
participation dropped, the H type's best offer pays `d = 0` and gets `U_L^b`; if `U_L^b > 0`
such an offer has `q > 0` and violates the participation constraint `c(q) ≤ φ_H d`. -/
theorem relaxed_violates_pc (hφL : 0 < φL) (hm : 0 < m) {q : ℝ} (hq : 0 ≤ q)
    (h : P.u q - φL * 0 = UL P φL m) : ¬ P.c q ≤ φH * 0 := by
  have hU := UL_pos (P := P) hφL hm
  have hq0 : 0 < q := by
    rcases hq.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', P.u_zero] at h
      linarith
  rw [mul_zero, not_le]
  exact P.c_pos hq0

/-! ### Separation: `q_H < q_L` and `d_H < d_L ≤ m` (T7.8) -/

/-- Nosal and Rocheteau (2011), p. 173 (T7.8): for `m > 0` and `φ_L < φ_H`, `q_H ∈ (0, q_L)`. -/
theorem qH_mem_Ioo (hφL : 0 < φL) (hLH : φL < φH) (hm : 0 < m) :
    qH P φL φH m ∈ Set.Ioo 0 (qL P φL m) :=
  qHof_mem_Ioo ((div_lt_one (hφL.trans hLH)).mpr hLH) (qL_mem hφL.le hm.le) (qL_pos hφL hm)

/-- Nosal and Rocheteau (2011), p. 173 (T7.8): "(7.17) determines a unique `q_H` in the interval
`(0, q_L)`". -/
theorem qH_unique_root (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) {q : ℝ}
    (hq : q ∈ Set.Icc 0 (qL P φL m)) (h : P.u q - φL / φH * P.c q = UL P φL m) :
    q = qH P φL φH m :=
  qHof_unique (ratio_le_one hφL hLH) ⟨hq.1, hq.2.trans (qL_mem hφL.le hm).2⟩ h

/-- Nosal and Rocheteau (2011), p. 173: `q_H` is the smallest nonnegative root of (7.17). -/
theorem qH_le_of_root (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) {q : ℝ} (hq : 0 ≤ q)
    (h : P.u q - φL / φH * P.c q = UL P φL m) : qH P φL φH m ≤ q :=
  qHof_le_of_root (ratio_le_one hφL hLH) (qL_mem hφL.le hm) hq h

/-- Nosal and Rocheteau (2011), p. 173 (T7.8): `c(q_H) = φ_H d_H < c(q_L) = φ_L d_L`. -/
theorem c_qH_lt (hφL : 0 < φL) (hLH : φL < φH) (hm : 0 < m) :
    P.c (qH P φL φH m) = φH * dH P φL φH m ∧ φH * dH P φL φH m < φL * dL P φL m ∧
      φL * dL P φL m = P.c (qL P φL m) := by
  have hI := qH_mem_Ioo (P := P) hφL hLH hm
  have hc := P.c_strictMonoOn (Set.mem_Ici.mpr hI.1.le) (Set.mem_Ici.mpr (hI.1.trans hI.2).le)
    hI.2
  have h1 := pc_binds (P := P) hφL hLH.le hm.le
  have h2 : φL * dL P φL m = P.c (qL P φL m) := by
    rw [dL, mul_div_cancel₀ _ hφL.ne']
  exact ⟨h1, by rw [← h1, h2]; exact hc, h2⟩

/-- Nosal and Rocheteau (2011), pp. 173–174 (T7.8): `d_H < d_L ≤ m`: the H type spends less
money (lower velocity in the H state). -/
theorem dH_lt_dL (hφL : 0 < φL) (hLH : φL < φH) (hm : 0 < m) :
    dH P φL φH m < dL P φL m ∧ dL P φL m ≤ m := by
  obtain ⟨_, h2, h3⟩ := c_qH_lt (P := P) hφL hLH hm
  refine ⟨?_, dL_le_m hφL hm.le⟩
  have hd0 : 0 ≤ dH P φL φH m := ((offerH_mem (P := P) hφL hLH.le hm.le).1.2.1)
  have : φL * dH P φL φH m < φL * dL P φL m :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hLH.le hd0) h2
  exact lt_of_mul_lt_mul_left this hφL.le

/-! ### The closed form (7.20) for `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), (7.20), p. 174: the closed form
`q_H = ((φ_H/φ_L)(1 − √(1 − (φ_L/φ_H)(2√q_L − q_L))))²`. -/
noncomputable def qH720 (φL φH qL : ℝ) : ℝ :=
  (φH / φL * (1 - Real.sqrt (1 - φL / φH * (2 * Real.sqrt qL - qL)))) ^ 2

/-- Nosal and Rocheteau (2011), p. 174: for `u = 2√q`, `c = q`, `q_L = min(1, φ_L m)`. -/
theorem sqrtLinear_qL (hφL : 0 ≤ φL) (hm : 0 ≤ m) :
    qL Examples.sqrtLinear φL m = min 1 (φL * m) := by
  rw [qL_eq_min hφL hm, Examples.sqrtLinear_qstar]
  congr 1
  have := Examples.sqrtLinear.cinv_c (mul_nonneg hφL hm)
  exact this

/-- Nosal and Rocheteau (2011), (7.20), p. 174 (T7.10): for `u = 2√q`, `c = q`, `0 < φ_L ≤ φ_H`
and `q_L ∈ [0, 1]`, the H quantity is the closed form (7.20); it is the smallest root of
`(φ_L/φ_H) q_H − 2√q_H + 2√q_L − q_L = 0`. -/
theorem sqrtLinear_qHof (hφL : 0 < φL) (hLH : φL ≤ φH) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 1) :
    qHof Examples.sqrtLinear (φL / φH) qL = qH720 φL φH qL := by
  have hH : 0 < φH := hφL.trans_le hLH
  set k := φL / φH with hk_def
  have hk0 : 0 < k := div_pos hφL hH
  have hk1 : k ≤ 1 := ratio_le_one hφL hLH
  set s := Real.sqrt qL with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    rw [hs_def, Real.sqrt_le_left zero_le_one]
    simpa using hqL.2
  have hss : s ^ 2 = qL := Real.sq_sqrt hqL.1
  set A := 2 * s - qL with hA
  have hA0 : 0 ≤ A := by nlinarith
  have hA1 : A ≤ 1 := by nlinarith
  have hkA : 0 ≤ 1 - k * A := by nlinarith
  set r := Real.sqrt (1 - k * A) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = 1 - k * A := Real.sq_sqrt hkA
  have hr1 : r ≤ 1 := by nlinarith
  have hrs : 1 - k * s ≤ r := by
    rw [hr, Real.le_sqrt (by nlinarith) hkA]
    have h1 : k * k * s ^ 2 ≤ k * s ^ 2 := by
      have := mul_le_mul_of_nonneg_left hk1 (mul_nonneg hk0.le (sq_nonneg s))
      nlinarith
    have h2 : A = 2 * s - s ^ 2 := by rw [hA, hss]
    rw [h2]
    nlinarith
  set x := (1 - r) / k with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hk0.le
  have hxs : x ≤ s := by
    rw [hx, div_le_iff₀ hk0]
    nlinarith
  have hq : qH720 φL φH qL = x ^ 2 := by
    have hinvk : φH / φL = 1 / k := by
      rw [hk_def]
      field_simp
    simp only [qH720, hx]
    rw [← hk_def, ← hs_def, ← hA, ← hr, hinvk]
    ring
  rw [hq]
  have hsq : Real.sqrt (x ^ 2) = x := Real.sqrt_sq hx0
  have hmem : x ^ 2 ∈ Set.Icc 0 Examples.sqrtLinear.qstar := by
    rw [Examples.sqrtLinear_qstar]
    exact ⟨sq_nonneg _, by nlinarith⟩
  refine (qHof_unique hk1 hmem ?_).symm
  change 2 * Real.sqrt (x ^ 2) - k * x ^ 2 = 2 * Real.sqrt qL - qL
  rw [hsq, ← hs_def]
  have hkx : k * x = 1 - r := by
    rw [hx]
    field_simp
  have : k * x ^ 2 - 2 * x + A = 0 := by
    have h1 : k * (k * x ^ 2 - 2 * x + A) = 0 := by
      have : k * (k * x ^ 2 - 2 * x + A) = (k * x) ^ 2 - 2 * (k * x) + k * A := by ring
      rw [this, hkx]
      nlinarith
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hk0.ne'
    · exact h
  linarith

/-- Nosal and Rocheteau (2011), (7.20), p. 174 (T7.10): for `u = 2√q`, `c = q`, `0 < φ_L ≤ φ_H`,
`m ≥ 0`, the H quantity of the separating offer is (7.20) at `q_L = min(1, φ_L m)`. -/
theorem sqrtLinear_qH (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    qH Examples.sqrtLinear φL φH m = qH720 φL φH (min 1 (φL * m)) := by
  have hmem := qL_mem (P := Examples.sqrtLinear) hφL.le hm
  rw [Examples.sqrtLinear_qstar] at hmem
  rw [qH, sqrtLinear_qHof hφL hLH hmem, sqrtLinear_qL hφL.le hm]

/-- Nosal and Rocheteau (2011), p. 174: "if `φ_H = φ_L`, then `q_H = q_L`": (7.20) with
`φ_H = φ_L` gives `q_L` for `q_L ∈ [0, 1]`. -/
theorem qH720_one (hφL : 0 < φL) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 1) : qH720 φL φL qL = qL := by
  rw [← sqrtLinear_qHof hφL le_rfl hqL, div_self hφL.ne']
  exact qHof_one (by rw [Examples.sqrtLinear_qstar]; exact hqL)

end NosalRocheteau.InformationInflation.SeparatingOffer

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The bargaining game under asymmetric information as a signalling game

Nosal and Rocheteau (2011), Chapter 7, Section 7.2, pp. 167–169, eqs. (7.7)–(7.11).

A buyer holding `m` units of money meets a seller in the decentralised market. The buyer knows
the value of money in the coming centralised market, `φ_L` (type `L`, high inflation) or
`φ_H > φ_L` (type `H`, low inflation); the seller holds the prior probability `π ∈ (0, 1)` of
`φ_H`. The buyer offers `(q, d) ∈ ℝ₊ × [0, m]`; the seller, with posterior belief `λ(q, d)` that
money is worth `φ_H`, accepts or rejects. The data are a `SigGame`.

* (7.7) The acceptance set `A(λ)` of offers with `−c(q) + [λφ_H + (1 − λ)φ_L] d ≥ 0`
  (`SigGame.acceptSet`); it is sequentially rational and the largest sequentially rational
  acceptance rule (`SigGame.acceptSet_sellerRational`, `SigGame.subset_acceptSet`).
* (7.8) The buyer's payoff `[u(q) − φ d] 𝟙_A(q, d)` (`SigGame.buyerPayoff`).
* Perfect Bayesian equilibrium in pure offers (`SigGame.IsPBE`): offers optimal given the
  acceptance rule, acceptance optimal given beliefs (a general sequentially rational rule, which
  includes `A(λ)`), beliefs in `[0, 1]`, Bayes' rule on the equilibrium path.
* (7.9)–(7.11) The intuitive criterion as the book states it (`SigGame.SatisfiesIC`), with the
  basic consequences: a criterion-breaking offer needs `U_L^b − U_H^b > (φ_H − φ_L) d̃ ≥ 0`
  (`SigGame.ic_gap`), and in every equilibrium with `m > 0` both types earn a strictly positive
  surplus (`SigGame.IsPBE.UL_pos`, `SigGame.IsPBE.UH_pos`).

The instance `SigGame.sqrtGame` (`u = 2√q`, `c = q`, `φ_L = 1`, `φ_H = 2`, `m = 1`, `π = 1/2`)
shows the hypotheses are consistent; equilibria are constructed in the modules `NoPooling` and
`SeparatingPBE`.
-/

namespace NosalRocheteau.InformationInflation.SignallingGame

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), Ch 7, pp. 167–168 (Fig. 7.2): the bargaining game in the DM.
Preferences `P` (assumption (A)); values of money `0 < φ_L < φ_H` (`φ_L = φ_{t−1}/γ̄`,
`φ_H = φ_{t−1}/γ̲`, `γ̲ < γ̄`); the buyer's money holdings `m ≥ 0`, common knowledge in the match;
the seller's prior probability `π ∈ (0, 1)` that money is worth `φ_H` (`1 − α` in the book). -/
structure SigGame where
  P : DMPrefs
  φL : ℝ
  φH : ℝ
  m : ℝ
  prior : ℝ
  φL_pos : 0 < φL
  φL_lt_φH : φL < φH
  m_nonneg : 0 ≤ m
  prior_pos : 0 < prior
  prior_lt_one : prior < 1

namespace SigGame

variable (G : SigGame)

/-- Nosal and Rocheteau (2011), Ch 7, p. 167: the value of money for a buyer of type `χ`
(`true` is the `H`-type, `false` the `L`-type). -/
def val (χ : Bool) : ℝ := if χ then G.φH else G.φL

/-- Nosal and Rocheteau (2011), Ch 7, p. 167: an `L`-type buyer values money at `φ_L`. -/
theorem val_false : G.val false = G.φL := rfl

/-- Nosal and Rocheteau (2011), Ch 7, p. 167: an `H`-type buyer values money at `φ_H`. -/
theorem val_true : G.val true = G.φH := rfl

/-- Nosal and Rocheteau (2011), Ch 7, p. 167: `φ_H > 0`. -/
theorem φH_pos : 0 < G.φH := G.φL_pos.trans G.φL_lt_φH

/-- Nosal and Rocheteau (2011), Ch 7, p. 168: the set of offers `(q, d) ∈ ℝ₊ × [0, m]`. -/
def offers : Set (ℝ × ℝ) := {o | 0 ≤ o.1 ∧ 0 ≤ o.2 ∧ o.2 ≤ G.m}

/-- Nosal and Rocheteau (2011), Ch 7, p. 168: the zero offer `(0, 0)` is an offer. -/
theorem zero_mem_offers : ((0 : ℝ), (0 : ℝ)) ∈ G.offers := ⟨le_rfl, le_rfl, G.m_nonneg⟩

/-- Nosal and Rocheteau (2011), Ch 7, eq. (7.7), p. 169: the expected value of a unit of money
for a seller with posterior `λ` that money is worth `φ_H`: `λ φ_H + (1 − λ) φ_L`. -/
def postVal (b : ℝ) : ℝ := b * G.φH + (1 - b) * G.φL

/-- Nosal and Rocheteau (2011), Ch 7, eq. (7.7), p. 169: `λ φ_H + (1 − λ) φ_L =
φ_L + λ (φ_H − φ_L)`. -/
theorem postVal_eq (b : ℝ) : G.postVal b = G.φL + b * (G.φH - G.φL) := by
  unfold postVal; ring

/-- Nosal and Rocheteau (2011), Ch 7, p. 169: a seller certain of `L` values money at `φ_L`. -/
theorem postVal_zero : G.postVal 0 = G.φL := by rw [postVal_eq]; ring

/-- Nosal and Rocheteau (2011), Ch 7, p. 169: a seller certain of `H` values money at `φ_H`. -/
theorem postVal_one : G.postVal 1 = G.φH := by rw [postVal_eq]; ring

/-- Nosal and Rocheteau (2011), Ch 7, p. 169: for `λ ≥ 0`, `φ_L ≤ λ φ_H + (1 − λ) φ_L`. -/
theorem φL_le_postVal {b : ℝ} (hb : 0 ≤ b) : G.φL ≤ G.postVal b := by
  rw [postVal_eq]; nlinarith [G.φL_lt_φH]

/-- Nosal and Rocheteau (2011), Ch 7, p. 169: for `λ ≤ 1`, `λ φ_H + (1 − λ) φ_L ≤ φ_H`. -/
theorem postVal_le_φH {b : ℝ} (hb : b ≤ 1) : G.postVal b ≤ G.φH := by
  rw [postVal_eq]; nlinarith [G.φL_lt_φH]

/-- Nosal and Rocheteau (2011), Ch 7, p. 170: for `λ < 1`, `λ φ_H + (1 − λ) φ_L < φ_H`. -/
theorem postVal_lt_φH {b : ℝ} (hb : b < 1) : G.postVal b < G.φH := by
  rw [postVal_eq]; nlinarith [G.φL_lt_φH]

/-- Nosal and Rocheteau (2011), Ch 7, eq. (7.7), p. 169: the seller's expected payoff from
accepting the offer `o = (q, d)` given the belief system `λ`:
`−c(q) + [λ(q, d) φ_H + (1 − λ(q, d)) φ_L] d`. -/
def sellerGain (bel : ℝ × ℝ → ℝ) (o : ℝ × ℝ) : ℝ := -G.P.c o.1 + G.postVal (bel o) * o.2

/-- Nosal and Rocheteau (2011), Ch 7, eq. (7.7), p. 169: the acceptance set
`A(λ) = {(q, d) ∈ ℝ₊ × [0, m] : −c(q) + [λ φ_H + (1 − λ) φ_L] d ≥ 0}`. -/
def acceptSet (bel : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) := {o | o ∈ G.offers ∧ 0 ≤ G.sellerGain bel o}

/-- Nosal and Rocheteau (2011), Ch 7, p. 168: an acceptance rule `A` is sequentially rational
given beliefs `λ`: it contains only offers, accepts only offers with a nonnegative expected
payoff, and accepts every offer with a strictly positive one (indifferent offers may go either
way). -/
def SellerRational (bel : ℝ × ℝ → ℝ) (A : Set (ℝ × ℝ)) : Prop :=
  A ⊆ G.offers ∧ (∀ o ∈ A, 0 ≤ G.sellerGain bel o) ∧
    ∀ o ∈ G.offers, 0 < G.sellerGain bel o → o ∈ A

/-- Nosal and Rocheteau (2011), Ch 7, eq. (7.7), p. 169: the book's acceptance set `A(λ)` is a
sequentially rational acceptance rule. -/
theorem acceptSet_sellerRational (bel : ℝ × ℝ → ℝ) :
    G.SellerRational bel (G.acceptSet bel) :=
  ⟨fun _ h => h.1, fun _ h => h.2, fun _ ho hg => ⟨ho, hg.le⟩⟩

/-- Nosal and Rocheteau (2011), Ch 7, eq. (7.7), p. 169: `A(λ)` is the largest sequentially
rational acceptance rule (it breaks every indifference in favour of acceptance). -/
theorem subset_acceptSet {bel : ℝ × ℝ → ℝ} {A : Set (ℝ × ℝ)} (h : G.SellerRational bel A) :
    A ⊆ G.acceptSet bel :=
  fun o ho => ⟨h.1 ho, h.2.1 o ho⟩

/-- Nosal and Rocheteau (2011), Ch 7, p. 169: whatever the belief `λ ∈ [0, 1]`, an offer
`(q, d)` with `c(q) < φ_L d` gives the seller a strictly positive expected payoff. -/
theorem sellerGain_pos_of_c_lt {bel : ℝ × ℝ → ℝ} {o : ℝ × ℝ} (hb : 0 ≤ bel o) (hd : 0 ≤ o.2)
    (hc : G.P.c o.1 < G.φL * o.2) : 0 < G.sellerGain bel o := by
  unfold sellerGain
  have := mul_le_mul_of_nonneg_right (G.φL_le_postVal hb) hd
  linarith

/-- Nosal and Rocheteau (2011), Ch 7, p. 170: for `λ ≤ 1` the seller's expected payoff is at
most his payoff if he knew he faced an `H`-type, `−c(q) + φ_H d`. -/
theorem sellerGain_le {bel : ℝ × ℝ → ℝ} {o : ℝ × ℝ} (hb : bel o ≤ 1) (hd : 0 ≤ o.2) :
    G.sellerGain bel o ≤ -G.P.c o.1 + G.φH * o.2 := by
  unfold sellerGain
  have := mul_le_mul_of_nonneg_right (G.postVal_le_φH hb) hd
  linarith

/-- Nosal and Rocheteau (2011), Ch 7, eq. (7.8), p. 169: the payoff of a buyer of
type `χ` from the offer `o = (q, d)` under the acceptance rule `A` is `[u(q) − φ_χ d] 𝟙_A(q, d)`
(nothing is traded if the offer is rejected). -/
noncomputable def buyerPayoff (χ : Bool) (A : Set (ℝ × ℝ)) (o : ℝ × ℝ) : ℝ :=
  A.indicator (fun p => G.P.u p.1 - G.val χ * p.2) o

/-- Nosal and Rocheteau (2011), Ch 7, eq. (7.8), p. 169: an accepted offer pays
`u(q) − φ_χ d`. -/
theorem buyerPayoff_of_mem {χ : Bool} {A : Set (ℝ × ℝ)} {o : ℝ × ℝ} (h : o ∈ A) :
    G.buyerPayoff χ A o = G.P.u o.1 - G.val χ * o.2 :=
  Set.indicator_of_mem h _

/-- Nosal and Rocheteau (2011), Ch 7, eq. (7.8), p. 169: a rejected offer pays `0`. -/
theorem buyerPayoff_of_notMem {χ : Bool} {A : Set (ℝ × ℝ)} {o : ℝ × ℝ} (h : o ∉ A) :
    G.buyerPayoff χ A o = 0 :=
  Set.indicator_of_notMem h _

/-- Nosal and Rocheteau (2011), Ch 7, eq. (7.8), p. 169: the zero offer pays `0` whether it is
accepted or not. -/
theorem buyerPayoff_zero (χ : Bool) (A : Set (ℝ × ℝ)) :
    G.buyerPayoff χ A ((0 : ℝ), (0 : ℝ)) = 0 := by
  by_cases h : ((0 : ℝ), (0 : ℝ)) ∈ A
  · rw [G.buyerPayoff_of_mem h]; simp [G.P.u_zero]
  · exact G.buyerPayoff_of_notMem h

/-- Nosal and Rocheteau (2011), Ch 7, p. 168: a pure strategy profile of the signalling game:
the offers of the `L`- and `H`-type buyers, the seller's acceptance rule `A` and his belief
system `λ(q, d)` (the posterior probability that money is worth `φ_H`). -/
structure Profile where
  offerL : ℝ × ℝ
  offerH : ℝ × ℝ
  acc : Set (ℝ × ℝ)
  bel : ℝ × ℝ → ℝ

variable (σ : Profile)

/-- Nosal and Rocheteau (2011), Ch 7, pp. 168–169: a perfect Bayesian equilibrium in pure
offers. Each type's offer maximises its payoff (7.8) given the acceptance rule; the acceptance
rule is sequentially rational given the beliefs (7.7); beliefs lie in `[0, 1]`; on the
equilibrium path they follow Bayes' rule: the prior after a pooling offer, and `0` (resp. `1`)
after the `L` (resp. `H`) offer when the offers separate. -/
structure IsPBE : Prop where
  offerL_mem : σ.offerL ∈ G.offers
  offerH_mem : σ.offerH ∈ G.offers
  bel_nonneg : ∀ o, 0 ≤ σ.bel o
  bel_le_one : ∀ o, σ.bel o ≤ 1
  seller : G.SellerRational σ.bel σ.acc
  optL : ∀ o ∈ G.offers, G.buyerPayoff false σ.acc o ≤ G.buyerPayoff false σ.acc σ.offerL
  optH : ∀ o ∈ G.offers, G.buyerPayoff true σ.acc o ≤ G.buyerPayoff true σ.acc σ.offerH
  bayes_pool : σ.offerL = σ.offerH → σ.bel σ.offerL = G.prior
  bayes_sepL : σ.offerL ≠ σ.offerH → σ.bel σ.offerL = 0
  bayes_sepH : σ.offerL ≠ σ.offerH → σ.bel σ.offerH = 1

/-- Nosal and Rocheteau (2011), Ch 7, p. 169: the equilibrium surplus `U_L^b` of an `L`-type. -/
noncomputable def UL : ℝ := G.buyerPayoff false σ.acc σ.offerL

/-- Nosal and Rocheteau (2011), Ch 7, p. 169: the equilibrium surplus `U_H^b` of an `H`-type. -/
noncomputable def UH : ℝ := G.buyerPayoff true σ.acc σ.offerH

/-- Nosal and Rocheteau (2011), Ch 7, eqs. (7.9)–(7.11), p. 169: the out-of-equilibrium offer
`(q̃, d̃)` breaks the intuitive criterion: (7.9) it would make an `H`-type strictly better off if
accepted, (7.10) it would make an `L`-type strictly worse off, and (7.11) a seller who believes
it comes from an `H`-type accepts it. -/
def BreaksIC (o : ℝ × ℝ) : Prop :=
  o ∈ G.offers ∧ o ≠ σ.offerL ∧ o ≠ σ.offerH ∧
    G.UH σ < G.P.u o.1 - G.φH * o.2 ∧ G.P.u o.1 - G.φL * o.2 < G.UL σ ∧
      0 ≤ -G.P.c o.1 + G.φH * o.2

/-- Nosal and Rocheteau (2011), Ch 7, p. 169: a proposed equilibrium satisfies the intuitive
criterion if no out-of-equilibrium offer satisfies (7.9)–(7.11). -/
def SatisfiesIC : Prop := ∀ o, ¬ G.BreaksIC σ o

/-- Nosal and Rocheteau (2011), Ch 7, (7.9)–(7.10), p. 169: an offer satisfying (7.9) and (7.10)
requires `(φ_H − φ_L) d̃ < U_L^b − U_H^b`; in particular `U_H^b < U_L^b`. -/
theorem ic_gap {o : ℝ × ℝ} (h9 : G.UH σ < G.P.u o.1 - G.φH * o.2)
    (h10 : G.P.u o.1 - G.φL * o.2 < G.UL σ) : (G.φH - G.φL) * o.2 < G.UL σ - G.UH σ := by
  linarith

/-- Nosal and Rocheteau (2011), Ch 7, (7.9)–(7.10), p. 169: an equilibrium with
`U_L^b ≤ U_H^b` satisfies the intuitive criterion vacuously. -/
theorem satisfiesIC_of_UL_le_UH (h : G.UL σ ≤ G.UH σ) : G.SatisfiesIC σ := by
  rintro o ⟨ho, -, -, h9, h10, -⟩
  have hg := G.ic_gap σ h9 h10
  have : 0 ≤ (G.φH - G.φL) * o.2 := mul_nonneg (by linarith [G.φL_lt_φH]) ho.2.1
  linarith

variable {G σ}

namespace IsPBE

/-- Nosal and Rocheteau (2011), Ch 7, p. 169: in every equilibrium `U_L^b ≥ 0` (the zero offer
is available). -/
theorem UL_nonneg (h : G.IsPBE σ) : 0 ≤ G.UL σ := by
  have := h.optL _ G.zero_mem_offers
  rwa [G.buyerPayoff_zero] at this

/-- Nosal and Rocheteau (2011), Ch 7, p. 169: in every equilibrium `U_H^b ≥ 0`. -/
theorem UH_nonneg (h : G.IsPBE σ) : 0 ≤ G.UH σ := by
  have := h.optH _ G.zero_mem_offers
  rwa [G.buyerPayoff_zero] at this

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: an offer with `c(q) < φ_L d` is accepted in every
equilibrium, whatever the seller believes. -/
theorem mem_acc_of_c_lt (h : G.IsPBE σ) {o : ℝ × ℝ} (ho : o ∈ G.offers)
    (hc : G.P.c o.1 < G.φL * o.2) : o ∈ σ.acc :=
  h.seller.2.2 o ho (G.sellerGain_pos_of_c_lt (h.bel_nonneg o) ho.2.1 hc)

/-- Nosal and Rocheteau (2011), Ch 7, eq. (7.7), p. 169: an accepted offer satisfies
`c(q) ≤ φ_H d` (beliefs are at most `1`). -/
theorem c_le_of_mem_acc (h : G.IsPBE σ) {o : ℝ × ℝ} (ho : o ∈ σ.acc) :
    G.P.c o.1 ≤ G.φH * o.2 := by
  have h1 := h.seller.2.1 o ho
  have h2 := G.sellerGain_le (h.bel_le_one o) (h.seller.1 ho).2.1
  linarith

end IsPBE

variable (G)

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: when `m > 0` there is an offer `(q, d)` with
`q > 0`, `c(q) < φ_L d` and `φ_H d < u(q)`: acceptable to every seller and strictly profitable
for both types (from `u'(0) = ∞`). -/
theorem exists_offer_strict (hm : 0 < G.m) :
    ∃ o ∈ G.offers, 0 < o.1 ∧ G.P.c o.1 < G.φL * o.2 ∧ G.φH * o.2 < G.P.u o.1 := by
  have hk : 0 < G.φL / (2 * G.φH) := div_pos G.φL_pos (by linarith [G.φH_pos])
  have hu : Tendsto G.P.u (𝓝[>] 0) (𝓝 0) := by
    have := ((G.P.u_continuousOn 0 (Set.mem_Ici.mpr le_rfl)).mono
      Set.Ioi_subset_Ici_self).tendsto
    rwa [G.P.u_zero] at this
  have hpos : (0 : ℝ) < G.φH * G.m := mul_pos G.φH_pos hm
  obtain ⟨q, ⟨hc, hum⟩, hq⟩ := (((G.P.eventually_c_lt_mul_u hk).and
    (hu.eventually (gt_mem_nhds hpos))).and self_mem_nhdsWithin).exists
  have hq0 : (0 : ℝ) < q := hq
  have hupos := G.P.u_pos hq0
  have hH := G.φH_pos
  refine ⟨(q, 3 * G.P.u q / (4 * G.φH)), ⟨hq0.le, by positivity, ?_⟩, hq0, ?_, ?_⟩
  · change 3 * G.P.u q / (4 * G.φH) ≤ G.m
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · change G.P.c q < G.φL * (3 * G.P.u q / (4 * G.φH))
    have e : G.φL * (3 * G.P.u q / (4 * G.φH)) = 3 / 2 * (G.φL / (2 * G.φH) * G.P.u q) := by
      field_simp; ring
    rw [e]
    have : 0 < G.φL / (2 * G.φH) * G.P.u q := mul_pos hk hupos
    linarith
  · change G.φH * (3 * G.P.u q / (4 * G.φH)) < G.P.u q
    have e : G.φH * (3 * G.P.u q / (4 * G.φH)) = 3 / 4 * G.P.u q := by
      field_simp
    rw [e]
    linarith

variable {G}

namespace IsPBE

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: with `m > 0`, every equilibrium gives the `L`-type
a strictly positive surplus, `U_L^b > 0`. -/
theorem UL_pos (h : G.IsPBE σ) (hm : 0 < G.m) : 0 < G.UL σ := by
  obtain ⟨o, ho, -, hc, hu⟩ := G.exists_offer_strict hm
  have hacc := h.mem_acc_of_c_lt ho hc
  have := h.optL o ho
  rw [G.buyerPayoff_of_mem hacc, val_false] at this
  have : G.φL * o.2 ≤ G.φH * o.2 := mul_le_mul_of_nonneg_right G.φL_lt_φH.le ho.2.1
  unfold UL
  linarith

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: with `m > 0`, every equilibrium gives the `H`-type
a strictly positive surplus, `U_H^b > 0`. -/
theorem UH_pos (h : G.IsPBE σ) (hm : 0 < G.m) : 0 < G.UH σ := by
  obtain ⟨o, ho, -, hc, hu⟩ := G.exists_offer_strict hm
  have hacc := h.mem_acc_of_c_lt ho hc
  have := h.optH o ho
  rw [G.buyerPayoff_of_mem hacc, val_true] at this
  unfold UH
  linarith

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: with `m > 0` the `L`-type's equilibrium offer is
accepted. -/
theorem offerL_mem_acc (h : G.IsPBE σ) (hm : 0 < G.m) : σ.offerL ∈ σ.acc := by
  by_contra hn
  have := h.UL_pos hm
  unfold UL at this
  rw [G.buyerPayoff_of_notMem hn] at this
  exact lt_irrefl _ this

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: with `m > 0` the `H`-type's equilibrium offer is
accepted. -/
theorem offerH_mem_acc (h : G.IsPBE σ) (hm : 0 < G.m) : σ.offerH ∈ σ.acc := by
  by_contra hn
  have := h.UH_pos hm
  unfold UH at this
  rw [G.buyerPayoff_of_notMem hn] at this
  exact lt_irrefl _ this

end IsPBE

/-- Nosal and Rocheteau (2011), Ch 7, Fig. 7.2 and Ch 4 examples: the game with `u = 2√q`,
`c = q`, `φ_L = 1`, `φ_H = 2`, `m = 1` and prior `1/2`. -/
noncomputable def sqrtGame : SigGame where
  P := Examples.sqrtLinear
  φL := 1
  φH := 2
  m := 1
  prior := 1 / 2
  φL_pos := one_pos
  φL_lt_φH := one_lt_two
  m_nonneg := zero_le_one
  prior_pos := by norm_num
  prior_lt_one := by norm_num

end SigGame

end NosalRocheteau.InformationInflation.SignallingGame

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# No pooling equilibrium survives the intuitive criterion

Nosal and Rocheteau (2011), Chapter 7, Section 7.2, pp. 169–171 (Fig. 7.3).

* **T7.5** (pp. 169–171). In a pooling equilibrium in which both types offer an accepted
  `(q̄, d̄) ≠ (0, 0)`, necessarily `q̄ > 0`, `d̄ > 0` and `c(q̄) < φ_H d̄` (the seller's
  posterior is the prior `π < 1`) (`pooling_pos`, `pooling_c_lt`). The offer
  `(q̃, d̃) = (q̃, d̄ − κ[u(q̄) − u(q̃)])` with `κ = (φ_H + φ_L)/(2 φ_H φ_L)` (strictly between the
  slopes `1/φ_H` and `1/φ_L` of the two indifference curves) and `q̃ < q̄` close enough to `q̄`
  lies in the shaded region of Fig. 7.3 and satisfies (7.9)–(7.11) (`pooling_breaksIC`). The
  hypotheses used: `φ_H > φ_L`, continuity of `u` at `q̄`, strict monotonicity of `u` and
  monotonicity of `c`, and a prior `π < 1`.
* **The zero offer.** With `m > 0` every equilibrium gives both types a strictly positive surplus,
  so no equilibrium has an offer `(0, 0)` or a rejected offer, and no pooling equilibrium at all
  satisfies the criterion (`no_pooling_of_m_pos`, `not_isPBE_of_offerL_zero`). With `m = 0` the
  book's claim that pooling is incompatible with equilibrium (p. 171) is **false**: the only
  outcome is no trade, and the pooling equilibrium at `(0, 0)` exists and satisfies the
  criterion (`zeroMoney_pooling_isPBE`, `zeroMoney_satisfiesIC`, `pooling_survives_of_m_zero`).
* **The `L`-type payoff** (p. 171, (7.12)–(7.14)). In every equilibrium `U_L^b` is at least the
  complete-information take-it-or-leave-it surplus `u(q_L) − c(q_L)` (the offers
  `(q, d_L)` with `q < q_L` are accepted whatever the seller believes) (`ciL_le_UL`); in a
  separating equilibrium it is at most that surplus (`UL_le_ciL_of_separating`), so equal
  (`UL_eq_ciL_of_separating`), and with `m > 0` the `L`-type's offer is the take-it-or-leave-it
  offer (7.13)–(7.14) of the Ch 4 core (`offerL_eq_of_separating`).
-/

namespace NosalRocheteau.InformationInflation.NoPooling

open NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.InformationInflation.SignallingGame SigGame

/-- Nosal and Rocheteau (2011), Ch 7, p. 170 (continuity used in Fig. 7.3): for `q₀ > 0` and
`ε > 0` there is `a ∈ [0, q₀)` with `u(q₀) − u(q) < ε` for all `q ∈ (a, q₀)`. -/
theorem exists_u_close_below (P : DMPrefs) {q₀ ε : ℝ} (hq : 0 < q₀) (hε : 0 < ε) :
    ∃ a, 0 ≤ a ∧ a < q₀ ∧ ∀ q, a < q → q < q₀ → P.u q₀ - P.u q < ε := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (P.u_continuousOn q₀ (Set.mem_Ici.mpr hq.le)) ε hε
  have hmin : 0 < min q₀ δ := lt_min hq hδ
  have h1 : min q₀ δ ≤ q₀ := min_le_left _ _
  have h2 : min q₀ δ ≤ δ := min_le_right _ _
  refine ⟨q₀ - min q₀ δ, by linarith, by linarith, fun q hq1 hq2 => ?_⟩
  have hd : dist q q₀ < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have := hball (Set.mem_Ici.mpr (by linarith)) hd
  rw [Real.dist_eq, abs_lt] at this
  linarith [this.1]

variable {G : SigGame} {σ : Profile}

/-- Nosal and Rocheteau (2011), Ch 7, p. 169: an accepted pooling offer `(q̄, d̄) ≠ (0, 0)` of an
equilibrium has `q̄ > 0` and `d̄ > 0` (with `d̄ = 0` the seller would only accept `q̄ = 0`; with
`q̄ = 0` the buyer would pay for nothing). -/
theorem pooling_pos (h : G.IsPBE σ) (hacc : σ.offerL ∈ σ.acc)
    (hne : σ.offerL ≠ ((0 : ℝ), (0 : ℝ))) : 0 < σ.offerL.1 ∧ 0 < σ.offerL.2 := by
  have hmem := h.offerL_mem
  have hc := h.c_le_of_mem_acc hacc
  have hd : 0 < σ.offerL.2 := by
    rcases hmem.2.1.lt_or_eq with hd | hd
    · exact hd
    · exfalso
      rw [← hd, mul_zero] at hc
      have hq : σ.offerL.1 = 0 := by
        by_contra hq
        exact absurd (G.P.c_pos (lt_of_le_of_ne hmem.1 (Ne.symm hq))) (not_lt.mpr hc)
      exact hne (Prod.ext hq hd.symm)
  refine ⟨?_, hd⟩
  rcases hmem.1.lt_or_eq with hq | hq
  · exact hq
  · exfalso
    have hU := h.UL_nonneg
    unfold UL at hU
    rw [G.buyerPayoff_of_mem hacc, val_false, ← hq, G.P.u_zero] at hU
    have := mul_pos G.φL_pos hd
    linarith

/-- Nosal and Rocheteau (2011), Ch 7, p. 170: an accepted pooling offer with `d̄ > 0` lies
strictly above the `H`-seller's zero-profit locus, `c(q̄) < φ_H d̄`, because the seller's
posterior after it is the prior `π < 1`. -/
theorem pooling_c_lt (h : G.IsPBE σ) (hpool : σ.offerL = σ.offerH) (hacc : σ.offerL ∈ σ.acc)
    (hd : 0 < σ.offerL.2) : G.P.c σ.offerL.1 < G.φH * σ.offerL.2 := by
  have hg := h.seller.2.1 _ hacc
  unfold sellerGain at hg
  rw [h.bayes_pool hpool] at hg
  have := mul_lt_mul_of_pos_right (G.postVal_lt_φH G.prior_lt_one) hd
  linarith

/-- Nosal and Rocheteau (2011), Ch 7, T7.5, pp. 169–170 (Fig. 7.3): a pooling equilibrium with an
accepted offer `(q̄, d̄) ≠ (0, 0)` violates the intuitive criterion: an offer `(q̃, d̃)` with
`q̃ < q̄` close to `q̄` and `d̃ = d̄ − κ[u(q̄) − u(q̃)]`, `κ = (φ_H + φ_L)/(2 φ_H φ_L)`, satisfies
(7.9)–(7.11). -/
theorem pooling_breaksIC (h : G.IsPBE σ) (hpool : σ.offerL = σ.offerH)
    (hacc : σ.offerL ∈ σ.acc) (hne : σ.offerL ≠ ((0 : ℝ), (0 : ℝ))) :
    ∃ o, G.BreaksIC σ o := by
  obtain ⟨hq, hd⟩ := pooling_pos h hacc hne
  have hcl := pooling_c_lt h hpool hacc hd
  set qb := σ.offerL.1 with hqb
  set db := σ.offerL.2 with hdb
  have hL := G.φL_pos
  have hH := G.φH_pos
  have hLH := G.φL_lt_φH
  set κ : ℝ := (G.φH + G.φL) / (2 * G.φH * G.φL) with hκ
  have hκpos : 0 < κ := by positivity
  have hκH : 1 < G.φH * κ := by
    rw [hκ, show G.φH * ((G.φH + G.φL) / (2 * G.φH * G.φL)) = (G.φH + G.φL) / (2 * G.φL) by
      field_simp, lt_div_iff₀ (by positivity)]
    linarith
  have hκL : G.φL * κ < 1 := by
    rw [hκ, show G.φL * ((G.φH + G.φL) / (2 * G.φH * G.φL)) = (G.φH + G.φL) / (2 * G.φH) by
      field_simp, div_lt_iff₀ (by positivity)]
    linarith
  set g := G.φH * db - G.P.c qb with hg
  have hgpos : 0 < g := by linarith
  have hεpos : 0 < g / (G.φH * κ) := by positivity
  obtain ⟨a, ha0, haq, hclose⟩ := exists_u_close_below G.P hq hεpos
  set qt := (a + qb) / 2 with hqt
  have hqt0 : 0 ≤ qt := by linarith
  have hqtq : qt < qb := by linarith
  set Δ := G.P.u qb - G.P.u qt with hΔ
  have hΔpos : 0 < Δ := by
    have := G.P.u_strictMonoOn (Set.mem_Ici.mpr hqt0) (Set.mem_Ici.mpr hq.le) hqtq
    linarith
  have hΔlt : G.φH * κ * Δ < g := by
    have := hclose qt (by linarith) hqtq
    rwa [lt_div_iff₀ (by positivity), mul_comm] at this
  have hcmono : G.P.c qt ≤ G.P.c qb :=
    G.P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hqt0) (Set.mem_Ici.mpr hq.le) hqtq.le
  have hc0 := G.P.c_nonneg hqt0
  set dt := db - κ * Δ with hdt
  have hdt0 : 0 ≤ dt := by
    have : G.φH * (κ * Δ) < G.φH * db := by nlinarith
    have := lt_of_mul_lt_mul_left this hH.le
    linarith
  have hdtm : dt ≤ G.m := by
    have := mul_pos hκpos hΔpos
    linarith [h.offerL_mem.2.2]
  have hUH : G.UH σ = G.P.u qb - G.φH * db := by
    unfold UH; rw [← hpool, G.buyerPayoff_of_mem hacc, val_true]
  have hUL : G.UL σ = G.P.u qb - G.φL * db := by
    unfold UL; rw [G.buyerPayoff_of_mem hacc, val_false]
  refine ⟨(qt, dt), ⟨hqt0, hdt0, hdtm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have := congrArg Prod.fst he
    simp only at this
    linarith
  · intro he
    have := congrArg Prod.fst he
    rw [← hpool] at this
    simp only at this
    linarith
  · rw [hUH]
    have e : G.P.u qt - G.φH * dt = G.P.u qb - G.φH * db + (G.φH * κ - 1) * Δ := by
      rw [hdt, hΔ]; ring
    simp only
    rw [e]
    have := mul_pos (by linarith : 0 < G.φH * κ - 1) hΔpos
    linarith
  · rw [hUL]
    have e : G.P.u qt - G.φL * dt = G.P.u qb - G.φL * db - (1 - G.φL * κ) * Δ := by
      rw [hdt, hΔ]; ring
    simp only
    rw [e]
    have := mul_pos (by linarith : 0 < 1 - G.φL * κ) hΔpos
    linarith
  · simp only
    have e : -G.P.c qt + G.φH * dt = g - G.φH * κ * Δ + (G.P.c qb - G.P.c qt) := by
      rw [hdt, hg]; ring
    rw [e]
    linarith

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: with `m > 0` no equilibrium has the `L`-type
offer `(0, 0)`: it would give `U_L^b = 0`, but `U_L^b > 0` in every equilibrium. In particular
there is no pooling equilibrium at the zero offer. -/
theorem not_isPBE_of_offerL_zero (hm : 0 < G.m) (h : G.IsPBE σ)
    (h0 : σ.offerL = ((0 : ℝ), (0 : ℝ))) : False := by
  have := h.UL_pos hm
  unfold UL at this
  rw [h0, G.buyerPayoff_zero] at this
  exact lt_irrefl _ this

/-- Nosal and Rocheteau (2011), Ch 7, T7.5, pp. 169–171: with `m > 0`, no pooling equilibrium
satisfies the intuitive criterion (the pooling offer is accepted and nonzero in every
equilibrium, so `pooling_breaksIC` applies). -/
theorem no_pooling_of_m_pos (hm : 0 < G.m) (h : G.IsPBE σ) (hpool : σ.offerL = σ.offerH) :
    ¬ G.SatisfiesIC σ := by
  intro hIC
  obtain ⟨o, ho⟩ := pooling_breaksIC h hpool (h.offerL_mem_acc hm)
    (fun h0 => not_isPBE_of_offerL_zero hm h h0)
  exact hIC o ho

/-- Nosal and Rocheteau (2011), Ch 7, p. 168: with `m = 0` an accepted offer is the zero
offer `(0, 0)`. -/
theorem eq_zero_of_mem_acc (hm : G.m = 0) (h : G.IsPBE σ) {o : ℝ × ℝ} (ho : o ∈ σ.acc) :
    o = ((0 : ℝ), (0 : ℝ)) := by
  have hmem := h.seller.1 ho
  have hd : o.2 = 0 := le_antisymm (hm ▸ hmem.2.2) hmem.2.1
  have hc := h.c_le_of_mem_acc ho
  rw [hd, mul_zero] at hc
  have hq : o.1 = 0 := by
    by_contra hq
    exact absurd (G.P.c_pos (lt_of_le_of_ne hmem.1 (Ne.symm hq))) (not_lt.mpr hc)
  exact Prod.ext hq hd

/-- Nosal and Rocheteau (2011), Ch 7, p. 168: with `m = 0` every equilibrium gives both types
zero surplus. -/
theorem zeroMoney_payoffs (hm : G.m = 0) (h : G.IsPBE σ) : G.UL σ = 0 ∧ G.UH σ = 0 := by
  constructor
  · unfold UL
    by_cases ha : σ.offerL ∈ σ.acc
    · rw [eq_zero_of_mem_acc hm h ha, G.buyerPayoff_zero]
    · exact G.buyerPayoff_of_notMem ha
  · unfold UH
    by_cases ha : σ.offerH ∈ σ.acc
    · rw [eq_zero_of_mem_acc hm h ha, G.buyerPayoff_zero]
    · exact G.buyerPayoff_of_notMem ha

/-- Nosal and Rocheteau (2011), Ch 7, (7.9)–(7.11), p. 169: with `m = 0` every equilibrium
satisfies the intuitive criterion. -/
theorem zeroMoney_satisfiesIC (hm : G.m = 0) (h : G.IsPBE σ) : G.SatisfiesIC σ := by
  obtain ⟨hL, hH⟩ := zeroMoney_payoffs hm h
  exact G.satisfiesIC_of_UL_le_UH σ (by rw [hL, hH])

variable (G)

/-- Nosal and Rocheteau (2011), Ch 7, p. 169: the pooling profile at the zero offer, with the
belief system `λ ≡ π` and the acceptance set `A(λ)` of (7.7). -/
def zeroPooling : Profile where
  offerL := (0, 0)
  offerH := (0, 0)
  acc := G.acceptSet (fun _ => G.prior)
  bel := fun _ => G.prior

/-- Nosal and Rocheteau (2011), Ch 7, pp. 169–171: with `m = 0` the pooling profile at the
zero offer is a perfect Bayesian equilibrium. -/
theorem zeroMoney_pooling_isPBE (hm : G.m = 0) : G.IsPBE (zeroPooling G) := by
  have hopt : ∀ χ : Bool, ∀ o ∈ G.offers,
      G.buyerPayoff χ (zeroPooling G).acc o ≤ G.buyerPayoff χ (zeroPooling G).acc (0, 0) := by
    intro χ o ho
    rw [G.buyerPayoff_zero]
    by_cases ha : o ∈ (zeroPooling G).acc
    · have hd : o.2 = 0 := le_antisymm (hm ▸ ho.2.2) ho.2.1
      have hc := ha.2
      unfold sellerGain at hc
      rw [hd, mul_zero] at hc
      have hq : o.1 = 0 := by
        by_contra hq
        have := G.P.c_pos (lt_of_le_of_ne ho.1 (Ne.symm hq))
        linarith
      rw [G.buyerPayoff_of_mem ha, hq, hd, G.P.u_zero]
      simp
    · rw [G.buyerPayoff_of_notMem ha]
  exact
    { offerL_mem := G.zero_mem_offers
      offerH_mem := G.zero_mem_offers
      bel_nonneg := fun _ => G.prior_pos.le
      bel_le_one := fun _ => G.prior_lt_one.le
      seller := G.acceptSet_sellerRational _
      optL := hopt false
      optH := hopt true
      bayes_pool := fun _ => rfl
      bayes_sepL := fun hne => absurd rfl hne
      bayes_sepH := fun hne => absurd rfl hne }

/-- Nosal and Rocheteau (2011), Ch 7, p. 171, **the zero-money boundary**: the claim that
pooling offers are not compatible with equilibrium fails for `m = 0`; the pooling equilibrium at
`(0, 0)` exists and satisfies the intuitive criterion. -/
theorem pooling_survives_of_m_zero (hm : G.m = 0) :
    G.IsPBE (zeroPooling G) ∧ (zeroPooling G).offerL = (zeroPooling G).offerH ∧
      G.SatisfiesIC (zeroPooling G) :=
  ⟨zeroMoney_pooling_isPBE G hm, rfl, zeroMoney_satisfiesIC hm (zeroMoney_pooling_isPBE G hm)⟩

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: the game `sqrtGame` with no money (`m = 0`),
a counterexample instance for the pooling claim. -/
noncomputable def sqrtGameNoMoney : SigGame where
  P := Examples.sqrtLinear
  φL := 1
  φH := 2
  m := 0
  prior := 1 / 2
  φL_pos := one_pos
  φL_lt_φH := one_lt_two
  m_nonneg := le_rfl
  prior_pos := by norm_num
  prior_lt_one := by norm_num

/-- Nosal and Rocheteau (2011), Ch 7, p. 171, **counterexample**: in `sqrtGameNoMoney` a pooling
equilibrium survives the intuitive criterion. -/
theorem sqrtGameNoMoney_pooling :
    sqrtGameNoMoney.IsPBE (zeroPooling sqrtGameNoMoney) ∧
      (zeroPooling sqrtGameNoMoney).offerL = (zeroPooling sqrtGameNoMoney).offerH ∧
        sqrtGameNoMoney.SatisfiesIC (zeroPooling sqrtGameNoMoney) :=
  pooling_survives_of_m_zero sqrtGameNoMoney rfl

/-- Nosal and Rocheteau (2011), Ch 7, (7.12)–(7.14), p. 171: the complete-information surplus of
an `L`-type, `u(q_L) − c(q_L)` with `q_L = min(q*, c⁻¹(φ_L m))` (the Ch 4 take-it-or-leave-it
quantity `tq` at real balances `φ_L m`). -/
noncomputable def ciL : ℝ := G.P.u (tq G.P (G.φL * G.m)) - G.P.c (tq G.P (G.φL * G.m))

/-- Nosal and Rocheteau (2011), Ch 7, (7.12), p. 171: the complete-information surplus bounds
`u(q) − φ_L d` for every offer the `L`-seller accepts, `c(q) ≤ φ_L d`, `0 ≤ d ≤ m`. -/
theorem le_ciL {o : ℝ × ℝ} (ho : o ∈ G.offers) (hc : G.P.c o.1 ≤ G.φL * o.2) :
    G.P.u o.1 - G.φL * o.2 ≤ ciL G := by
  have hz : 0 ≤ G.φL * G.m := mul_nonneg G.φL_pos.le G.m_nonneg
  have := (tioli_isMaxOn (P := G.P) hz).2
    (show Feasible (P := G.P) (G.φL * G.m) (o.1, G.φL * o.2) from
      ⟨ho.1, hc, mul_le_mul_of_nonneg_left ho.2.2 G.φL_pos.le⟩)
  exact this

/-- Nosal and Rocheteau (2011), Ch 7, (7.12), p. 171: `u(q_L) − c(q_L) ≥ 0`. -/
theorem ciL_nonneg : 0 ≤ ciL G := by
  have := le_ciL G G.zero_mem_offers (by simp [G.P.c_zero])
  simpa [G.P.u_zero] using this

variable {G}

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: in every equilibrium the `L`-type earns at least
the complete-information surplus (7.12): offers `(q, c(q_L)/φ_L)` with `q < q_L` give the seller
a strictly positive payoff whatever his beliefs, and their payoffs approach `u(q_L) − c(q_L)`. -/
theorem ciL_le_UL (h : G.IsPBE σ) : ciL G ≤ G.UL σ := by
  have hz : 0 ≤ G.φL * G.m := mul_nonneg G.φL_pos.le G.m_nonneg
  have hL := G.φL_pos
  have hcq : G.P.c (tq G.P (G.φL * G.m)) ≤ G.φL * G.m := c_tq_le hz
  have hci : ciL G = G.P.u (tq G.P (G.φL * G.m)) - G.P.c (tq G.P (G.φL * G.m)) := rfl
  have hq0 : 0 ≤ tq G.P (G.φL * G.m) := tq_nonneg (P := G.P) (G.φL * G.m)
  generalize tq G.P (G.φL * G.m) = q₀ at hcq hci hq0
  rcases hq0.lt_or_eq with hq | hq
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨a, ha0, haq, hclose⟩ := exists_u_close_below G.P hq (sub_pos.mpr hlt)
    obtain ⟨qt, hqt⟩ : ∃ x : ℝ, x = (a + q₀) / 2 := ⟨_, rfl⟩
    have hqt0 : 0 ≤ qt := by rw [hqt]; linarith
    have hqtq : qt < q₀ := by rw [hqt]; linarith
    obtain ⟨d₀, hd₀⟩ : ∃ x : ℝ, x = G.P.c q₀ / G.φL := ⟨_, rfl⟩
    have hd₀e : G.φL * d₀ = G.P.c q₀ := by rw [hd₀]; field_simp
    have hd₀m : d₀ ≤ G.m := by
      rw [hd₀, div_le_iff₀ hL]; linarith
    have hmem : (qt, d₀) ∈ G.offers :=
      ⟨hqt0, by rw [hd₀]; exact div_nonneg (G.P.c_nonneg hq.le) hL.le, hd₀m⟩
    have hct : G.P.c qt < G.φL * d₀ := by
      rw [hd₀e]
      exact G.P.c_strictMonoOn (Set.mem_Ici.mpr hqt0) (Set.mem_Ici.mpr hq.le) hqtq
    have hacc := h.mem_acc_of_c_lt hmem hct
    have hopt := h.optL _ hmem
    rw [G.buyerPayoff_of_mem hacc, val_false] at hopt
    have := hclose qt (by rw [hqt]; linarith) hqtq
    unfold UL at hlt this
    simp only at hopt
    linarith
  · rw [hci, ← hq, G.P.u_zero, G.P.c_zero, sub_zero]
    exact h.UL_nonneg

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: in a separating equilibrium the seller knows he
faces an `L`-type after the `L` offer, so `U_L^b` is at most the complete-information surplus
(7.12). -/
theorem UL_le_ciL_of_separating (h : G.IsPBE σ) (hsep : σ.offerL ≠ σ.offerH) :
    G.UL σ ≤ ciL G := by
  unfold UL
  by_cases ha : σ.offerL ∈ σ.acc
  · rw [G.buyerPayoff_of_mem ha, val_false]
    apply le_ciL G h.offerL_mem
    have hg := h.seller.2.1 _ ha
    unfold sellerGain at hg
    rw [h.bayes_sepL hsep, G.postVal_zero] at hg
    linarith
  · rw [G.buyerPayoff_of_notMem ha]
    exact ciL_nonneg G

/-- Nosal and Rocheteau (2011), Ch 7, (7.12), p. 171: in a separating equilibrium
`U_L^b = u(q_L) − c(q_L)`, the complete-information surplus. -/
theorem UL_eq_ciL_of_separating (h : G.IsPBE σ) (hsep : σ.offerL ≠ σ.offerH) :
    G.UL σ = ciL G :=
  le_antisymm (UL_le_ciL_of_separating h hsep) (ciL_le_UL h)

/-- Nosal and Rocheteau (2011), Ch 7, (7.13)–(7.14), p. 171: with `m > 0`, in a separating
equilibrium the `L`-type makes the complete-information take-it-or-leave-it offer
`q_L = min(q*, c⁻¹(φ_L m))`, `d_L = c(q_L)/φ_L` (= `min(c(q*)/φ_L, m)`). -/
theorem offerL_eq_of_separating (hm : 0 < G.m) (h : G.IsPBE σ) (hsep : σ.offerL ≠ σ.offerH) :
    σ.offerL = offer G.P G.φL G.m := by
  have hz : 0 ≤ G.φL * G.m := mul_nonneg G.φL_pos.le G.m_nonneg
  have ha := h.offerL_mem_acc hm
  have hmem := h.offerL_mem
  have hg := h.seller.2.1 _ ha
  unfold sellerGain at hg
  rw [h.bayes_sepL hsep, G.postVal_zero] at hg
  have hU := UL_eq_ciL_of_separating h hsep
  unfold UL ciL at hU
  rw [G.buyerPayoff_of_mem ha, val_false] at hU
  have huniq := tioli_unique (P := G.P) hz
    (p := (σ.offerL.1, G.φL * σ.offerL.2))
    ⟨hmem.1, by simp only; linarith, mul_le_mul_of_nonneg_left hmem.2.2 G.φL_pos.le⟩
    (by simp only; linarith)
  have h1 := congrArg Prod.fst huniq
  have h2 := congrArg Prod.snd huniq
  simp only at h1 h2
  unfold offer
  refine Prod.ext h1 ?_
  simp only
  rw [← h2]
  field_simp [G.φL_pos.ne']

end NosalRocheteau.InformationInflation.NoPooling

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The separating offers form the unique equilibrium outcome surviving the intuitive criterion

Nosal and Rocheteau (2011), Chapter 7, Section 7.2, pp. 171–174 (Fig. 7.4), eqs. (7.12)–(7.16).

* The `H`-type problem (7.15)–(7.16): maximise `u(q) − φ_H d` over offers with
  `c(q) ≤ φ_H d` and `u(q) − φ_L d ≤ U_L^b = u(q_L) − c(q_L)` (`hFeasible`, `IsHSolution`).
* **T7.11, existence** (p. 172). For any solution `(q_H, d_H)` of (7.15)–(7.16) distinct from the
  `L` offer, the profile in which the `L`-type makes the complete-information offer (7.13)–(7.14),
  the `H`-type offers `(q_H, d_H)`, the seller holds the beliefs of Fig. 7.4 (offers violating
  (7.16) and the `L` offer are attributed to `L`-types, every other offer to `H`-types) and
  accepts by (7.7), is a perfect Bayesian equilibrium satisfying the intuitive criterion
  (`sepProfile_isPBE`, `sepProfile_satisfiesIC`).
* **T7.11, uniqueness.** With `m > 0`, every equilibrium satisfying the intuitive criterion is
  separating, the `L`-type makes the offer (7.13)–(7.14) and earns `u(q_L) − c(q_L)`, and the
  `H`-type's offer solves (7.15)–(7.16), so it earns the value of that problem
  (`outcome_of_satisfiesIC`); when (7.15)–(7.16) has a unique solution the equilibrium offers are
  unique (`offers_unique_of_satisfiesIC`).
* **Pareto selection** (p. 172). In every separating equilibrium (criterion or not) the `L`-type
  earns `u(q_L) − c(q_L)` and the `H`-type at most the value of (7.15)–(7.16)
  (`separating_UH_le`): the criterion selects the separating equilibrium best for both types.
* **Instantiation** with the offers of the module `SeparatingOffer`: `(q_H, d_H)` of
  (7.17)–(7.18) is the unique solution of (7.15)–(7.16) (`offerHsep_isHSolution`,
  `offerHsep_unique`) and differs from the `L` offer when `m > 0` (`offerHsep_ne`). Hence, for
  `m > 0`, the separating profile is an equilibrium satisfying the criterion
  (`separating_isPBE_satisfiesIC`), and every equilibrium satisfying the criterion has the offers
  `(q_L, d_L)` and `(q_H, d_H)` (`unique_IC_offers`). Instance: `sqrtGame_separating`.
-/

namespace NosalRocheteau.InformationInflation.SeparatingPBE

open NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.InformationInflation.SignallingGame SigGame
open NosalRocheteau.InformationInflation.NoPooling

variable (G : SigGame)

/-- Nosal and Rocheteau (2011), Ch 7, (7.13)–(7.14), p. 171: the `L`-type's complete-information
take-it-or-leave-it offer `(q_L, d_L) = (min(q*, c⁻¹(φ_L m)), c(q_L)/φ_L)` (Ch 4 core `offer`). -/
noncomputable def offerLci : ℝ × ℝ := offer G.P G.φL G.m

/-- Nosal and Rocheteau (2011), Ch 7, (7.14), p. 171: the seller's participation constraint binds
at the `L` offer, `c(q_L) = φ_L d_L`. -/
theorem c_offerLci : G.P.c (offerLci G).1 = G.φL * (offerLci G).2 := by
  unfold offerLci offer
  simp only
  field_simp [G.φL_pos.ne']

/-- Nosal and Rocheteau (2011), Ch 7, (7.13)–(7.14), p. 171: the `L` offer is an offer,
`q_L ≥ 0` and `0 ≤ d_L ≤ m`. -/
theorem offerLci_mem : offerLci G ∈ G.offers := by
  have hz : 0 ≤ G.φL * G.m := mul_nonneg G.φL_pos.le G.m_nonneg
  have hL := G.φL_pos
  refine ⟨tq_nonneg _, div_nonneg (G.P.c_nonneg (tq_nonneg _)) hL.le, ?_⟩
  change G.P.c (tq G.P (G.φL * G.m)) / G.φL ≤ G.m
  rw [div_le_iff₀ hL]
  have := c_tq_le (P := G.P) hz
  linarith

/-- Nosal and Rocheteau (2011), Ch 7, (7.12), p. 171: the `L` offer pays the `L`-type
`u(q_L) − φ_L d_L = u(q_L) − c(q_L)`. -/
theorem payoffL_offerLci : G.P.u (offerLci G).1 - G.φL * (offerLci G).2 = ciL G := by
  rw [← c_offerLci]; rfl

/-- Nosal and Rocheteau (2011), Ch 7, (7.15)–(7.16), p. 171: the feasible set of the `H`-type's
problem: offers with `c(q) ≤ φ_H d` (7.15) and `u(q) − φ_L d ≤ U_L^b = u(q_L) − c(q_L)` (7.16). -/
def hFeasible : Set (ℝ × ℝ) :=
  {o | o ∈ G.offers ∧ G.P.c o.1 ≤ G.φH * o.2 ∧ G.P.u o.1 - G.φL * o.2 ≤ ciL G}

/-- Nosal and Rocheteau (2011), Ch 7, (7.15), p. 171: the objective `u(q) − φ_H d`. -/
def hPayoff (o : ℝ × ℝ) : ℝ := G.P.u o.1 - G.φH * o.2

/-- Nosal and Rocheteau (2011), Ch 7, (7.15)–(7.16), p. 171: `o` solves the `H`-type's
problem. -/
def IsHSolution (o : ℝ × ℝ) : Prop :=
  o ∈ hFeasible G ∧ ∀ o' ∈ hFeasible G, hPayoff G o' ≤ hPayoff G o

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: the `L` offer is feasible for the `H` problem. -/
theorem offerLci_mem_hFeasible : offerLci G ∈ hFeasible G := by
  refine ⟨offerLci_mem G, ?_, (payoffL_offerLci G).le⟩
  rw [c_offerLci]
  exact mul_le_mul_of_nonneg_right G.φL_lt_φH.le (offerLci_mem G).2.1

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: the zero offer is feasible for the `H` problem. -/
theorem zero_mem_hFeasible : ((0 : ℝ), (0 : ℝ)) ∈ hFeasible G := by
  refine ⟨G.zero_mem_offers, by simp [G.P.c_zero], ?_⟩
  simpa [G.P.u_zero] using ciL_nonneg G

/-- Nosal and Rocheteau (2011), Ch 7, p. 171: an offer the `L`-seller accepts, `c(q) ≤ φ_L d`, is
feasible for the `H` problem. -/
theorem mem_hFeasible_of_c_le {o : ℝ × ℝ} (ho : o ∈ G.offers) (hc : G.P.c o.1 ≤ G.φL * o.2) :
    o ∈ hFeasible G :=
  ⟨ho, hc.trans (mul_le_mul_of_nonneg_right G.φL_lt_φH.le ho.2.1), le_ciL G ho hc⟩

variable {G}

/-- Nosal and Rocheteau (2011), Ch 7, (7.19), p. 173: the value of the `H` problem is
nonnegative. -/
theorem hPayoff_nonneg {oH : ℝ × ℝ} (hsol : IsHSolution G oH) : 0 ≤ hPayoff G oH := by
  have := hsol.2 _ (zero_mem_hFeasible G)
  simpa [hPayoff, G.P.u_zero] using this

/-- Nosal and Rocheteau (2011), Ch 7, (7.19), p. 173: with `m > 0` the value of the `H` problem
is strictly positive, and its solution has `q_H > 0`. -/
theorem hPayoff_pos {oH : ℝ × ℝ} (hm : 0 < G.m) (hsol : IsHSolution G oH) :
    0 < hPayoff G oH ∧ 0 < oH.1 := by
  obtain ⟨o, ho, -, hc, hu⟩ := G.exists_offer_strict hm
  have hle := hsol.2 o (mem_hFeasible_of_c_le G ho hc.le)
  have hpos : 0 < hPayoff G oH := by unfold hPayoff at hle ⊢; linarith
  refine ⟨hpos, ?_⟩
  rcases hsol.1.1.1.lt_or_eq with h | h
  · exact h
  · exfalso
    unfold hPayoff at hpos
    rw [← h, G.P.u_zero] at hpos
    have := mul_nonneg G.φH_pos.le hsol.1.1.2.1
    linarith

variable (G)

/-- Nosal and Rocheteau (2011), Ch 7, p. 172 and Fig. 7.4: the belief system. The `L` offer is
attributed to `L`-types (Bayes' rule), as is every offer violating (7.16),
`u(q) − φ_L d > U_L^b`; every other offer is attributed to `H`-types. -/
noncomputable def sepBel (o : ℝ × ℝ) : ℝ :=
  open Classical in
  if o = offerLci G then 0 else if ciL G < G.P.u o.1 - G.φL * o.2 then 0 else 1

/-- Nosal and Rocheteau (2011), Ch 7, pp. 171–172: the separating profile: the `L`-type offers
(7.13)–(7.14), the `H`-type offers `oH`, beliefs of Fig. 7.4, acceptance set (7.7). -/
noncomputable def sepProfile (oH : ℝ × ℝ) : Profile where
  offerL := offerLci G
  offerH := oH
  acc := G.acceptSet (sepBel G)
  bel := sepBel G

variable {G}

/-- Nosal and Rocheteau (2011), Ch 7, Fig. 7.4: the beliefs are `0` or `1`. -/
theorem sepBel_zero_or_one (o : ℝ × ℝ) : sepBel G o = 0 ∨ sepBel G o = 1 := by
  unfold sepBel
  split_ifs <;> simp

/-- Nosal and Rocheteau (2011), Ch 7, Fig. 7.4: an offer accepted under the beliefs of Fig. 7.4
other than the `L` offer satisfies (7.15)–(7.16). -/
theorem mem_hFeasible_of_accepted {o : ℝ × ℝ} (ha : o ∈ G.acceptSet (sepBel G)) :
    o ∈ hFeasible G := by
  obtain ⟨ho, hg⟩ := ha
  unfold sellerGain sepBel at hg
  by_cases h1 : o = offerLci G
  · rw [h1]; exact offerLci_mem_hFeasible G
  · by_cases h2 : ciL G < G.P.u o.1 - G.φL * o.2
    · simp only [h1, h2, ↓reduceIte, G.postVal_zero] at hg
      exact absurd (le_ciL G ho (by linarith)) (not_le.mpr h2)
    · simp only [h1, h2, ↓reduceIte, G.postVal_one] at hg
      exact ⟨ho, by linarith, not_lt.mp h2⟩

/-- Nosal and Rocheteau (2011), Ch 7, T7.11, pp. 171–172: for a solution `(q_H, d_H)` of
(7.15)–(7.16) different from the `L` offer, the separating profile is a perfect Bayesian
equilibrium. -/
theorem sepProfile_isPBE {oH : ℝ × ℝ} (hsol : IsHSolution G oH) (hne : oH ≠ offerLci G) :
    G.IsPBE (sepProfile G oH) := by
  have hbelH : sepBel G oH = 1 := by
    unfold sepBel
    simp only [hne, ↓reduceIte, not_lt.mpr hsol.1.2.2]
  have hbelL : sepBel G (offerLci G) = 0 := by unfold sepBel; simp
  have haccL : offerLci G ∈ G.acceptSet (sepBel G) := by
    refine ⟨offerLci_mem G, ?_⟩
    unfold sellerGain
    rw [hbelL, G.postVal_zero, c_offerLci]
    simp
  have haccH : oH ∈ G.acceptSet (sepBel G) := by
    refine ⟨hsol.1.1, ?_⟩
    unfold sellerGain
    rw [hbelH, G.postVal_one]
    linarith [hsol.1.2.1]
  refine
    { offerL_mem := offerLci_mem G
      offerH_mem := hsol.1.1
      bel_nonneg := fun o => by
        change 0 ≤ sepBel G o
        rcases sepBel_zero_or_one (G := G) o with h | h <;> simp [h]
      bel_le_one := fun o => by
        change sepBel G o ≤ 1
        rcases sepBel_zero_or_one (G := G) o with h | h <;> simp [h]
      seller := G.acceptSet_sellerRational _
      optL := ?_
      optH := ?_
      bayes_pool := fun h => absurd h.symm hne
      bayes_sepL := fun _ => hbelL
      bayes_sepH := fun _ => hbelH }
  · intro o ho
    change G.buyerPayoff false (G.acceptSet (sepBel G)) o ≤
      G.buyerPayoff false (G.acceptSet (sepBel G)) (offerLci G)
    rw [G.buyerPayoff_of_mem haccL, val_false, payoffL_offerLci]
    by_cases ha : o ∈ G.acceptSet (sepBel G)
    · rw [G.buyerPayoff_of_mem ha, val_false]
      exact (mem_hFeasible_of_accepted ha).2.2
    · rw [G.buyerPayoff_of_notMem ha]; exact ciL_nonneg G
  · intro o ho
    change G.buyerPayoff true (G.acceptSet (sepBel G)) o ≤
      G.buyerPayoff true (G.acceptSet (sepBel G)) oH
    rw [G.buyerPayoff_of_mem haccH, val_true]
    by_cases ha : o ∈ G.acceptSet (sepBel G)
    · rw [G.buyerPayoff_of_mem ha, val_true]
      exact hsol.2 o (mem_hFeasible_of_accepted ha)
    · rw [G.buyerPayoff_of_notMem ha]; exact hPayoff_nonneg hsol

/-- Nosal and Rocheteau (2011), Ch 7, T7.11, p. 172: the equilibrium payoffs of the separating
profile are `U_L^b = u(q_L) − c(q_L)` and `U_H^b = u(q_H) − φ_H d_H`. -/
theorem sepProfile_payoffs {oH : ℝ × ℝ} (hsol : IsHSolution G oH) (hne : oH ≠ offerLci G) :
    G.UL (sepProfile G oH) = ciL G ∧ G.UH (sepProfile G oH) = hPayoff G oH := by
  have hpbe := sepProfile_isPBE hsol hne
  refine ⟨UL_eq_ciL_of_separating hpbe (Ne.symm hne), ?_⟩
  have hbelH : sepBel G oH = 1 := by
    unfold sepBel
    simp only [hne, ↓reduceIte, not_lt.mpr hsol.1.2.2]
  have haccH : oH ∈ G.acceptSet (sepBel G) := by
    refine ⟨hsol.1.1, ?_⟩
    unfold sellerGain
    rw [hbelH, G.postVal_one]
    linarith [hsol.1.2.1]
  change G.buyerPayoff true (G.acceptSet (sepBel G)) oH = _
  rw [G.buyerPayoff_of_mem haccH, val_true]
  rfl

/-- Nosal and Rocheteau (2011), Ch 7, T7.11, p. 172: the separating equilibrium satisfies the
intuitive criterion: an offer satisfying (7.9)–(7.11) would be feasible for (7.15)–(7.16) with
a higher value. -/
theorem sepProfile_satisfiesIC {oH : ℝ × ℝ} (hsol : IsHSolution G oH)
    (hne : oH ≠ offerLci G) : G.SatisfiesIC (sepProfile G oH) := by
  obtain ⟨hUL, hUH⟩ := sepProfile_payoffs hsol hne
  rintro o ⟨ho, -, -, h9, h10, h11⟩
  rw [hUH] at h9
  rw [hUL] at h10
  have := hsol.2 o ⟨ho, by linarith, h10.le⟩
  unfold hPayoff at this h9
  linarith

variable {σ : Profile}

/-- Nosal and Rocheteau (2011), Ch 7, p. 172: in every separating equilibrium (whether or not it
satisfies the intuitive criterion) the `H`-type's offer, if accepted, solves the constraints
(7.15)–(7.16), and `U_H^b` is at most the value of the `H` problem: the criterion selects the
separating equilibrium that is best for both types. -/
theorem separating_UH_le {oH : ℝ × ℝ} (hsol : IsHSolution G oH) (h : G.IsPBE σ)
    (hsep : σ.offerL ≠ σ.offerH) : G.UL σ = ciL G ∧ G.UH σ ≤ hPayoff G oH := by
  have hUL := UL_eq_ciL_of_separating h hsep
  refine ⟨hUL, ?_⟩
  unfold UH
  by_cases ha : σ.offerH ∈ σ.acc
  · rw [G.buyerPayoff_of_mem ha, val_true]
    have hopt := h.optL _ h.offerH_mem
    rw [G.buyerPayoff_of_mem ha, val_false] at hopt
    unfold UL at hUL
    rw [hUL] at hopt
    exact hsol.2 _ ⟨h.offerH_mem, h.c_le_of_mem_acc ha, hopt⟩
  · rw [G.buyerPayoff_of_notMem ha]; exact hPayoff_nonneg hsol

/-- Nosal and Rocheteau (2011), Ch 7, T7.11, pp. 169–172 (uniqueness): with `m > 0`, every
equilibrium satisfying the intuitive criterion is separating, the `L`-type makes the offer
(7.13)–(7.14) and earns `u(q_L) − c(q_L)`, and the `H`-type's offer solves (7.15)–(7.16). -/
theorem outcome_of_satisfiesIC {oH : ℝ × ℝ} (hm : 0 < G.m) (hsol : IsHSolution G oH)
    (h : G.IsPBE σ) (hIC : G.SatisfiesIC σ) :
    σ.offerL ≠ σ.offerH ∧ σ.offerL = offerLci G ∧ G.UL σ = ciL G ∧
      G.UH σ = hPayoff G oH ∧ IsHSolution G σ.offerH := by
  have hsep : σ.offerL ≠ σ.offerH := fun hp => no_pooling_of_m_pos hm h hp hIC
  obtain ⟨hUL, hUHle⟩ := separating_UH_le hsol h hsep
  have haccH := h.offerH_mem_acc hm
  have hUHe : G.UH σ = hPayoff G σ.offerH := by
    unfold UH; rw [G.buyerPayoff_of_mem haccH, val_true]; rfl
  have hfeasH : σ.offerH ∈ hFeasible G := by
    have hopt := h.optL _ h.offerH_mem
    rw [G.buyerPayoff_of_mem haccH, val_false] at hopt
    have hUL' := hUL
    unfold UL at hUL'
    rw [hUL'] at hopt
    exact ⟨h.offerH_mem, h.c_le_of_mem_acc haccH, hopt⟩
  have hUHeq : G.UH σ = hPayoff G oH := by
    refine le_antisymm hUHle (not_lt.mp fun hlt => ?_)
    obtain ⟨-, hq⟩ := hPayoff_pos hm hsol
    obtain ⟨a, ha0, haq, hclose⟩ := exists_u_close_below G.P hq (sub_pos.mpr hlt)
    obtain ⟨qt, hqt, hqtn⟩ := ((Set.Ioo_infinite haq).sdiff
      (Set.toFinite ({σ.offerL.1, σ.offerH.1} : Set ℝ))).nonempty
    have hqt0 : 0 ≤ qt := ha0.trans hqt.1.le
    have hu := hclose qt hqt.1 hqt.2
    have hustr : G.P.u qt < G.P.u oH.1 :=
      G.P.u_strictMonoOn (Set.mem_Ici.mpr hqt0) (Set.mem_Ici.mpr hq.le) hqt.2
    have hcmono : G.P.c qt ≤ G.P.c oH.1 := G.P.c_strictMonoOn.monotoneOn
      (Set.mem_Ici.mpr hqt0) (Set.mem_Ici.mpr hq.le) hqt.2.le
    have hmemH := hsol.1
    refine hIC (qt, oH.2) ⟨⟨hqt0, hmemH.1.2.1, hmemH.1.2.2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro he
      exact hqtn (Or.inl (congrArg Prod.fst he))
    · intro he
      exact hqtn (Or.inr (congrArg Prod.fst he))
    · unfold hPayoff at hu
      simp only
      linarith
    · simp only
      rw [hUL]
      linarith [hmemH.2.2]
    · simp only
      linarith [hmemH.2.1]
  refine ⟨hsep, offerL_eq_of_separating hm h hsep, hUL, hUHeq, hfeasH, fun o' ho' => ?_⟩
  rw [← hUHe, hUHeq]
  exact hsol.2 o' ho'

/-- Nosal and Rocheteau (2011), Ch 7, T7.11, pp. 171–173: with `m > 0`, if the `H` problem
(7.15)–(7.16) has a unique solution `(q_H, d_H)`, every equilibrium satisfying the intuitive
criterion has the offers `(q_L, d_L)` of (7.13)–(7.14) and `(q_H, d_H)`. -/
theorem offers_unique_of_satisfiesIC {oH : ℝ × ℝ} (hm : 0 < G.m) (hsol : IsHSolution G oH)
    (huniq : ∀ o, IsHSolution G o → o = oH) (h : G.IsPBE σ) (hIC : G.SatisfiesIC σ) :
    σ.offerL = offerLci G ∧ σ.offerH = oH := by
  obtain ⟨-, hL, -, -, hH⟩ := outcome_of_satisfiesIC hm hsol h hIC
  exact ⟨hL, huniq _ hH⟩

variable (G)

/-- Nosal and Rocheteau (2011), Ch 7, (7.17)–(7.18), pp. 172–173: the `H`-type's separating
offer `(q_H, d_H)` (module `SeparatingOffer`). -/
noncomputable def offerHsep : ℝ × ℝ :=
  (SeparatingOffer.qH G.P G.φL G.φH G.m, SeparatingOffer.dH G.P G.φL G.φH G.m)

/-- Nosal and Rocheteau (2011), Ch 7, (7.15)–(7.16), p. 171: the feasible set `hFeasible` is the
set `HSet` of the module `SeparatingOffer`. -/
theorem hFeasible_eq : hFeasible G = SeparatingOffer.HSet G.P G.φL G.φH G.m := by
  ext o
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨⟨h1, h2, h3, h4⟩, h5⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨⟨h1, h2, h3⟩, h4, h5⟩

/-- Nosal and Rocheteau (2011), Ch 7, (7.15)–(7.19), pp. 171–173: `(q_H, d_H)` solves the
`H`-type's problem. -/
theorem offerHsep_isHSolution : IsHSolution G (offerHsep G) := by
  have hL := G.φL_pos
  have hLH := G.φL_lt_φH.le
  have hm := G.m_nonneg
  refine ⟨?_, fun o ho => ?_⟩
  · rw [hFeasible_eq]; exact SeparatingOffer.offerH_mem hL hLH hm
  · rw [hFeasible_eq] at ho
    exact SeparatingOffer.offerH_isMaxOn hL hLH hm ho

/-- Nosal and Rocheteau (2011), Ch 7, pp. 172–173: `(q_H, d_H)` is the unique solution of the
`H`-type's problem (7.15)–(7.16). -/
theorem offerHsep_unique {o : ℝ × ℝ} (ho : IsHSolution G o) : o = offerHsep G := by
  have hmem := ho.1
  rw [hFeasible_eq] at hmem
  exact SeparatingOffer.offerH_unique G.φL_pos G.φL_lt_φH G.m_nonneg hmem
    (ho.2 _ (offerHsep_isHSolution G).1)

/-- Nosal and Rocheteau (2011), Ch 7, p. 173: with `m > 0` the offers separate,
`(q_H, d_H) ≠ (q_L, d_L)`, since `d_H < d_L`. -/
theorem offerHsep_ne (hm : 0 < G.m) : offerHsep G ≠ offerLci G := by
  intro he
  have h2 := congrArg Prod.snd he
  have := (SeparatingOffer.dH_lt_dL (P := G.P) G.φL_pos G.φL_lt_φH hm).1
  exact absurd h2 (ne_of_lt this)

/-- Nosal and Rocheteau (2011), Ch 7, T7.11, pp. 171–172: with `m > 0`, the `L`-type offering
`(q_L, d_L)` of (7.13)–(7.14), the `H`-type offering `(q_H, d_H)` of (7.17)–(7.18), beliefs of
Fig. 7.4 and acceptance set (7.7) form a perfect Bayesian equilibrium that satisfies the
intuitive criterion, with payoffs `U_L^b = u(q_L) − c(q_L)` and `U_H^b = u(q_H) − φ_H d_H`. -/
theorem separating_isPBE_satisfiesIC (hm : 0 < G.m) :
    G.IsPBE (sepProfile G (offerHsep G)) ∧ G.SatisfiesIC (sepProfile G (offerHsep G)) ∧
      G.UL (sepProfile G (offerHsep G)) = ciL G ∧
        G.UH (sepProfile G (offerHsep G)) = hPayoff G (offerHsep G) :=
  ⟨sepProfile_isPBE (offerHsep_isHSolution G) (offerHsep_ne G hm),
    sepProfile_satisfiesIC (offerHsep_isHSolution G) (offerHsep_ne G hm),
    sepProfile_payoffs (offerHsep_isHSolution G) (offerHsep_ne G hm)⟩

variable {G}

/-- Nosal and Rocheteau (2011), Ch 7, T7.11, pp. 169–173 (uniqueness): with `m > 0` every
perfect Bayesian equilibrium satisfying the intuitive criterion has the `L` offer (7.13)–(7.14)
and the `H` offer (7.17)–(7.18). -/
theorem unique_IC_offers (hm : 0 < G.m) (h : G.IsPBE σ) (hIC : G.SatisfiesIC σ) :
    σ.offerL = offerLci G ∧ σ.offerH = offerHsep G :=
  offers_unique_of_satisfiesIC hm (offerHsep_isHSolution G) (fun _ ho => offerHsep_unique G ho)
    h hIC

/-- Nosal and Rocheteau (2011), Ch 7, pp. 171–174, instance `u = 2√q`, `c = q`, `φ_L = 1`,
`φ_H = 2`, `m = 1`: the separating equilibrium exists and satisfies the intuitive criterion. -/
theorem sqrtGame_separating :
    sqrtGame.IsPBE (sepProfile sqrtGame (offerHsep sqrtGame)) ∧
      sqrtGame.SatisfiesIC (sepProfile sqrtGame (offerHsep sqrtGame)) := by
  have hm : (0 : ℝ) < sqrtGame.m := by change (0 : ℝ) < 1; norm_num
  obtain ⟨h1, h2, -⟩ := separating_isPBE_satisfiesIC sqrtGame hm
  exact ⟨h1, h2⟩

end NosalRocheteau.InformationInflation.SeparatingPBE

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Equilibrium under asymmetric information

Nosal and Rocheteau (2011), Chapter 7, Section 7.3 "Equilibrium under Asymmetric Information",
pp. 174–177, eqs. (7.21)–(7.29).

Write `k = γ̲/γ̄ = φ_L/φ_H ∈ (0, 1)` and `q_H = q_H(q_L)` for the H quantity of the separating
offer (`qHof`), the root of (7.22) `u(q_H) − k c(q_H) = u(q_L) − c(q_L)`.
Under `DMPrefs.Smooth`:

* **Implicit function (7.26).** `q_H` is continuous on `[0, q*]` (`qHof_continuousOn`),
  strictly increasing (`qHof_strictMonoOn`) and differentiable at every `q_L ∈ (0, q*]` with
  `dq_H/dq_L = (u'(q_L) − c'(q_L))/(u'(q_H) − k c'(q_H)) ≥ 0` (`hasDerivAt_qHof`, `dqH_nonneg`).
* **Marginal surpluses (7.24)–(7.25), (7.29).** `S_L' = u'(q_L) − c'(q_L) ≥ 0` and
  `dS_H/dq_L = R(q_H) S_L'` with `R(q) = (u'(q) − c'(q))/(u'(q) − k c'(q))`
  (`hasDerivAt_SL`, `hasDerivAt_SH`, `Rfun`). **Printed error (pp. 176–177):** the left sides of
  (7.25) and (7.29) are printed `dS_H/dq_H`; the derivative with respect to `q_H` is
  `u'(q_H) − c'(q_H)`, which differs from the right side, e.g. at `q_L = q*` where the right side
  is `0` (`printed_725_false`, instance `sqrtLinear_printed_725_false`). `R ∈ [0, 1)` and
  `R > 0` below `q*` (`Rfun_nonneg`, `Rfun_lt_one`, `Rfun_pos`), so `S_H' ≤ S_L'`, strictly iff
  `q_L < q*` (`SH_deriv_le`, `SH_deriv_lt_iff`). Both surpluses are increasing in `q_L`, strictly on
  `[0, q*]` (`SL_strictMonoOn`, `SH_strictMonoOn`).
* **The buyer's problem (7.21)–(7.23), (7.27).** The CM objective in money (7.21) is `β` times
  (7.23) in real balances `z = φ_{t−1} m` (`obj721_eq`); on `[0, γ̄ c(q*)]`, (7.23) at
  `z = γ̄ c(q_L)` is (7.27) (`obj723_eq_obj727`), and beyond, (7.23) is strictly lower when
  `ı̂ > 0` (`obj723_lt_of_gt`). **Concavity of (7.27)** (a gap: the book's argument needs `R`
  antitone, `Rfun_antitoneOn`): `S_H(q_L)` is concave on `[0, q*]` (`SH_concaveOn`) and the
  objective is strictly concave (`obj727_strictConcaveOn`). **Printed error (p. 174):** the
  display before (7.21) omits the resale value `φᵉ m` of unmatched buyers' money, so for
  `σ < 1` it is not (7.21) (`obj721_eq_obj174_add`, `printed_174_ne`,
  `sqrtLinear_printed_174_ne`); (7.21) itself is correct.
* **First-order condition (7.28).** Its right side tends to `+∞` as `q_L → 0⁺` (this needs
  `u'(0) = ∞`) and is `0` at `q*` (`tendsto_rhs728`, `rhs728_qstar`), and is strictly decreasing
  (`rhs728_strictAntiOn`). For `ı̂ > 0`, (7.28) has exactly one root in `(0, q*)` (Darboux's
  theorem applied to the derivative of (7.27): `rhs728_existsUnique`), and `q_L` solves (7.27)
  iff it is that root (`obj727_isMaxOn_iff`), the unique maximiser (`obj727_existsUnique`). For
  `ı̂ = 0`, `q*` is the unique maximiser (`obj727_isMaxOn_zero_iff`). The equilibrium quantity is
  `qLeq` (`qLeq_spec`), real balances solve (7.23) iff `z = γ̄ c(q_L)` (`obj723_isMaxOn_iff`),
  and market clearing gives `φ_{t−1} = γ̄ c(q_L)/M` (`phi_eq`).
-/

namespace NosalRocheteau.InformationInflation.SignallingEquilibrium

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.InformationInflation.SeparatingOffer
open NosalRocheteau.InformationInflation.Uninformed

variable {P : DMPrefs} {k : ℝ}

/-! ### Smoothness facts -/

/-- Nosal and Rocheteau (2011), (7.24), p. 176: `u'(q) − c'(q) = c'(q) (u'(q)/c'(q) − 1)`. -/
theorem deriv_sub_eq (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    deriv P.u q - deriv P.c q = deriv P.c q * (ratio P q - 1) := by
  have := (hS.deriv_c_pos hq).ne'
  rw [ratio]
  field_simp

/-- Nosal and Rocheteau (2011), (7.24), p. 176: `u'/c' ≥ 1` on `(0, q*]`. -/
theorem one_le_ratio (hS : P.Smooth) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ P.qstar) : 1 ≤ ratio P q := by
  rcases hq.lt_or_eq with h | h
  · exact (one_lt_ratio hS hq0 h).le
  · rw [h, ratio_qstar hS]

/-- Nosal and Rocheteau (2011), (7.24), p. 176: `u'(q) − c'(q) ≥ 0` on `(0, q*]`. -/
theorem deriv_sub_nonneg (hS : P.Smooth) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ P.qstar) :
    0 ≤ deriv P.u q - deriv P.c q := by
  rw [deriv_sub_eq hS hq0]
  exact mul_nonneg (hS.deriv_c_pos hq0).le (by linarith [one_le_ratio hS hq0 hq])

/-- Nosal and Rocheteau (2011), (7.24), p. 176: `u'(q) − c'(q) > 0` on `(0, q*)`. -/
theorem deriv_sub_pos (hS : P.Smooth) {q : ℝ} (hq0 : 0 < q) (hq : q < P.qstar) :
    0 < deriv P.u q - deriv P.c q := by
  rw [deriv_sub_eq hS hq0]
  exact mul_pos (hS.deriv_c_pos hq0) (by linarith [one_lt_ratio hS hq0 hq])

/-- Nosal and Rocheteau (2011), (7.24), p. 176: `u'(q*) − c'(q*) = 0`. -/
theorem deriv_sub_qstar (hS : P.Smooth) : deriv P.u P.qstar - deriv P.c P.qstar = 0 := by
  rw [hS.deriv_u_qstar, sub_self]

/-- Nosal and Rocheteau (2011), p. 177: `u'(q)/c'(q) → ∞` as `q → 0⁺` (from `u'(0) = ∞`). -/
theorem tendsto_ratio (hS : P.Smooth) : Tendsto (ratio P) (𝓝[>] 0) atTop := by
  have hc1 := hS.deriv_c_pos (by norm_num : (0 : ℝ) < 1)
  refine tendsto_atTop_mono' _ ?_ (hS.deriv_u_tendsto.atTop_div_const hc1)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
    hS.deriv_u_tendsto.eventually_gt_atTop 0] with q hq hu
  exact div_le_div_of_nonneg_left hu.le (hS.deriv_c_pos hq.1) (hS.deriv_c_mono hq.1 hq.2.le)

/-- Nosal and Rocheteau (2011), (7.24), p. 176: the match surplus has derivative `u' − c'` at
every `q > 0`. -/
theorem hasDerivAt_SL (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    HasDerivAt P.surplus (deriv P.u q - deriv P.c q) q :=
  (hS.u_differentiableAt q hq).hasDerivAt.sub (hS.c_differentiableAt q hq).hasDerivAt

/-- Nosal and Rocheteau (2011), (7.22), p. 175: `u − k c` has derivative `u' − k c'` at `q > 0`. -/
theorem hasDerivAt_lhs717 (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (lhs717 P k) (deriv P.u q - k * deriv P.c q) q :=
  (hS.u_differentiableAt q hq).hasDerivAt.sub
    ((hS.c_differentiableAt q hq).hasDerivAt.const_mul k)

/-- Nosal and Rocheteau (2011), (7.26), p. 176: for `k < 1`, `u'(q) − k c'(q) > 0` on `(0, q*]`. -/
theorem deriv_lhs717_pos (hS : P.Smooth) (hk : k < 1) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ P.qstar) :
    0 < deriv P.u q - k * deriv P.c q := by
  have h1 := deriv_sub_nonneg hS hq0 hq
  have h2 := hS.deriv_c_pos hq0
  nlinarith

/-! ### The inverse `hinv` and the implicit function `q_H(q_L)` -/

/-- Nosal and Rocheteau (2011), (7.22), p. 175: `hinv k` is monotone on the range
`[0, u(q*) − k c(q*)]`. -/
theorem hinv_monotoneOn (hk : k ≤ 1) :
    MonotoneOn (hinv P k) (Set.Icc 0 (lhs717 P k P.qstar)) := by
  intro x hx y hy hxy
  have sx := hinv_spec (P := P) hx
  have sy := hinv_spec (P := P) hy
  by_contra hlt
  have := lhs717_strictMonoOn hk sy.1 sx.1 (not_le.mp hlt)
  rw [sx.2, sy.2] at this
  linarith

/-- Nosal and Rocheteau (2011), (7.22), p. 175: `hinv k` maps `[0, u(q*) − k c(q*)]` onto
`[0, q*]`. -/
theorem hinv_image (hk : k ≤ 1) :
    hinv P k '' Set.Icc 0 (lhs717 P k P.qstar) = Set.Icc 0 P.qstar := by
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hinv_spec hy).1
  · intro hq
    refine ⟨lhs717 P k q, ⟨?_, ?_⟩, hinv_lhs717 hk hq⟩
    · rw [← lhs717_zero (P := P) (k := k)]
      exact (lhs717_strictMonoOn hk).monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ hq hq.1
    · exact (lhs717_strictMonoOn hk).monotoneOn hq ⟨P.qstar_pos.le, le_rfl⟩ hq.2

/-- Nosal and Rocheteau (2011), (7.22), p. 175: `hinv k` is continuous at every interior point of
its domain. -/
theorem hinv_continuousAt (hk : k ≤ 1) {y : ℝ} (hy : y ∈ Set.Ioo 0 (lhs717 P k P.qstar)) :
    ContinuousAt (hinv P k) y := by
  have hs := hinv_spec (P := P) (k := k) ⟨hy.1.le, hy.2.le⟩
  refine continuousAt_of_monotoneOn_of_image_mem_nhds (hinv_monotoneOn hk)
    (Icc_mem_nhds hy.1 hy.2) ?_
  rw [hinv_image hk]
  refine Icc_mem_nhds (lt_of_le_of_ne hs.1.1 ?_) (lt_of_le_of_ne hs.1.2 ?_)
  · intro h
    have h2 := hs.2
    rw [← h, lhs717_zero] at h2
    exact hy.1.ne h2
  · intro h
    have h2 := hs.2
    rw [h] at h2
    exact hy.2.ne' h2

/-- Nosal and Rocheteau (2011), (7.26), p. 176: for `k < 1`, `hinv k` is differentiable at every
interior point `y` with derivative `1/(u'(q) − k c'(q))`, `q = hinv k y`. -/
theorem hasDerivAt_hinv (hS : P.Smooth) (hk : k < 1) {y : ℝ}
    (hy : y ∈ Set.Ioo 0 (lhs717 P k P.qstar)) :
    HasDerivAt (hinv P k) (deriv P.u (hinv P k y) - k * deriv P.c (hinv P k y))⁻¹ y := by
  have hs := hinv_spec (P := P) (k := k) ⟨hy.1.le, hy.2.le⟩
  have hq0 : 0 < hinv P k y := by
    refine lt_of_le_of_ne hs.1.1 ?_
    intro h
    have h2 := hs.2
    rw [← h, lhs717_zero] at h2
    exact hy.1.ne h2
  refine HasDerivAt.of_local_left_inverse (hinv_continuousAt hk.le hy)
    (hasDerivAt_lhs717 hS hq0) (deriv_lhs717_pos hS hk hq0 hs.1.2).ne' ?_
  filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz
  exact (hinv_spec hz).2

/-- Nosal and Rocheteau (2011), (7.22), p. 175: for `k < 1` and `q_L ∈ [0, q*]`, the right
side `u(q_L) − c(q_L)` is strictly below `u(q*) − k c(q*)`. -/
theorem surplus_lt_lhs717 (hk : k < 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) :
    P.surplus qL < lhs717 P k P.qstar := by
  have h1 := P.qstar_isMaxOn (Set.mem_Ici.mpr hqL.1)
  rw [lhs717_eq]
  have := mul_pos (by linarith : 0 < 1 - k) (P.c_pos P.qstar_pos)
  change P.surplus qL ≤ P.surplus P.qstar at h1
  linarith

/-- Nosal and Rocheteau (2011), (7.22), p. 175: `u(q_L) − c(q_L)` is interior to the range of
`u − k c` for `q_L ∈ (0, q*]`, `k < 1`. -/
theorem surplus_mem_Ioo (hk : k < 1) {qL : ℝ} (hq0 : 0 < qL) (hq : qL ≤ P.qstar) :
    P.surplus qL ∈ Set.Ioo 0 (lhs717 P k P.qstar) :=
  ⟨P.surplus_pos hq0 (hq.trans_lt P.qstar_lt_qbar), surplus_lt_lhs717 hk ⟨hq0.le, hq⟩⟩

/-- Nosal and Rocheteau (2011), (7.26), p. 176: for `k < 1` and `q_L ∈ (0, q*]`,
`dq_H/dq_L = (u'(q_L) − c'(q_L))/(u'(q_H) − k c'(q_H))`. -/
theorem hasDerivAt_qHof (hS : P.Smooth) (hk : k < 1) {qL : ℝ} (hq0 : 0 < qL)
    (hq : qL ≤ P.qstar) :
    HasDerivAt (qHof P k) ((deriv P.u qL - deriv P.c qL) /
      (deriv P.u (qHof P k qL) - k * deriv P.c (qHof P k qL))) qL := by
  have h := (hasDerivAt_hinv hS hk (surplus_mem_Ioo hk hq0 hq)).comp qL (hasDerivAt_SL hS hq0)
  rw [div_eq_inv_mul]
  exact h

/-- Nosal and Rocheteau (2011), (7.26), p. 176: `dq_H/dq_L ≥ 0` on `(0, q*]`, and `= 0` at
`q_L = q*`. -/
theorem dqH_nonneg (hS : P.Smooth) (hk : k < 1) {qL : ℝ} (hq0 : 0 < qL) (hq : qL ≤ P.qstar) :
    0 ≤ (deriv P.u qL - deriv P.c qL) /
      (deriv P.u (qHof P k qL) - k * deriv P.c (qHof P k qL)) := by
  have hI := qHof_mem_Ioo hk ⟨hq0.le, hq⟩ hq0
  exact div_nonneg (deriv_sub_nonneg hS hq0 hq)
    (deriv_lhs717_pos hS hk hI.1 (hI.2.le.trans hq)).le

/-- Nosal and Rocheteau (2011), p. 176: `q_H(0) = 0`. -/
theorem qHof_zero (hk : k ≤ 1) : qHof P k 0 = 0 := by
  have := qHof_unique (P := P) (qL := 0) hk ⟨le_rfl, P.qstar_pos.le⟩ (by
    simp [P.u_zero, P.c_zero])
  exact this.symm

/-- Nosal and Rocheteau (2011), p. 176: `q_H` is strictly increasing in `q_L` on `[0, q*]`. -/
theorem qHof_strictMonoOn (hk : k ≤ 1) : StrictMonoOn (qHof P k) (Set.Icc 0 P.qstar) := by
  intro x hx y hy hxy
  have sx := qHof_spec (P := P) hk hx
  have sy := qHof_spec (P := P) hk hy
  have hS := P.surplus_strictMonoOn hx hy hxy
  by_contra hle
  have := (lhs717_strictMonoOn hk).monotoneOn sy.1 sx.1 (not_lt.mp hle)
  rw [sx.2, sy.2] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 176: for `k < 1`, `q_H` is continuous on `[0, q*]`. -/
theorem qHof_continuousOn (hS : P.Smooth) (hk : k < 1) :
    ContinuousOn (qHof P k) (Set.Icc 0 P.qstar) := by
  intro x hx
  rcases hx.1.lt_or_eq with h | h
  · exact (hasDerivAt_qHof hS hk h hx.2).continuousAt.continuousWithinAt
  · subst h
    rw [ContinuousWithinAt, qHof_zero hk.le]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact qHof_nonneg hk.le hy
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact qHof_le hk.le hy

/-! ### Marginal surpluses (7.24)–(7.26), (7.29) -/

/-- Nosal and Rocheteau (2011), (7.25), p. 176, and (7.29), p. 177: the factor
`R(q) = (u'(q) − c'(q))/(u'(q) − k c'(q))`, `k = γ̲/γ̄`. -/
noncomputable def Rfun (P : DMPrefs) (k q : ℝ) : ℝ :=
  (deriv P.u q - deriv P.c q) / (deriv P.u q - k * deriv P.c q)

/-- Nosal and Rocheteau (2011), (7.25), p. 176: `R(q) = (u'/c' − 1)/(u'/c' − k)`. -/
theorem Rfun_eq_ratio (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    Rfun P k q = (ratio P q - 1) / (ratio P q - k) := by
  have := (hS.deriv_c_pos hq).ne'
  rw [Rfun, ratio]
  field_simp

/-- Nosal and Rocheteau (2011), p. 177: `R(q) ≥ 0` on `(0, q*]` (`k < 1`). -/
theorem Rfun_nonneg (hS : P.Smooth) (hk : k < 1) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ P.qstar) :
    0 ≤ Rfun P k q :=
  div_nonneg (deriv_sub_nonneg hS hq0 hq) (deriv_lhs717_pos hS hk hq0 hq).le

/-- Nosal and Rocheteau (2011), p. 177: `R(q) > 0` on `(0, q*)` (`k < 1`). -/
theorem Rfun_pos (hS : P.Smooth) (hk : k < 1) {q : ℝ} (hq0 : 0 < q) (hq : q < P.qstar) :
    0 < Rfun P k q :=
  div_pos (deriv_sub_pos hS hq0 hq) (deriv_lhs717_pos hS hk hq0 hq.le)

/-- Nosal and Rocheteau (2011), p. 177: "the squared bracketed term … is less than one":
`R(q) < 1` on `(0, q*]` (`k < 1`). -/
theorem Rfun_lt_one (hS : P.Smooth) (hk : k < 1) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ P.qstar) :
    Rfun P k q < 1 := by
  have hd := deriv_lhs717_pos hS hk hq0 hq
  rw [Rfun, div_lt_one hd]
  have := hS.deriv_c_pos hq0
  nlinarith

/-- Nosal and Rocheteau (2011), p. 176 (the gap in the concavity argument): `R` is antitone on
`(0, q*]` because `u'/c'` is decreasing. -/
theorem Rfun_antitoneOn (hS : P.Smooth) (hk : k < 1) :
    AntitoneOn (Rfun P k) (Set.Ioc 0 P.qstar) := by
  intro x hx y hy hxy
  rw [Rfun_eq_ratio hS hx.1, Rfun_eq_ratio hS hy.1]
  have hrx := one_le_ratio hS hx.1 hx.2
  have hry := one_le_ratio hS hy.1 hy.2
  have hr : ratio P y ≤ ratio P x := (ratio_strictAntiOn hS).antitoneOn hx.1 hy.1 hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nosal and Rocheteau (2011), (7.24), p. 176: `S_L` is strictly increasing on `[0, q*]`. -/
theorem SL_strictMonoOn : StrictMonoOn P.surplus (Set.Icc 0 P.qstar) := P.surplus_strictMonoOn

/-- Nosal and Rocheteau (2011), (7.25), p. 175–176: `S_H(q_L) = u(q_H) − c(q_H)` is strictly
increasing in `q_L` on `[0, q*]`. -/
theorem SH_strictMonoOn (hk : k ≤ 1) :
    StrictMonoOn (fun qL => P.surplus (qHof P k qL)) (Set.Icc 0 P.qstar) := by
  intro x hx y hy hxy
  have h := qHof_strictMonoOn (P := P) hk hx hy hxy
  have sx := qHof_spec (P := P) hk hx
  have sy := qHof_spec (P := P) hk hy
  exact P.surplus_strictMonoOn sx.1 sy.1 h

/-- Nosal and Rocheteau (2011), (7.25), p. 176, and (7.29), p. 177, corrected: the derivative of
`S_H` with respect to `q_L` is `R(q_H)(u'(q_L) − c'(q_L))`. -/
theorem hasDerivAt_SH (hS : P.Smooth) (hk : k < 1) {qL : ℝ} (hq0 : 0 < qL)
    (hq : qL ≤ P.qstar) :
    HasDerivAt (fun x => P.surplus (qHof P k x))
      (Rfun P k (qHof P k qL) * (deriv P.u qL - deriv P.c qL)) qL := by
  have hI := qHof_mem_Ioo hk ⟨hq0.le, hq⟩ hq0
  have h := (hasDerivAt_SL hS hI.1).comp qL (hasDerivAt_qHof hS hk hq0 hq)
  refine h.congr_deriv ?_
  unfold Rfun
  ring

/-- Nosal and Rocheteau (2011), (7.25), p. 176, and (7.29), p. 177, **printed error**: the
printed left side `dS_H/dq_H` (the derivative of `u − c` at `q_H`) is not the right side
`R(q_H)(u'(q_L) − c'(q_L))`: at `q_L = q*` the right side is `0` while `u'(q_H) − c'(q_H) > 0`. -/
theorem printed_725_false (hS : P.Smooth) (hk : k < 1) :
    deriv P.surplus (qHof P k P.qstar) ≠
      Rfun P k (qHof P k P.qstar) * (deriv P.u P.qstar - deriv P.c P.qstar) := by
  have hI := qHof_mem_Ioo hk ⟨P.qstar_pos.le, le_rfl⟩ P.qstar_pos
  rw [deriv_sub_qstar hS, mul_zero, (hasDerivAt_SL hS hI.1).deriv]
  exact (deriv_sub_pos hS hI.1 hI.2).ne'

/-- Nosal and Rocheteau (2011), (7.25), p. 176, printed error, instance `u = 2√q`, `c = q`,
`γ̲/γ̄ = 1/2`: `dS_H/dq_H` differs from the printed right side at `q_L = q* = 1`. -/
theorem sqrtLinear_printed_725_false :
    deriv Examples.sqrtLinear.surplus (qHof Examples.sqrtLinear (1 / 2) Examples.sqrtLinear.qstar)
      ≠ Rfun Examples.sqrtLinear (1 / 2) (qHof Examples.sqrtLinear (1 / 2)
          Examples.sqrtLinear.qstar) *
        (deriv Examples.sqrtLinear.u Examples.sqrtLinear.qstar -
          deriv Examples.sqrtLinear.c Examples.sqrtLinear.qstar) :=
  printed_725_false Examples.sqrtLinear_smooth (by norm_num)

/-- Nosal and Rocheteau (2011), p. 177: `S_H' = R(q_H) S_L' ≤ S_L'` on `(0, q*]`. -/
theorem SH_deriv_le (hS : P.Smooth) (hk : k < 1) {qL : ℝ} (hq0 : 0 < qL) (hq : qL ≤ P.qstar) :
    Rfun P k (qHof P k qL) * (deriv P.u qL - deriv P.c qL) ≤ deriv P.u qL - deriv P.c qL := by
  have hI := qHof_mem_Ioo hk ⟨hq0.le, hq⟩ hq0
  have h1 := Rfun_lt_one hS hk hI.1 (hI.2.le.trans hq)
  have h2 := deriv_sub_nonneg hS hq0 hq
  nlinarith

/-- Nosal and Rocheteau (2011), p. 177: `S_H' < S_L'` iff `q_L < q*` (for `q_L ∈ (0, q*]`). -/
theorem SH_deriv_lt_iff (hS : P.Smooth) (hk : k < 1) {qL : ℝ} (hq0 : 0 < qL)
    (hq : qL ≤ P.qstar) :
    Rfun P k (qHof P k qL) * (deriv P.u qL - deriv P.c qL) < deriv P.u qL - deriv P.c qL ↔
      qL < P.qstar := by
  have hI := qHof_mem_Ioo hk ⟨hq0.le, hq⟩ hq0
  have h1 := Rfun_lt_one hS hk hI.1 (hI.2.le.trans hq)
  constructor
  · intro h
    refine lt_of_le_of_ne hq ?_
    rintro rfl
    rw [deriv_sub_qstar hS, mul_zero] at h
    exact lt_irrefl _ h
  · intro h
    have h2 := deriv_sub_pos hS hq0 h
    nlinarith

/-! ### Concavity of (7.27) -/

/-- Nosal and Rocheteau (2011), p. 176 (a gap: the book's "we can deduce" needs `R` antitone):
`S_H(q_L) = u(q_H(q_L)) − c(q_H(q_L))` is concave on `[0, q*]` for `k < 1`. -/
theorem SH_concaveOn (hS : P.Smooth) (hk : k < 1) :
    ConcaveOn ℝ (Set.Icc 0 P.qstar) (fun x => P.surplus (qHof P k x)) := by
  have hcont : ContinuousOn (fun x => P.surplus (qHof P k x)) (Set.Icc 0 P.qstar) :=
    P.surplus_continuousOn.comp (qHof_continuousOn hS hk)
      (fun x hx => Set.mem_Ici.mpr (qHof_nonneg hk.le hx))
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hcont ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_SH hS hk hx.1 hx.2.le).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_SH hS hk hx.1 hx.2.le).deriv, (hasDerivAt_SH hS hk hy.1 hy.2.le).deriv]
    have hIx := qHof_mem_Ioo hk ⟨hx.1.le, hx.2.le⟩ hx.1
    have hIy := qHof_mem_Ioo hk ⟨hy.1.le, hy.2.le⟩ hy.1
    have hq : qHof P k x ≤ qHof P k y :=
      (qHof_strictMonoOn hk.le).monotoneOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy
    have hR : Rfun P k (qHof P k y) ≤ Rfun P k (qHof P k x) :=
      Rfun_antitoneOn hS hk ⟨hIx.1, hIx.2.le.trans hx.2.le⟩ ⟨hIy.1, hIy.2.le.trans hy.2.le⟩ hq
    have hR0 := Rfun_nonneg hS hk hIy.1 (hIy.2.le.trans hy.2.le)
    have hSd : deriv P.u y - deriv P.c y ≤ deriv P.u x - deriv P.c x := by
      have hconc : ConcaveOn ℝ (Set.Ioi 0) P.surplus :=
        P.surplus_strictConcaveOn.concaveOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
      have := hconc.antitoneOn_deriv (fun z hz => (hasDerivAt_SL hS hz).differentiableAt)
        (Set.mem_Ioi.mpr hx.1) (Set.mem_Ioi.mpr hy.1) hxy
      rwa [(hasDerivAt_SL hS hx.1).deriv, (hasDerivAt_SL hS hy.1).deriv] at this
    have hSy := deriv_sub_nonneg hS hy.1 hy.2.le
    calc Rfun P k (qHof P k y) * (deriv P.u y - deriv P.c y)
        ≤ Rfun P k (qHof P k x) * (deriv P.u y - deriv P.c y) :=
          mul_le_mul_of_nonneg_right hR hSy
      _ ≤ Rfun P k (qHof P k x) * (deriv P.u x - deriv P.c x) :=
          mul_le_mul_of_nonneg_left hSd (hR0.trans hR)

/-! ### The buyer's problem (7.21)–(7.23), (7.27) -/

/-- Nosal and Rocheteau (2011), (7.27), p. 176: the buyer's objective as a choice of `q_L`,
`−ı̂ γ̄ c(q_L) + σ [α (u(q_L) − c(q_L)) + (1 − α)(u(q_H) − c(q_H))]`, `q_H = q_H(q_L)` from
(7.22) with `k = γ̲/γ̄`. -/
noncomputable def obj727 (P : DMPrefs) (σ α γL γH ih qL : ℝ) : ℝ :=
  -ih * (γH * P.c qL) + σ * (α * P.surplus qL + (1 - α) * P.surplus (qHof P (γL / γH) qL))

/-- Nosal and Rocheteau (2011), (7.27)–(7.28), p. 176: the derivative of the objective (7.27),
`−ı̂ γ̄ c'(q_L) + σ [α S_L' + (1 − α) R(q_H) S_L']`. -/
noncomputable def dobj727 (P : DMPrefs) (σ α γL γH ih qL : ℝ) : ℝ :=
  -ih * (γH * deriv P.c qL) + σ * (α * (deriv P.u qL - deriv P.c qL) +
    (1 - α) * (Rfun P (γL / γH) (qHof P (γL / γH) qL) * (deriv P.u qL - deriv P.c qL)))

/-- Nosal and Rocheteau (2011), (7.28), p. 176: the right side of (7.28),
`σ [(1 − α)(u'(q_H) − c'(q_H))/(γ̄ u'(q_H) − γ̲ c'(q_H)) + α/γ̄] (u'(q_L)/c'(q_L) − 1)`. -/
noncomputable def rhs728 (P : DMPrefs) (σ α γL γH qL : ℝ) : ℝ :=
  σ * ((1 - α) * ((deriv P.u (qHof P (γL / γH) qL) - deriv P.c (qHof P (γL / γH) qL)) /
    (γH * deriv P.u (qHof P (γL / γH) qL) - γL * deriv P.c (qHof P (γL / γH) qL))) + α / γH) *
    (ratio P qL - 1)

variable {σ α γL γH ih : ℝ}

/-- Nosal and Rocheteau (2011), p. 175: `k = γ̲/γ̄ < 1` for `0 < γ̲ < γ̄`. -/
theorem k_lt_one (hL : 0 < γL) (hLH : γL < γH) : γL / γH < 1 :=
  (div_lt_one (hL.trans hLH)).mpr hLH

/-- Nosal and Rocheteau (2011), (7.27), p. 176: under `DMPrefs.Smooth`, (7.27) has derivative
`dobj727` at every `q_L ∈ (0, q*]`. -/
theorem hasDerivAt_obj727 (hS : P.Smooth) (hL : 0 < γL) (hLH : γL < γH) {qL : ℝ}
    (hq0 : 0 < qL) (hq : qL ≤ P.qstar) :
    HasDerivAt (obj727 P σ α γL γH ih) (dobj727 P σ α γL γH ih qL) qL := by
  have h1 := ((hS.c_differentiableAt qL hq0).hasDerivAt.const_mul γH).const_mul (-ih)
  have h2 := hasDerivAt_SL hS hq0
  have h3 := hasDerivAt_SH hS (k_lt_one hL hLH) hq0 hq
  have := h1.add (((h2.const_mul α).add (h3.const_mul (1 - α))).const_mul σ)
  exact this

/-- Nosal and Rocheteau (2011), (7.28), p. 176:
`(u'(q) − c'(q))/(γ̄ u'(q) − γ̲ c'(q)) = R(q)/γ̄`. -/
theorem bracket_eq (hL : 0 < γL) (hLH : γL < γH) (q : ℝ) :
    (deriv P.u q - deriv P.c q) / (γH * deriv P.u q - γL * deriv P.c q) =
      Rfun P (γL / γH) q / γH := by
  have hH : 0 < γH := hL.trans hLH
  rw [Rfun, div_div]
  congr 1
  field_simp

/-- Nosal and Rocheteau (2011), (7.28), p. 176: the right side of (7.28) in terms of `R`,
`σ ((1 − α) R(q_H) + α)/γ̄ · (u'(q_L)/c'(q_L) − 1)`. -/
theorem rhs728_eq (hL : 0 < γL) (hLH : γL < γH) (qL : ℝ) :
    rhs728 P σ α γL γH qL =
      σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) qL) + α) / γH * (ratio P qL - 1) := by
  have hH : 0 < γH := hL.trans hLH
  rw [rhs728, bracket_eq hL hLH]
  field_simp

/-- Nosal and Rocheteau (2011), (7.27)–(7.28), p. 176: the derivative of (7.27) is
`γ̄ c'(q_L) (rhs(7.28) − ı̂)`, so (7.28) is the first-order condition of (7.27). -/
theorem dobj727_eq (hS : P.Smooth) (hL : 0 < γL) (hLH : γL < γH) {qL : ℝ} (hq0 : 0 < qL) :
    dobj727 P σ α γL γH ih qL = γH * deriv P.c qL * (rhs728 P σ α γL γH qL - ih) := by
  have hH : 0 < γH := hL.trans hLH
  rw [rhs728_eq hL hLH, dobj727, deriv_sub_eq hS hq0]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (7.28), p. 176: the first-order condition: for `q_L > 0`,
`dobj727 = 0` iff `ı̂ = rhs(7.28)`. -/
theorem dobj727_eq_zero_iff (hS : P.Smooth) (hL : 0 < γL) (hLH : γL < γH) {qL : ℝ}
    (hq0 : 0 < qL) : dobj727 P σ α γL γH ih qL = 0 ↔ ih = rhs728 P σ α γL γH qL := by
  rw [dobj727_eq hS hL hLH hq0]
  have h1 : γH * deriv P.c qL ≠ 0 := (mul_pos (hL.trans hLH) (hS.deriv_c_pos hq0)).ne'
  rw [mul_eq_zero, or_iff_right h1, sub_eq_zero, eq_comm]

/-- Nosal and Rocheteau (2011), p. 177: `rhs(7.28) ≥ σα/γ̄ (u'/c' − 1)` on `(0, q*]`. -/
theorem rhs728_ge (hS : P.Smooth) (hσ : 0 < σ) (hα1 : α ≤ 1) (hL : 0 < γL) (hLH : γL < γH)
    {qL : ℝ} (hq0 : 0 < qL) (hq : qL ≤ P.qstar) :
    σ * α / γH * (ratio P qL - 1) ≤ rhs728 P σ α γL γH qL := by
  have hH : 0 < γH := hL.trans hLH
  have hk := k_lt_one hL hLH
  have hI := qHof_mem_Ioo hk ⟨hq0.le, hq⟩ hq0
  have hR := Rfun_nonneg hS hk hI.1 (hI.2.le.trans hq)
  have hr := one_le_ratio hS hq0 hq
  rw [rhs728_eq hL hLH]
  have h1 : σ * α / γH ≤ σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) qL) + α) / γH := by
    apply div_le_div_of_nonneg_right _ hH.le
    have := mul_nonneg (by linarith : 0 ≤ 1 - α) hR
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 (by linarith)

/-- Nosal and Rocheteau (2011), p. 177: "the right side of (7.28) varies from `+∞` …": it tends
to `+∞` as `q_L → 0⁺` (this uses `u'(0) = ∞`, part of `DMPrefs.Smooth`; a gap in the book). -/
theorem tendsto_rhs728 (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) : Tendsto (rhs728 P σ α γL γH) (𝓝[>] 0) atTop := by
  have hH : 0 < γH := hL.trans hLH
  have h := (tendsto_atTop_add_const_right _ (-1) (tendsto_ratio hS)).const_mul_atTop
    (div_pos (mul_pos hσ hα0) hH)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [Ioo_mem_nhdsGT P.qstar_pos] with q hq
  have := rhs728_ge hS hσ hα1 hL hLH hq.1 hq.2.le
  rw [← sub_eq_add_neg]
  exact this

/-- Nosal and Rocheteau (2011), p. 177: "… to `0` as `q_L` varies to `q*`": `rhs(7.28) = 0` at
`q*`. -/
theorem rhs728_qstar (hS : P.Smooth) : rhs728 P σ α γL γH P.qstar = 0 := by
  rw [rhs728, ratio_qstar hS, sub_self, mul_zero]

/-- Nosal and Rocheteau (2011), p. 177: `rhs(7.28) > 0` on `(0, q*)`. -/
theorem rhs728_pos (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) {qL : ℝ} (hq0 : 0 < qL) (hq : qL < P.qstar) : 0 < rhs728 P σ α γL γH qL :=
  lt_of_lt_of_le (mul_pos (div_pos (mul_pos hσ hα0) (hL.trans hLH))
    (by linarith [one_lt_ratio hS hq0 hq])) (rhs728_ge hS hσ hα1 hL hLH hq0 hq.le)

/-- Nosal and Rocheteau (2011), p. 177: the right side of (7.28) is strictly decreasing on
`(0, q*]`, hence (7.28) has at most one root. -/
theorem rhs728_strictAntiOn (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) :
    StrictAntiOn (rhs728 P σ α γL γH) (Set.Ioc 0 P.qstar) := by
  have hH : 0 < γH := hL.trans hLH
  have hk := k_lt_one hL hLH
  intro x hx y hy hxy
  rw [rhs728_eq hL hLH, rhs728_eq hL hLH]
  have hIx := qHof_mem_Ioo hk ⟨hx.1.le, hx.2⟩ hx.1
  have hIy := qHof_mem_Ioo hk ⟨hy.1.le, hy.2⟩ hy.1
  have hq : qHof P (γL / γH) x ≤ qHof P (γL / γH) y :=
    (qHof_strictMonoOn hk.le).monotoneOn ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy.le
  have hR : Rfun P (γL / γH) (qHof P (γL / γH) y) ≤ Rfun P (γL / γH) (qHof P (γL / γH) x) :=
    Rfun_antitoneOn hS hk ⟨hIx.1, hIx.2.le.trans hx.2⟩ ⟨hIy.1, hIy.2.le.trans hy.2⟩ hq
  have hR0 := Rfun_nonneg hS hk hIy.1 (hIy.2.le.trans hy.2)
  have hr : ratio P y < ratio P x := ratio_strictAntiOn hS hx.1 hy.1 hxy
  have hry := one_le_ratio hS hy.1 hy.2
  have hF1 : σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) y) + α) / γH ≤
      σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) x) + α) / γH := by
    apply div_le_div_of_nonneg_right _ hH.le
    have := mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ 1 - α)
    nlinarith
  have hF1x : 0 < σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) x) + α) / γH := by
    have := mul_nonneg (by linarith : 0 ≤ 1 - α) (hR0.trans hR)
    positivity
  calc σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) y) + α) / γH * (ratio P y - 1)
      ≤ σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) x) + α) / γH * (ratio P y - 1) :=
        mul_le_mul_of_nonneg_right hF1 (by linarith)
    _ < σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) x) + α) / γH * (ratio P x - 1) :=
        mul_lt_mul_of_pos_left (by linarith) hF1x

/-- Nosal and Rocheteau (2011), (7.27), p. 176 (a gap): for `ı̂ ≥ 0`, `σ > 0`, `α ∈ (0, 1]`, the
objective (7.27) is strictly concave on `[0, q*]`. -/
theorem obj727_strictConcaveOn (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 ≤ ih) :
    StrictConcaveOn ℝ (Set.Icc 0 P.qstar) (obj727 P σ α γL γH ih) := by
  have hH : 0 < γH := hL.trans hLH
  have h1 : StrictConcaveOn ℝ (Set.Icc 0 P.qstar) (fun x => σ * α * P.surplus x) :=
    Examples.strictConcaveOn_const_mul (mul_pos hσ hα0)
      (P.surplus_strictConcaveOn.subset Set.Icc_subset_Ici_self (convex_Icc _ _))
  have h2 : ConcaveOn ℝ (Set.Icc 0 P.qstar)
      (fun x => σ * (1 - α) * P.surplus (qHof P (γL / γH) x)) :=
    (SH_concaveOn hS (k_lt_one hL hLH)).smul (mul_nonneg hσ.le (by linarith))
  have h3 : ConcaveOn ℝ (Set.Icc 0 P.qstar) (fun x => -(ih * γH * P.c x)) :=
    ((P.c_convexOn.smul (mul_nonneg hih hH.le)).subset Set.Icc_subset_Ici_self
      (convex_Icc _ _)).neg
  have := (h1.add_concaveOn h2).add_concaveOn h3
  refine this.congr (fun x _ => ?_)
  simp only [Pi.add_apply, obj727]
  ring

/-- Nosal and Rocheteau (2011), (7.28), p. 176: the first-order condition is sufficient: if
`q_L ∈ (0, q*)` solves (7.28), it maximises (7.27) on `[0, q*]` (`ı̂ ≥ 0`). -/
theorem obj727_isMaxOn_of_root (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 ≤ ih) {qL : ℝ} (hq : qL ∈ Set.Ioo 0 P.qstar)
    (hroot : ih = rhs728 P σ α γL γH qL) :
    IsMaxOn (obj727 P σ α γL γH ih) (Set.Icc 0 P.qstar) qL := by
  have hF : HasDerivAt (obj727 P σ α γL γH ih) 0 qL := by
    have := hasDerivAt_obj727 (σ := σ) (α := α) (ih := ih) hS hL hLH hq.1 hq.2.le
    rwa [(dobj727_eq_zero_iff hS hL hLH hq.1).mpr hroot] at this
  have hconc := (obj727_strictConcaveOn hS hσ hα0 hα1 hL hLH hih).concaveOn
  have hmem : qL ∈ Set.Icc 0 P.qstar := ⟨hq.1.le, hq.2.le⟩
  intro y hy
  change obj727 P σ α γL γH ih y ≤ obj727 P σ α γL γH ih qL
  rcases lt_trichotomy y qL with hlt | heq | hgt
  · have hs := hconc.le_slope_of_hasDerivAt hy hmem hlt hF
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
    linarith
  · rw [heq]
  · have hs := hconc.slope_le_of_hasDerivAt hmem hy hgt hF
    rw [slope_def_field] at hs
    have := (div_le_iff₀ (sub_pos.mpr hgt)).mp hs
    linarith

/-- Nosal and Rocheteau (2011), p. 177: for `ı̂ > 0`, (7.28) has a root in `(0, q*)` (by
Darboux's theorem for the derivative of (7.27), positive near `0` and negative at `q*`). -/
theorem exists_root728 (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 < ih) :
    ∃ qL ∈ Set.Ioo 0 P.qstar, ih = rhs728 P σ α γL γH qL := by
  have hH : 0 < γH := hL.trans hLH
  obtain ⟨a, ha1, ha2⟩ := ((tendsto_rhs728 (P := P) hS hσ hα0 hα1 hL hLH).eventually_gt_atTop
    ih |>.and (Ioo_mem_nhdsGT P.qstar_pos)).exists
  have hda : 0 < dobj727 P σ α γL γH ih a := by
    rw [dobj727_eq hS hL hLH ha2.1]
    exact mul_pos (mul_pos hH (hS.deriv_c_pos ha2.1)) (by linarith)
  have hdb : dobj727 P σ α γL γH ih P.qstar < 0 := by
    rw [dobj727_eq hS hL hLH P.qstar_pos, rhs728_qstar hS, zero_sub]
    have := mul_pos hH (hS.deriv_c_pos P.qstar_pos)
    nlinarith
  obtain ⟨x, hx, hx0⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt (f := obj727 P σ α γL γH ih)
    ha2.2.le (fun x hx => (hasDerivAt_obj727 hS hL hLH (ha2.1.trans_le hx.1)
      hx.2).hasDerivWithinAt) hda hdb
  refine ⟨x, ⟨ha2.1.trans hx.1, hx.2⟩, ?_⟩
  exact (dobj727_eq_zero_iff hS hL hLH (ha2.1.trans hx.1)).mp hx0

/-- Nosal and Rocheteau (2011), p. 177: "there is a unique `q_L` that solves (7.28)": for `ı̂ > 0`
exactly one root in `(0, q*)`. -/
theorem rhs728_existsUnique (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 < ih) :
    ∃! qL, qL ∈ Set.Ioo 0 P.qstar ∧ ih = rhs728 P σ α γL γH qL := by
  obtain ⟨x, hx, hr⟩ := exists_root728 (P := P) hS hσ hα0 hα1 hL hLH hih
  refine ⟨x, ⟨hx, hr⟩, fun y ⟨hy, hry⟩ => ?_⟩
  exact (rhs728_strictAntiOn hS hσ hα0 hα1 hL hLH).injOn ⟨hy.1, hy.2.le⟩ ⟨hx.1, hx.2.le⟩
    (hry.symm.trans hr)

/-- Nosal and Rocheteau (2011), (7.27)–(7.28), pp. 176–177: for `ı̂ > 0`, `q_L` solves (7.27)
on `[0, q*]` iff it is the root of (7.28) in `(0, q*)`. -/
theorem obj727_isMaxOn_iff (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 < ih) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) :
    IsMaxOn (obj727 P σ α γL γH ih) (Set.Icc 0 P.qstar) qL ↔
      qL ∈ Set.Ioo 0 P.qstar ∧ ih = rhs728 P σ α γL γH qL := by
  obtain ⟨x, hx, hr⟩ := exists_root728 (P := P) hS hσ hα0 hα1 hL hLH hih
  have hxmax := obj727_isMaxOn_of_root hS hσ hα0 hα1 hL hLH hih.le hx hr
  constructor
  · intro hmax
    have := (obj727_strictConcaveOn hS hσ hα0 hα1 hL hLH hih.le).eq_of_isMaxOn hmax hxmax hqL
      ⟨hx.1.le, hx.2.le⟩
    rw [this]
    exact ⟨hx, hr⟩
  · rintro ⟨hq, hroot⟩
    exact obj727_isMaxOn_of_root hS hσ hα0 hα1 hL hLH hih.le hq hroot

/-- Nosal and Rocheteau (2011), (7.27), p. 176: for `ı̂ > 0`, (7.27) has a unique maximiser on
`[0, q*]`. -/
theorem obj727_existsUnique (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 < ih) :
    ∃! qL, qL ∈ Set.Icc 0 P.qstar ∧ IsMaxOn (obj727 P σ α γL γH ih) (Set.Icc 0 P.qstar) qL := by
  obtain ⟨x, ⟨hx, hr⟩, hu⟩ := rhs728_existsUnique (P := P) hS hσ hα0 hα1 hL hLH hih
  refine ⟨x, ⟨⟨hx.1.le, hx.2.le⟩, obj727_isMaxOn_of_root hS hσ hα0 hα1 hL hLH hih.le hx hr⟩,
    fun y ⟨hy, hmax⟩ => hu y ((obj727_isMaxOn_iff hS hσ hα0 hα1 hL hLH hih hy).mp hmax)⟩

/-- Nosal and Rocheteau (2011), p. 184: at `ı̂ = 0`, `q*` is the unique maximiser of (7.27) on
`[0, q*]`. -/
theorem obj727_isMaxOn_zero_iff (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) :
    IsMaxOn (obj727 P σ α γL γH 0) (Set.Icc 0 P.qstar) qL ↔ qL = P.qstar := by
  have hk := (k_lt_one hL hLH).le
  have hmono : StrictMonoOn (obj727 P σ α γL γH 0) (Set.Icc 0 P.qstar) := by
    intro x hx y hy hxy
    have h1 := P.surplus_strictMonoOn hx hy hxy
    have h2 := (SH_strictMonoOn (P := P) hk).monotoneOn hx hy hxy.le
    simp only [obj727, neg_zero, zero_mul, zero_add]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - α)
    have h4 := mul_lt_mul_of_pos_left h1 hα0
    nlinarith
  have hq : P.qstar ∈ Set.Icc 0 P.qstar := ⟨P.qstar_pos.le, le_rfl⟩
  constructor
  · intro hmax
    by_contra hne
    have := hmono hqL hq (lt_of_le_of_ne hqL.2 hne)
    exact absurd (hmax hq) (not_le.mpr this)
  · rintro rfl y hy
    exact hmono.monotoneOn hy hq hy.2

open Classical in
/-- Nosal and Rocheteau (2011), (7.28), p. 177: the equilibrium L quantity, the root of (7.28)
in `(0, q*)` (`q*` when there is none, which is the case `ı̂ ≤ 0`). -/
noncomputable def qLeq (P : DMPrefs) (σ α γL γH ih : ℝ) : ℝ :=
  if h : ∃ q, q ∈ Set.Ioo 0 P.qstar ∧ ih = rhs728 P σ α γL γH q then h.choose else P.qstar

/-- Nosal and Rocheteau (2011), (7.28), p. 177: for `ı̂ > 0`, `q_L ∈ (0, q*)` solves (7.28). -/
theorem qLeq_spec (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) (hih : 0 < ih) :
    qLeq P σ α γL γH ih ∈ Set.Ioo 0 P.qstar ∧ ih = rhs728 P σ α γL γH (qLeq P σ α γL γH ih) := by
  have h : ∃ q, q ∈ Set.Ioo 0 P.qstar ∧ ih = rhs728 P σ α γL γH q := by
    obtain ⟨x, hx, hr⟩ := exists_root728 (P := P) hS hσ hα0 hα1 hL hLH hih
    exact ⟨x, hx, hr⟩
  simp only [qLeq, h, ↓reduceDIte]
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), p. 184: for `ı̂ ≤ 0` (7.28) has no root in `(0, q*)` and
`q_L = q*`. -/
theorem qLeq_of_nonpos (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : ih ≤ 0) : qLeq P σ α γL γH ih = P.qstar := by
  have h : ¬ ∃ q, q ∈ Set.Ioo 0 P.qstar ∧ ih = rhs728 P σ α γL γH q := by
    rintro ⟨q, hq, hr⟩
    have := rhs728_pos hS hσ hα0 hα1 hL hLH hq.1 hq.2
    linarith
  simp only [qLeq, h, ↓reduceDIte]

/-- Nosal and Rocheteau (2011), (7.27), p. 176: for `ı̂ > 0`, `q_L` is the unique maximiser of
(7.27). -/
theorem qLeq_isMaxOn (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) (hih : 0 < ih) :
    IsMaxOn (obj727 P σ α γL γH ih) (Set.Icc 0 P.qstar) (qLeq P σ α γL γH ih) := by
  have h := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
  exact obj727_isMaxOn_of_root hS hσ hα0 hα1 hL hLH hih.le h.1 h.2

/-! ### From money holdings to `q_L`: (7.21)–(7.23) -/

/-- Nosal and Rocheteau (2011), (7.23), p. 175: the buyer's objective in real balances
`z = φ_{t−1} m`, `−ı̂ z + σ [α S(q_L) + (1 − α) S(q_H)]`, `q_L = min(q*, c⁻¹(z/γ̄))`. -/
noncomputable def obj723 (P : DMPrefs) (σ α γL γH ih z : ℝ) : ℝ :=
  -ih * z + σ * (α * P.surplus (tq P (z / γH)) +
    (1 - α) * P.surplus (qHof P (γL / γH) (tq P (z / γH))))

/-- Nosal and Rocheteau (2011), (7.21), p. 174: the buyer's CM objective in money with the
separating offers of §7.2 at `φ_L = φ_{t−1}/γ̄`, `φ_H = φ_{t−1}/γ̲`: matched buyers consume and
resell `m − d` at the realised value, unmatched buyers resell `m` (expected value `φᵉ m`). -/
noncomputable def obj721 (P : DMPrefs) (β σ α γL γH φ m : ℝ) : ℝ :=
  -φ * m + β * (σ * (α * (P.u (qL P (φ / γH) m) + φ / γH * (m - dL P (φ / γH) m)) +
    (1 - α) * (P.u (qH P (φ / γH) (φ / γL) m) + φ / γL * (m - dH P (φ / γH) (φ / γL) m))) +
    (1 - σ) * (Rbar α γL γH * φ) * m)

variable {β : ℝ}

/-- Nosal and Rocheteau (2011), (7.21)–(7.23), pp. 174–175: (7.21) is `β` times (7.23) at
`z = φ_{t−1} m`, with `ı̂ = β⁻¹ − R̄`. -/
theorem obj721_eq (hβ : 0 < β) (hL : 0 < γL) (hLH : γL ≤ γH) {φ m : ℝ} (hφ : 0 < φ)
    (hm : 0 ≤ m) :
    obj721 P β σ α γL γH φ m = β * obj723 P σ α γL γH (ihat β α γL γH) (φ * m) := by
  have hH : 0 < γH := hL.trans_le hLH
  have hφL : 0 < φ / γH := div_pos hφ hH
  have hLe : φ / γH ≤ φ / γL := div_le_div_of_nonneg_left hφ.le hL hLH
  have hk : φ / γH / (φ / γL) = γL / γH := by field_simp
  have hqL : qL P (φ / γH) m = tq P (φ * m / γH) := by
    rw [qL]
    congr 1
    ring
  have hqH : qH P (φ / γH) (φ / γL) m = qHof P (γL / γH) (tq P (φ * m / γH)) := by
    rw [qH, hk, hqL]
  have hdL : φ / γH * dL P (φ / γH) m = P.c (qL P (φ / γH) m) := by
    rw [dL, mul_div_cancel₀ _ hφL.ne']
  have hdH := pc_binds (P := P) hφL hLe hm
  unfold obj721 obj723 ihat Rbar
  rw [mul_sub, mul_sub, hdL, ← hdH, hqH, ← hqL]
  simp only [DMPrefs.surplus]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (7.21)–(7.23), p. 175: `m ≥ 0` solves (7.21) iff `z = φ_{t−1} m`
solves (7.23) over `z ≥ 0`. -/
theorem obj721_isMaxOn_iff (hβ : 0 < β) (hL : 0 < γL) (hLH : γL ≤ γH) {φ m : ℝ} (hφ : 0 < φ)
    (hm : 0 ≤ m) :
    IsMaxOn (obj721 P β σ α γL γH φ) (Set.Ici 0) m ↔
      IsMaxOn (obj723 P σ α γL γH (ihat β α γL γH)) (Set.Ici 0) (φ * m) := by
  constructor
  · intro h z (hz : 0 ≤ z)
    have := h (show z / φ ∈ Set.Ici 0 from div_nonneg hz hφ.le)
    simp only [Set.mem_ofPred_eq, obj721_eq hβ hL hLH hφ hm,
      obj721_eq hβ hL hLH hφ (div_nonneg hz hφ.le)] at this ⊢
    rw [mul_div_cancel₀ z hφ.ne'] at this
    exact le_of_mul_le_mul_left this hβ
  · intro h m' (hm' : 0 ≤ m')
    have := h (show φ * m' ∈ Set.Ici 0 from mul_nonneg hφ.le hm')
    simp only [Set.mem_ofPred_eq, obj721_eq hβ hL hLH hφ hm, obj721_eq hβ hL hLH hφ hm'] at this ⊢
    exact mul_le_mul_of_nonneg_left this hβ.le

/-- Nosal and Rocheteau (2011), p. 174, the display before (7.21), as printed:
`−φ_{t−1} m + βσ{α[u(q_L) + (φ_{t−1}/γ̄)(m − d_L)] + (1 − α)[u(q_H) + (φ_{t−1}/γ̲)(m − d_H)]}`
(it omits the resale value `φᵉ m` of the money of unmatched buyers). -/
noncomputable def obj174 (P : DMPrefs) (β σ α γL γH φ m : ℝ) : ℝ :=
  -φ * m + β * σ * (α * (P.u (qL P (φ / γH) m) + φ / γH * (m - dL P (φ / γH) m)) +
    (1 - α) * (P.u (qH P (φ / γH) (φ / γL) m) + φ / γL * (m - dH P (φ / γH) (φ / γL) m)))

/-- Nosal and Rocheteau (2011), p. 174, printed error: the display before (7.21) differs from
(7.21) by the unmatched buyers' resale value, `(7.21) = display + β(1 − σ) φᵉ m`. -/
theorem obj721_eq_obj174_add (φ m : ℝ) :
    obj721 P β σ α γL γH φ m = obj174 P β σ α γL γH φ m + β * (1 - σ) * (Rbar α γL γH * φ) * m := by
  unfold obj721 obj174
  ring

/-- Nosal and Rocheteau (2011), p. 174, printed error: for `σ < 1` the printed display is not the
objective (7.21) ("this problem becomes (7.21)" fails) whenever `β, φ_{t−1}, m, R̄ > 0`. -/
theorem printed_174_ne (hβ : 0 < β) (hσ1 : σ < 1) (hR : 0 < Rbar α γL γH) {φ m : ℝ}
    (hφ : 0 < φ) (hm : 0 < m) : obj174 P β σ α γL γH φ m ≠ obj721 P β σ α γL γH φ m := by
  rw [obj721_eq_obj174_add]
  have : 0 < β * (1 - σ) * (Rbar α γL γH * φ) * m :=
    mul_pos (mul_pos (mul_pos hβ (by linarith)) (mul_pos hR hφ)) hm
  linarith

/-- Nosal and Rocheteau (2011), p. 174, printed error, instance `u = 2√q`, `c = q`, `β = 9/10`,
`σ = α = 1/2`, `γ̲ = 1`, `γ̄ = 2`, `φ_{t−1} = m = 1`. -/
theorem sqrtLinear_printed_174_ne :
    obj174 Examples.sqrtLinear (9 / 10) (1 / 2) (1 / 2) 1 2 1 1 ≠
      obj721 Examples.sqrtLinear (9 / 10) (1 / 2) (1 / 2) 1 2 1 1 :=
  printed_174_ne (by norm_num) (by norm_num) (by norm_num [Rbar]) one_pos one_pos

/-- Nosal and Rocheteau (2011), (4.9), p. 64, used on p. 176: `q(c(q)) = q` for `q ∈ [0, q*]`. -/
theorem tq_c {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) : tq P (P.c q) = q := by
  rcases hq.2.lt_or_eq with h | h
  · rw [tq_of_lt (P.c_strictMonoOn (Set.mem_Ici.mpr hq.1) (Set.mem_Ici.mpr P.qstar_pos.le) h),
      P.cinv_c hq.1]
  · rw [h, tq_of_le le_rfl]

/-- Nosal and Rocheteau (2011), p. 176: at `z = γ̄ c(q_L)`, `q_L ∈ [0, q*]`, (7.23) equals
(7.27). -/
theorem obj723_eq_obj727 (hL : 0 < γL) (hLH : γL < γH) {qL : ℝ}
    (hq : qL ∈ Set.Icc 0 P.qstar) :
    obj723 P σ α γL γH ih (γH * P.c qL) = obj727 P σ α γL γH ih qL := by
  have hH : 0 < γH := hL.trans hLH
  rw [obj723, mul_div_cancel_left₀ _ hH.ne', tq_c hq, obj727]

/-- Nosal and Rocheteau (2011), p. 176: "the buyer will never bring more money than what is
required to buy `q*` in the L-state": for `ı̂ > 0` and `z > γ̄ c(q*)`, (7.23) is strictly below
its value at `γ̄ c(q*)`. -/
theorem obj723_lt_of_gt (hL : 0 < γL) (hLH : γL < γH) (hih : 0 < ih) {z : ℝ}
    (hz : γH * P.c P.qstar < z) :
    obj723 P σ α γL γH ih z < obj723 P σ α γL γH ih (γH * P.c P.qstar) := by
  have hH : 0 < γH := hL.trans hLH
  have h1 : P.c P.qstar ≤ z / γH := (le_div_iff₀ hH).mpr (by linarith)
  rw [obj723, obj723, tq_of_le h1, mul_div_cancel_left₀ _ hH.ne', tq_of_le le_rfl]
  nlinarith

/-- Nosal and Rocheteau (2011), (7.23)–(7.28), pp. 175–177: for `ı̂ > 0`, real balances `z ≥ 0`
solve (7.23) iff `z = γ̄ c(q_L)` with `q_L` the root of (7.28). -/
theorem obj723_isMaxOn_iff (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 < ih) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (obj723 P σ α γL γH ih) (Set.Ici 0) z ↔ z = γH * P.c (qLeq P σ α γL γH ih) := by
  have hH : 0 < γH := hL.trans hLH
  have hspec := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
  have hmax := qLeq_isMaxOn (P := P) hS hσ hα0 hα1 hL hLH hih
  have hq0 : qLeq P σ α γL γH ih ∈ Set.Icc 0 P.qstar := ⟨hspec.1.1.le, hspec.1.2.le⟩
  have hqs : P.qstar ∈ Set.Icc 0 P.qstar := ⟨P.qstar_pos.le, le_rfl⟩
  -- every `y ∈ [0, γ̄ c(q*)]` is `γ̄ c(q')` with `q' = c⁻¹(y/γ̄) ∈ [0, q*]`
  have hrep : ∀ y, 0 ≤ y → y ≤ γH * P.c P.qstar →
      P.cinv (y / γH) ∈ Set.Icc 0 P.qstar ∧ y = γH * P.c (P.cinv (y / γH)) := by
    intro y hy hyb
    have hy' : 0 ≤ y / γH := div_nonneg hy hH.le
    refine ⟨⟨P.cinv_nonneg _, ?_⟩, ?_⟩
    · rw [← P.cinv_c P.qstar_pos.le]
      exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hy')
        (Set.mem_Ici.mpr (P.c_nonneg P.qstar_pos.le)) ((div_le_iff₀ hH).mpr (by linarith))
    · rw [P.c_cinv hy', mul_div_cancel₀ _ hH.ne']
  constructor
  · intro hzmax
    have hzb : z ≤ γH * P.c P.qstar := by
      by_contra hgt
      have := obj723_lt_of_gt (σ := σ) (α := α) (P := P) hL hLH hih (not_le.mp hgt)
      exact absurd (hzmax (Set.mem_Ici.mpr (mul_nonneg hH.le (P.c_nonneg P.qstar_pos.le))))
        (not_le.mpr this)
    obtain ⟨hq', hzq⟩ := hrep z hz hzb
    have hq'max : IsMaxOn (obj727 P σ α γL γH ih) (Set.Icc 0 P.qstar) (P.cinv (z / γH)) := by
      intro q hq
      change obj727 P σ α γL γH ih q ≤ obj727 P σ α γL γH ih (P.cinv (z / γH))
      rw [← obj723_eq_obj727 hL hLH hq, ← obj723_eq_obj727 hL hLH hq', ← hzq]
      exact hzmax (Set.mem_Ici.mpr (mul_nonneg hH.le (P.c_nonneg hq.1)))
    have := (obj727_strictConcaveOn hS hσ hα0 hα1 hL hLH hih.le).eq_of_isMaxOn hq'max hmax
      hq' hq0
    rw [hzq, this]
  · rintro rfl y (hy : 0 ≤ y)
    change obj723 P σ α γL γH ih y ≤ obj723 P σ α γL γH ih (γH * P.c (qLeq P σ α γL γH ih))
    rw [obj723_eq_obj727 hL hLH hq0]
    rcases le_or_gt y (γH * P.c P.qstar) with hyb | hyb
    · obtain ⟨hq', hyq⟩ := hrep y hy hyb
      rw [hyq, obj723_eq_obj727 hL hLH hq']
      exact hmax hq'
    · have := obj723_lt_of_gt (σ := σ) (α := α) (P := P) hL hLH hih hyb
      rw [obj723_eq_obj727 hL hLH hqs] at this
      exact this.le.trans (hmax hqs)

/-- Nosal and Rocheteau (2011), p. 177: market clearing `m = M_t` with `φ_{t−1} M_t = γ̄ c(q_L)`
gives `φ_{t−1} = γ̄ c(q_L)/M_t`. -/
theorem phi_eq {φ M qL : ℝ} (hM : 0 < M) (h : φ * M = γH * P.c qL) :
    φ = γH * P.c qL / M := by
  rw [← h, mul_div_cancel_right₀ _ hM.ne']

end NosalRocheteau.InformationInflation.SignallingEquilibrium

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The inflation and output trade-off

Nosal and Rocheteau (2011), Chapter 7, Section 7.4 "The Inflation and Output Trade-Off",
pp. 177–184, eqs. (7.30)–(7.31), Fig. 7.5. (Fig. 7.6 is numerical and not formalised.)

Under `DMPrefs.Smooth`, with `0 < γ̲ < γ̄`, `k = γ̲/γ̄`, `α ∈ (0, 1)`, `σ > 0`:

* **Phillips curve and velocity (Fig. 7.5).** In equilibrium (`φ_{t−1} M = γ̄ c(q_L)`) the
  high-inflation state trades `q_L` and spends all money, `d_L = M`; the low-inflation state
  trades `q_H < q_L` and spends `d_H < M` (`phillips_velocity`). With `c(q) = q` the DM prices
  are `d_H/q_H = γ̲/φ_{t−1}` and `d_L/q_L = γ̄/φ_{t−1}` (`linear_prices`, `sqrtLinear_prices`).
* **Comparative statics in `α` (p. 179–180).** `Γ(α, q_L) = ı̂ − rhs(7.28)` (`Gam`) is affine in
  `α` with slope `Γ_α` (`GammaA`, `Gam_affine`, `hasDerivAt_Gam_alpha`) and strictly increasing
  in `q_L` (`Gam_strictMonoOn`). The book's "`Γ_α ≈ 1/γ̲ − 1/γ̄` for `ı̂` close to zero" becomes
  the bound `0 ≤ (1/γ̲ − 1/γ̄) − Γ_α ≤ ı̂/α` at the equilibrium (`GammaA_bound`) and the limit
  `Γ_α → 1/γ̲ − 1/γ̄` as `ı̂ → 0⁺` (`tendsto_GammaA`). The book's `dq_L/dα < 0` becomes a
  derivative-free comparative static: if `ı̂(α₁) < α₁(1/γ̲ − 1/γ̄)` then `q_L(α₂) < q_L(α₁)` for
  every `α₂ ∈ (α₁, 1)` (`qL_strictAnti_alpha`). `q_L → q*` as `ı̂ → 0⁺` (`tendsto_qLeq`).
* **Small `α` with `γ̲ = β` (pp. 180–181).** Then `ı̂ = α(1/β − 1/γ̄) → 0`, `q_L(α) → q*` and
  `q_H(α) → q̃_H = q_H(q*) < q*` (`tendsto_qLa`, `tendsto_qHa`, `qHt_lt_qstar`). The book's
  `dX/dα|_{α≈0⁺}` are right derivatives of the continuous extension at `α = 0`:
  `(q_H(α) − q̃_H)/α → 0` (`tendsto_slope_qHa`), output `Y = σ(α q_L + (1 − α) q_H)` has right
  derivative `σ(q* − q̃_H) > 0` (`tendsto_slope_Y`) and welfare
  `W = σ[α S(q_L) + (1 − α) S(q_H)]` has right derivative `σ[S(q*) − S(q̃_H)] > 0`
  (`tendsto_slope_W`). **Discontinuity at `α = 0`:** at `α = 0` the Friedman rule holds and the
  quantity is `q*` (`alpha_zero_q_eq_qstar`), while `q_H(α) → q̃_H < q*`
  (`discontinuity_at_zero`). Instance: `u = 2√q`, `c = q`, `β = 9/10`, `γ̄ = 11/10`, `σ = 1`
  (`sqrtLinear_slope_Y_pos`).
* **Friedman rule (pp. 183–184).** `R̄ = β⁻¹` with `α ∈ (0, 1)`, `γ̲ < γ̄` forces `γ̲ < β < γ̄`
  (`friedman_rule_gamma`). At `ı̂ = 0`, `q_L = q*` (`qLeq_friedman`) and `q_H` is the smallest
  root of (7.30), with `q_H < q*` (`qH_730`, `qH_730_smallest`); the separating allocation is
  efficient iff `γ̲ = β = γ̄` (7.31) (`efficient_iff_731`).
-/

namespace NosalRocheteau.InformationInflation.TradeOff

open Filter Topology Asymptotics NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.InformationInflation.SeparatingOffer
open NosalRocheteau.InformationInflation.Uninformed
open NosalRocheteau.InformationInflation.SignallingEquilibrium

variable {P : DMPrefs} {σ β α γL γH : ℝ}

/-! ### Phillips curve, velocity and prices -/

/-- Nosal and Rocheteau (2011), p. 177, Fig. 7.5 (T7.14): in equilibrium, with
`φ_{t−1} = γ̄ c(q_L)/M`, `q_L ∈ (0, q*]`, `M > 0`, the separating offers at `m = M` are: in the
high-inflation state (`φ_L = φ_{t−1}/γ̄`) `q = q_L` and `d_L = M` (all money is spent); in the
low-inflation state (`φ_H = φ_{t−1}/γ̲`) `q = q_H < q_L` and `d_H < M`. -/
theorem phillips_velocity (hL : 0 < γL) (hLH : γL < γH) {M q : ℝ} (hM : 0 < M) (hq0 : 0 < q)
    (hq : q ≤ P.qstar) :
    qL P (γH * P.c q / M / γH) M = q ∧ dL P (γH * P.c q / M / γH) M = M ∧
      qH P (γH * P.c q / M / γH) (γH * P.c q / M / γL) M < q ∧
      dH P (γH * P.c q / M / γH) (γH * P.c q / M / γL) M < M := by
  have hH : 0 < γH := hL.trans hLH
  have hc := P.c_pos hq0
  have hφ : 0 < γH * P.c q / M := div_pos (mul_pos hH hc) hM
  have hφL : 0 < γH * P.c q / M / γH := div_pos hφ hH
  have hLH' : γH * P.c q / M / γH < γH * P.c q / M / γL := div_lt_div_of_pos_left hφ hL hLH
  have hz : γH * P.c q / M / γH * M = P.c q := by field_simp
  have hqL : qL P (γH * P.c q / M / γH) M = q := by
    rw [qL, hz]
    exact tq_c ⟨hq0.le, hq⟩
  have hdL : dL P (γH * P.c q / M / γH) M = M := by
    rw [dL, hqL]
    field_simp
  have h1 := qH_mem_Ioo (P := P) hφL hLH' hM
  have h2 := dH_lt_dL (P := P) hφL hLH' hM
  rw [hqL] at h1
  rw [hdL] at h2
  exact ⟨hqL, hdL, h1.2, h2.1⟩

/-- Nosal and Rocheteau (2011), p. 179 (T7.15): with a linear cost `c(q) = q`, the DM prices of
the separating offers are `d_H/q_H = 1/φ_H = γ̲/φ_{t−1}` and `d_L/q_L = 1/φ_L = γ̄/φ_{t−1}`, so
the nominal price is proportional to the money growth rate. -/
theorem linear_prices (hc : ∀ q, 0 ≤ q → P.c q = q) (hL : 0 < γL) (hLH : γL < γH) {φ m : ℝ}
    (hφ : 0 < φ) (hm : 0 < m) :
    dH P (φ / γH) (φ / γL) m / qH P (φ / γH) (φ / γL) m = γL / φ ∧
      dL P (φ / γH) m / qL P (φ / γH) m = γH / φ := by
  have hH : 0 < γH := hL.trans hLH
  have hφL : 0 < φ / γH := div_pos hφ hH
  have hLH' : φ / γH < φ / γL := div_lt_div_of_pos_left hφ hL hLH
  have hqH := (qH_mem_Ioo (P := P) hφL hLH' hm).1
  have hqL := qL_pos (P := P) hφL hm
  constructor
  · rw [dH_eq hφL hLH'.le hm.le, hc _ hqH.le]
    field_simp
  · rw [dL, hc _ hqL.le]
    field_simp

/-- Nosal and Rocheteau (2011), p. 179 (T7.15), instance `u = 2√q`, `c = q`. -/
theorem sqrtLinear_prices (hL : 0 < γL) (hLH : γL < γH) {φ m : ℝ} (hφ : 0 < φ) (hm : 0 < m) :
    dH Examples.sqrtLinear (φ / γH) (φ / γL) m / qH Examples.sqrtLinear (φ / γH) (φ / γL) m =
        γL / φ ∧
      dL Examples.sqrtLinear (φ / γH) m / qL Examples.sqrtLinear (φ / γH) m = γH / φ :=
  linear_prices (fun _ _ => rfl) hL hLH hφ hm

/-! ### The equilibrium condition `Γ(α, q_L) = 0` -/

/-- Nosal and Rocheteau (2011), p. 179: `Γ(α, q_L) = β⁻¹ − ((1 − α)/γ̲ + α/γ̄) − rhs(7.28)`, so
that (7.28) is `Γ(α, q_L) = 0`. -/
noncomputable def Gam (P : DMPrefs) (σ β α γL γH qL : ℝ) : ℝ :=
  ihat β α γL γH - rhs728 P σ α γL γH qL

/-- Nosal and Rocheteau (2011), p. 180: the partial derivative `Γ_α = (1/γ̲ − 1/γ̄)
+ σ[(u'(q_H) − c'(q_H))/(γ̄u'(q_H) − γ̲c'(q_H)) − 1/γ̄](u'(q_L)/c'(q_L) − 1)`. -/
noncomputable def GammaA (P : DMPrefs) (σ γL γH qL : ℝ) : ℝ :=
  (1 / γL - 1 / γH) + σ * ((deriv P.u (qHof P (γL / γH) qL) - deriv P.c (qHof P (γL / γH) qL)) /
    (γH * deriv P.u (qHof P (γL / γH) qL) - γL * deriv P.c (qHof P (γL / γH) qL)) - 1 / γH) *
    (ratio P qL - 1)

/-- Nosal and Rocheteau (2011), p. 180: `Γ` is affine in `α`,
`Γ(α₂, q_L) = Γ(α₁, q_L) + (α₂ − α₁) Γ_α(q_L)`. -/
theorem Gam_affine (α₁ α₂ qL : ℝ) :
    Gam P σ β α₂ γL γH qL = Gam P σ β α₁ γL γH qL + (α₂ - α₁) * GammaA P σ γL γH qL := by
  simp only [Gam, GammaA, ihat, Rbar, rhs728]
  ring

/-- Nosal and Rocheteau (2011), p. 180: `∂Γ/∂α = Γ_α`. -/
theorem hasDerivAt_Gam_alpha (qL α : ℝ) :
    HasDerivAt (fun a => Gam P σ β a γL γH qL) (GammaA P σ γL γH qL) α := by
  have h : (fun a => Gam P σ β a γL γH qL) =
      fun a => Gam P σ β 0 γL γH qL + (a - 0) * GammaA P σ γL γH qL := by
    funext a
    exact Gam_affine 0 a qL
  rw [h]
  have := ((hasDerivAt_id α).sub_const 0).mul_const (GammaA P σ γL γH qL)
  simpa using this.const_add (Gam P σ β 0 γL γH qL)

/-- Nosal and Rocheteau (2011), p. 180: "`Γ` is increasing in `q_L`" (`Γ_{q_L} > 0` in the book):
`Γ(α, ·)` is strictly increasing on `(0, q*]`. -/
theorem Gam_strictMonoOn (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) :
    StrictMonoOn (Gam P σ β α γL γH) (Set.Ioc 0 P.qstar) := by
  intro x hx y hy hxy
  have := rhs728_strictAntiOn hS hσ hα0 hα1 hL hLH hx hy hxy
  simp only [Gam]
  linarith

/-- Nosal and Rocheteau (2011), p. 180: `Γ_α = (1/γ̲ − 1/γ̄) − σ(1 − R(q_H))(u'/c' − 1)/γ̄`. -/
theorem GammaA_eq (hL : 0 < γL) (hLH : γL < γH) (qL : ℝ) :
    GammaA P σ γL γH qL = (1 / γL - 1 / γH) -
      σ * (1 - Rfun P (γL / γH) (qHof P (γL / γH) qL)) / γH * (ratio P qL - 1) := by
  rw [GammaA, bracket_eq hL hLH]
  ring

/-- Nosal and Rocheteau (2011), p. 180, "`Γ_α ≈ 1/γ̲ − 1/γ̄` for `ı̂` close to zero", made exact:
at a root `q_L ∈ (0, q*)` of (7.28) with cost `ı̂ = ih ≥ 0`,
`0 ≤ (1/γ̲ − 1/γ̄) − Γ_α(q_L) ≤ ı̂/α`. -/
theorem GammaA_bound (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) {ih qL : ℝ} (hq : qL ∈ Set.Ioo 0 P.qstar)
    (hroot : ih = rhs728 P σ α γL γH qL) :
    0 ≤ (1 / γL - 1 / γH) - GammaA P σ γL γH qL ∧
      (1 / γL - 1 / γH) - GammaA P σ γL γH qL ≤ ih / α := by
  have hH : 0 < γH := hL.trans hLH
  have hk := k_lt_one hL hLH
  have hI := qHof_mem_Ioo hk ⟨hq.1.le, hq.2.le⟩ hq.1
  have hR0 := Rfun_nonneg hS hk hI.1 (hI.2.le.trans hq.2.le)
  have hR1 := Rfun_lt_one hS hk hI.1 (hI.2.le.trans hq.2.le)
  have hr := one_le_ratio hS hq.1 hq.2.le
  rw [GammaA_eq hL hLH]
  have hge := rhs728_ge hS hσ hα1 hL hLH hq.1 hq.2.le
  rw [← hroot] at hge
  set R := Rfun P (γL / γH) (qHof P (γL / γH) qL)
  constructor
  · have : 0 ≤ σ * (1 - R) / γH * (ratio P qL - 1) :=
      mul_nonneg (div_nonneg (mul_nonneg hσ.le (by linarith)) hH.le) (by linarith)
    linarith
  · have h1 : σ * (1 - R) / γH * (ratio P qL - 1) ≤ σ / γH * (ratio P qL - 1) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply div_le_div_of_nonneg_right _ hH.le
      nlinarith
    have h2 : σ / γH * (ratio P qL - 1) ≤ ih / α := by
      rw [le_div_iff₀ hα0]
      have : σ * α / γH * (ratio P qL - 1) = σ / γH * (ratio P qL - 1) * α := by ring
      linarith
    linarith

/-- Nosal and Rocheteau (2011), p. 180: at the equilibrium, `Γ_α > 0` whenever
`ı̂ < α (1/γ̲ − 1/γ̄)`. -/
theorem GammaA_pos (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) {ih qL : ℝ} (hq : qL ∈ Set.Ioo 0 P.qstar)
    (hroot : ih = rhs728 P σ α γL γH qL) (hsmall : ih < α * (1 / γL - 1 / γH)) :
    0 < GammaA P σ γL γH qL := by
  have hb := (GammaA_bound hS hσ hα0 hα1 hL hLH hq hroot).2
  have : ih / α < 1 / γL - 1 / γH := by
    rw [div_lt_iff₀ hα0]
    linarith
  linarith

/-- Nosal and Rocheteau (2011), p. 180, the limit form of "`Γ_α ≈ 1/γ̲ − 1/γ̄` for `ı̂` close to
zero": at the equilibrium `q_L(ı̂)`, `Γ_α → 1/γ̲ − 1/γ̄` as `ı̂ → 0⁺`. -/
theorem tendsto_GammaA (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) :
    Tendsto (fun ih => GammaA P σ γL γH (qLeq P σ α γL γH ih)) (𝓝[>] 0)
      (𝓝 (1 / γL - 1 / γH)) := by
  have hup : Tendsto (fun ih : ℝ => (1 / γL - 1 / γH) - ih / α) (𝓝[>] 0)
      (𝓝 (1 / γL - 1 / γH)) := by
    have hc : Continuous (fun ih : ℝ => (1 / γL - 1 / γH) - ih / α) := by fun_prop
    have := hc.tendsto 0
    simp only [zero_div, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hup tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ih (hih : 0 < ih)
    have hs := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
    have := (GammaA_bound hS hσ hα0 hα1 hL hLH hs.1 hs.2).2
    linarith
  · filter_upwards [self_mem_nhdsWithin] with ih (hih : 0 < ih)
    have hs := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
    have := (GammaA_bound hS hσ hα0 hα1 hL hLH hs.1 hs.2).1
    linarith

/-- Nosal and Rocheteau (2011), p. 180, `dq_L/dα = −Γ_α/Γ_{q_L} < 0`, derivative-free: if `Γ_α > 0`
at the equilibrium `q_L(α₁)`, then `q_L(α₂) < q_L(α₁)` for every `α₂ ∈ (α₁, 1]` with `ı̂(α₂) > 0`
(`ı̂` and the right side of (7.28) are evaluated at the respective `α`). -/
theorem qL_lt_of_GammaA_pos (hS : P.Smooth) (hσ : 0 < σ) (hL : 0 < γL) (hLH : γL < γH)
    {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h12 : α₁ < α₂) (h2 : α₂ ≤ 1) (hi1 : 0 < ihat β α₁ γL γH)
    (hi2 : 0 < ihat β α₂ γL γH)
    (hG : 0 < GammaA P σ γL γH (qLeq P σ α₁ γL γH (ihat β α₁ γL γH))) :
    qLeq P σ α₂ γL γH (ihat β α₂ γL γH) < qLeq P σ α₁ γL γH (ihat β α₁ γL γH) := by
  set q₁ := qLeq P σ α₁ γL γH (ihat β α₁ γL γH)
  set q₂ := qLeq P σ α₂ γL γH (ihat β α₂ γL γH)
  have hs1 := qLeq_spec (P := P) hS hσ h1 (h12.le.trans h2) hL hLH hi1
  have hs2 := qLeq_spec (P := P) hS hσ (h1.trans h12) h2 hL hLH hi2
  have hG1 : Gam P σ β α₁ γL γH q₁ = 0 := by
    simp only [Gam]
    linarith [hs1.2]
  have hG2 : Gam P σ β α₂ γL γH q₂ = 0 := by
    simp only [Gam]
    linarith [hs2.2]
  have hpos : 0 < Gam P σ β α₂ γL γH q₁ := by
    rw [Gam_affine α₁ α₂ q₁, hG1, zero_add]
    exact mul_pos (by linarith) hG
  by_contra hle
  have := (Gam_strictMonoOn (β := β) hS hσ (h1.trans h12) h2 hL hLH).monotoneOn
    ⟨hs1.1.1, hs1.1.2.le⟩ ⟨hs2.1.1, hs2.1.2.le⟩ (not_lt.mp hle)
  linarith

/-- Nosal and Rocheteau (2011), p. 180, `ı̂` is strictly increasing in `α` (`1/γ̄ < 1/γ̲`). -/
theorem ihat_strictMono (hL : 0 < γL) (hLH : γL < γH) :
    StrictMono (fun a => ihat β a γL γH) := by
  intro a b hab
  have hinv : 1 / γH < 1 / γL := one_div_lt_one_div_of_lt hL hLH
  simp only [ihat, Rbar]
  rw [div_eq_mul_one_div (1 - a), div_eq_mul_one_div a, div_eq_mul_one_div (1 - b),
    div_eq_mul_one_div b]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 180, "for `ı̂` close to zero, an increase in `α` reduces the
value of money and the output in all states", made exact: if `0 < ı̂(α₁) < α₁(1/γ̲ − 1/γ̄)` then
`q_L(α₂) < q_L(α₁)` for every `α₂ ∈ (α₁, 1]`. -/
theorem qL_strictAnti_alpha (hS : P.Smooth) (hσ : 0 < σ) (hL : 0 < γL) (hLH : γL < γH)
    {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h12 : α₁ < α₂) (h2 : α₂ ≤ 1) (hi1 : 0 < ihat β α₁ γL γH)
    (hsmall : ihat β α₁ γL γH < α₁ * (1 / γL - 1 / γH)) :
    qLeq P σ α₂ γL γH (ihat β α₂ γL γH) < qLeq P σ α₁ γL γH (ihat β α₁ γL γH) := by
  have hi2 : 0 < ihat β α₂ γL γH := hi1.trans (ihat_strictMono hL hLH h12)
  have hs1 := qLeq_spec (P := P) hS hσ h1 (h12.le.trans h2) hL hLH hi1
  exact qL_lt_of_GammaA_pos hS hσ hL hLH h1 h12 h2 hi1 hi2
    (GammaA_pos hS hσ h1 (h12.le.trans h2) hL hLH hs1.1 hs1.2 hsmall)

/-! ### `q_L → q*` as `ı̂ → 0⁺` -/

/-- Nosal and Rocheteau (2011), p. 180: if `q(x) ∈ (0, q*]` and `u'(q(x))/c'(q(x)) → 1`, then
`q(x) → q*` (`u'/c'` is strictly decreasing with value `1` only at `q*`). -/
theorem tendsto_qstar_of_ratio (hS : P.Smooth) {ι : Type*} {l : Filter ι} {q : ι → ℝ}
    (hq : ∀ᶠ x in l, q x ∈ Set.Ioc 0 P.qstar) (hr : Tendsto (fun x => ratio P (q x)) l (𝓝 1)) :
    Tendsto q l (𝓝 P.qstar) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · set a' := max a (P.qstar / 2)
    have ha'0 : 0 < a' := lt_max_of_lt_right (half_pos P.qstar_pos)
    have ha's : a' < P.qstar := max_lt ha (half_lt_self P.qstar_pos)
    have h1 : 1 < ratio P a' := one_lt_ratio hS ha'0 ha's
    filter_upwards [hq, hr.eventually (gt_mem_nhds h1)] with x hx hx2
    refine lt_of_le_of_lt (le_max_left a (P.qstar / 2)) ?_
    by_contra hle
    have := (ratio_strictAntiOn hS).antitoneOn hx.1 ha'0 (not_lt.mp hle)
    linarith
  · filter_upwards [hq] with x hx
    exact hx.2.trans_lt hb

/-- Nosal and Rocheteau (2011), p. 180, from (7.28): at a root `q_L ∈ (0, q*)` with cost `ı̂`,
`u'(q_L)/c'(q_L) − 1 ≤ ı̂ γ̄/(σ R₀)`, `R₀ = R(q_H(q*)) > 0`, uniformly in `α ≥ 0`. -/
theorem ratio_sub_one_le (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 ≤ α)
    (hL : 0 < γL) (hLH : γL < γH) {ih qL : ℝ} (hq : qL ∈ Set.Ioo 0 P.qstar)
    (hroot : ih = rhs728 P σ α γL γH qL) :
    ratio P qL - 1 ≤ ih * γH / (σ * Rfun P (γL / γH) (qHof P (γL / γH) P.qstar)) := by
  have hH : 0 < γH := hL.trans hLH
  have hk := k_lt_one hL hLH
  have hIs := qHof_mem_Ioo hk ⟨P.qstar_pos.le, le_rfl⟩ P.qstar_pos
  have hI := qHof_mem_Ioo hk ⟨hq.1.le, hq.2.le⟩ hq.1
  have hR0 := Rfun_pos hS hk hIs.1 hIs.2
  have hmono : qHof P (γL / γH) qL ≤ qHof P (γL / γH) P.qstar :=
    (qHof_strictMonoOn hk.le).monotoneOn ⟨hq.1.le, hq.2.le⟩ ⟨P.qstar_pos.le, le_rfl⟩ hq.2.le
  have hRle : Rfun P (γL / γH) (qHof P (γL / γH) P.qstar) ≤
      Rfun P (γL / γH) (qHof P (γL / γH) qL) :=
    Rfun_antitoneOn hS hk ⟨hI.1, hI.2.le.trans hq.2.le⟩ ⟨hIs.1, hIs.2.le⟩ hmono
  have hR1 := Rfun_lt_one hS hk hI.1 (hI.2.le.trans hq.2.le)
  have hr := one_le_ratio hS hq.1 hq.2.le
  rw [rhs728_eq hL hLH] at hroot
  rw [le_div_iff₀ (mul_pos hσ hR0)]
  set R := Rfun P (γL / γH) (qHof P (γL / γH) qL)
  set R0 := Rfun P (γL / γH) (qHof P (γL / γH) P.qstar)
  have h1 : R0 ≤ (1 - α) * R + α := by nlinarith
  have h2 : ih * γH = σ * ((1 - α) * R + α) * (ratio P qL - 1) := by
    rw [hroot]
    field_simp
  rw [h2]
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hσ.le (by linarith : 0 ≤ ratio P qL - 1))
  nlinarith

/-- Nosal and Rocheteau (2011), p. 184: "from (7.28) the quantity traded in the high-inflation
state approaches the first-best level `q*` as `ı̂` approaches zero": `q_L(ı̂) → q*` as `ı̂ → 0⁺`. -/
theorem tendsto_qLeq (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) : Tendsto (qLeq P σ α γL γH) (𝓝[>] 0) (𝓝 P.qstar) := by
  have hk := k_lt_one hL hLH
  have hIs := qHof_mem_Ioo hk ⟨P.qstar_pos.le, le_rfl⟩ P.qstar_pos
  have hR0 := Rfun_pos hS hk hIs.1 hIs.2
  refine tendsto_qstar_of_ratio hS ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ih (hih : 0 < ih)
    have hs := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
    exact ⟨hs.1.1, hs.1.2.le⟩
  · have hup : Tendsto (fun ih : ℝ => 1 + ih * γH / (σ * Rfun P (γL / γH)
        (qHof P (γL / γH) P.qstar))) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun ih : ℝ => 1 + ih * γH / (σ * Rfun P (γL / γH)
          (qHof P (γL / γH) P.qstar))) := by fun_prop
      have := hc.tendsto 0
      simp only [zero_mul, zero_div, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ih (hih : 0 < ih)
      have hs := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
      exact one_le_ratio hS hs.1.1 hs.1.2.le
    · filter_upwards [self_mem_nhdsWithin] with ih (hih : 0 < ih)
      have hs := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
      have := ratio_sub_one_le hS hσ hα0.le hL hLH hs.1 hs.2
      linarith

/-! ### The Friedman rule, (7.30)–(7.31) -/

/-- Nosal and Rocheteau (2011), p. 184 (T7.19): at the Friedman rule `R̄ = β⁻¹`, with
`α ∈ (0, 1)` and `0 < γ̲ < γ̄`, `γ̲ < β < γ̄`. -/
theorem friedman_rule_gamma (hβ : 0 < β) (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < γL)
    (hLH : γL < γH) (hFR : Rbar α γL γH = β⁻¹) : γL < β ∧ β < γH := by
  have hH : 0 < γH := hL.trans hLH
  have h := Rbar_mem_Ioo hα0 hα1 hL hLH
  rw [hFR] at h
  constructor
  · have := h.2
    rw [← one_div, one_div_lt_one_div hβ hL] at this
    exact this
  · have := h.1
    rw [← one_div, one_div_lt_one_div hH hβ] at this
    exact this

/-- Nosal and Rocheteau (2011), p. 184: at `ı̂ = 0` the equilibrium L quantity is `q*`, the unique
maximiser of (7.27). -/
theorem qLeq_friedman (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) :
    qLeq P σ α γL γH 0 = P.qstar ∧
      IsMaxOn (obj727 P σ α γL γH 0) (Set.Icc 0 P.qstar) (qLeq P σ α γL γH 0) := by
  have h := qLeq_of_nonpos (P := P) hS hσ hα0 hα1 hL hLH le_rfl
  refine ⟨h, ?_⟩
  rw [h]
  exact (obj727_isMaxOn_zero_iff hσ hα0 hα1 hL hLH ⟨P.qstar_pos.le, le_rfl⟩).mpr rfl

/-- Nosal and Rocheteau (2011), (7.30), p. 184 (T7.20): at the Friedman rule `q_H = q_H(q*)`
solves `u(q_H) − (γ̲/γ̄) c(q_H) = u(q*) − c(q*)` and `q_H < q*` (for `γ̲ < γ̄`). -/
theorem qH_730 (hL : 0 < γL) (hLH : γL < γH) :
    P.u (qHof P (γL / γH) P.qstar) - γL / γH * P.c (qHof P (γL / γH) P.qstar) =
        P.u P.qstar - P.c P.qstar ∧
      qHof P (γL / γH) P.qstar ∈ Set.Ioo 0 P.qstar := by
  have hk := k_lt_one hL hLH
  exact ⟨lhs717_qHof hk.le ⟨P.qstar_pos.le, le_rfl⟩,
    qHof_mem_Ioo hk ⟨P.qstar_pos.le, le_rfl⟩ P.qstar_pos⟩

/-- Nosal and Rocheteau (2011), (7.30), p. 184: `q_H(q*)` is the smallest nonnegative solution of
(7.30). -/
theorem qH_730_smallest (hL : 0 < γL) (hLH : γL < γH) {q : ℝ} (hq : 0 ≤ q)
    (h : P.u q - γL / γH * P.c q = P.u P.qstar - P.c P.qstar) :
    qHof P (γL / γH) P.qstar ≤ q :=
  qHof_le_of_root (k_lt_one hL hLH).le ⟨P.qstar_pos.le, le_rfl⟩ hq h

/-- Nosal and Rocheteau (2011), (7.31), p. 184 (T7.20): at the Friedman rule `R̄ = β⁻¹`, with
`0 < γ̲ ≤ γ̄`, the separating allocation `(q_L, q_H) = (q*, q_H(q*))` is
efficient, `q_H(q*) = q*`, iff `γ̲ = β = γ̄`. -/
theorem efficient_iff_731 (hβ : 0 < β) (hL : 0 < γL)
    (hLH : γL ≤ γH) (hFR : Rbar α γL γH = β⁻¹) :
    qHof P (γL / γH) P.qstar = P.qstar ↔ γL = β ∧ γH = β := by
  constructor
  · intro h
    rcases hLH.lt_or_eq with hlt | heq
    · exact absurd h (qH_730 (P := P) hL hlt).2.2.ne
    · subst heq
      have hR : Rbar α γL γL = 1 / γL := by
        unfold Rbar
        field_simp
        ring
      rw [hR, one_div] at hFR
      have := inv_injective hFR
      exact ⟨this, this⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, div_self hβ.ne']
    exact qHof_one ⟨P.qstar_pos.le, le_rfl⟩

/-! ### Small `α` with `γ̲ = β`: right derivatives and the discontinuity at `α = 0` -/

/-- Nosal and Rocheteau (2011), p. 180: a function of `α > 0` whose difference quotient
`(f(α) − c)/α` tends to `L` as `α → 0⁺` has, once extended by `c` at `α = 0`, the right
derivative `L` at `0` (the meaning of the book's `dX/dα|_{α≈0⁺}`). -/
theorem hasDerivWithinAt_update {f : ℝ → ℝ} {c L : ℝ}
    (h : Tendsto (fun a => (f a - c) / a) (𝓝[>] 0) (𝓝 L)) :
    HasDerivWithinAt (Function.update f 0 c) L (Set.Ioi 0) 0 := by
  have h0 : (0 : ℝ) ∉ Set.Ioi 0 := fun h => lt_irrefl (0 : ℝ) (Set.mem_Ioi.mp h)
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self h0]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  rw [slope_def_field, Function.update_of_ne ha.ne', Function.update_self, sub_zero]

/-- Nosal and Rocheteau (2011), p. 180: with `γ̲ = β`, `ı̂ = α (1/β − 1/γ̄)`. -/
theorem ihat_beta (hβ : 0 < β) (α γH : ℝ) : ihat β α β γH = α * (1 / β - 1 / γH) := by
  simp only [ihat, Rbar]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 180: the equilibrium L quantity as a function of `α` when
`γ̲ = β`. -/
noncomputable def qLa (P : DMPrefs) (σ β γH α : ℝ) : ℝ := qLeq P σ α β γH (ihat β α β γH)

/-- Nosal and Rocheteau (2011), p. 180: the equilibrium H quantity as a function of `α` when
`γ̲ = β`. -/
noncomputable def qHa (P : DMPrefs) (σ β γH α : ℝ) : ℝ := qHof P (β / γH) (qLa P σ β γH α)

/-- Nosal and Rocheteau (2011), p. 180 and (7.30), p. 184: the limit `q̃_H = q_H(q*)` of the H
quantity as `α → 0⁺`. -/
noncomputable def qHt (P : DMPrefs) (β γH : ℝ) : ℝ := qHof P (β / γH) P.qstar

/-- Nosal and Rocheteau (2011), p. 180: expected DM output `Y = σ[α q_L + (1 − α) q_H]`. -/
noncomputable def Ya (P : DMPrefs) (σ β γH α : ℝ) : ℝ :=
  σ * (α * qLa P σ β γH α + (1 - α) * qHa P σ β γH α)

/-- Nosal and Rocheteau (2011), p. 181: welfare `W = σ[α S(q_L) + (1 − α) S(q_H)]`. -/
noncomputable def Wa (P : DMPrefs) (σ β γH α : ℝ) : ℝ :=
  σ * (α * P.surplus (qLa P σ β γH α) + (1 - α) * P.surplus (qHa P σ β γH α))

/-- Nosal and Rocheteau (2011), p. 180: for `α ∈ (0, 1]`, `γ̲ = β < γ̄`, `q_L(α) ∈ (0, q*)` solves
(7.28) with `ı̂ = α(1/β − 1/γ̄) > 0`. -/
theorem qLa_spec (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    qLa P σ β γH α ∈ Set.Ioo 0 P.qstar ∧
      ihat β α β γH = rhs728 P σ α β γH (qLa P σ β γH α) := by
  have hH : 0 < γH := hβ.trans hβH
  have hi : 0 < ihat β α β γH := by
    rw [ihat_beta hβ]
    exact mul_pos hα0 (sub_pos.mpr (one_div_lt_one_div_of_lt hβ hβH))
  exact qLeq_spec hS hσ hα0 hα1 hβ hβH hi

/-- Nosal and Rocheteau (2011), p. 184: `q̃_H ∈ (0, q*)` for `β < γ̄`. -/
theorem qHt_lt_qstar (hβ : 0 < β) (hβH : β < γH) : qHt P β γH ∈ Set.Ioo 0 P.qstar :=
  (qH_730 hβ hβH).2

/-- Nosal and Rocheteau (2011), p. 180: `u'(q_L(α))/c'(q_L(α)) − 1 ≤ α C` with
`C = (1/β − 1/γ̄) γ̄/(σ R(q̃_H))`, for `α ∈ (0, 1]`. -/
theorem ratio_qLa_le (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    ratio P (qLa P σ β γH α) - 1 ≤
      α * ((1 / β - 1 / γH) * γH / (σ * Rfun P (β / γH) (qHt P β γH))) := by
  have hs := qLa_spec (P := P) hS hσ hβ hβH hα0 hα1
  have := ratio_sub_one_le hS hσ hα0.le hβ hβH hs.1 hs.2
  rw [ihat_beta hβ] at this
  rw [qHt]
  calc ratio P (qLa P σ β γH α) - 1
      ≤ α * (1 / β - 1 / γH) * γH / (σ * Rfun P (β / γH) (qHof P (β / γH) P.qstar)) := this
    _ = _ := by ring

/-- Nosal and Rocheteau (2011), p. 180: with `γ̲ = β`, `q_L(α) → q*` as `α → 0⁺`. -/
theorem tendsto_qLa (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (qLa P σ β γH) (𝓝[>] 0) (𝓝 P.qstar) := by
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  refine tendsto_qstar_of_ratio hS ?_ ?_
  · filter_upwards [hev] with a ha
    have hs := qLa_spec (P := P) hS hσ hβ hβH ha.1 ha.2.le
    exact ⟨hs.1.1, hs.1.2.le⟩
  · set C := (1 / β - 1 / γH) * γH / (σ * Rfun P (β / γH) (qHt P β γH))
    have hup : Tendsto (fun a : ℝ => 1 + a * C) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun a : ℝ => 1 + a * C) := by fun_prop
      have := hc.tendsto 0
      simp only [zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hev] with a ha
      have hs := qLa_spec (P := P) hS hσ hβ hβH ha.1 ha.2.le
      exact one_le_ratio hS hs.1.1 hs.1.2.le
    · filter_upwards [hev] with a ha
      have := ratio_qLa_le (P := P) hS hσ hβ hβH ha.1 ha.2.le
      linarith

/-- Nosal and Rocheteau (2011), p. 181: with `γ̲ = β`, `q_H(α) → q̃_H` as `α → 0⁺`. -/
theorem tendsto_qHa (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (qHa P σ β γH) (𝓝[>] 0) (𝓝 (qHt P β γH)) :=
  ((hasDerivAt_qHof hS (k_lt_one hβ hβH) P.qstar_pos le_rfl).continuousAt.tendsto).comp
    (tendsto_qLa hS hσ hβ hβH)

/-- Nosal and Rocheteau (2011), p. 180, "a change in `α` only has a second-order effect on the
buyer's surplus in the L-state": `0 ≤ S(q*) − S(q_L(α)) ≤ c'(q*) α C (q* − q_L(α))`. -/
theorem surplus_gap_le (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    0 ≤ P.surplus P.qstar - P.surplus (qLa P σ β γH α) ∧
      P.surplus P.qstar - P.surplus (qLa P σ β γH α) ≤
        deriv P.c P.qstar * (α * ((1 / β - 1 / γH) * γH / (σ * Rfun P (β / γH) (qHt P β γH)))) *
          (P.qstar - qLa P σ β γH α) := by
  have hs := qLa_spec (P := P) hS hσ hβ hβH hα0 hα1
  set q := qLa P σ β γH α
  have hq0 := hs.1.1
  have hqs := hs.1.2
  refine ⟨sub_nonneg.mpr (P.qstar_isMaxOn (Set.mem_Ici.mpr hq0.le)), ?_⟩
  have hconc := P.surplus_strictConcaveOn.concaveOn
  have hsl := hconc.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hq0.le)
    (Set.mem_Ici.mpr P.qstar_pos.le) hqs (hasDerivAt_SL hS hq0)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hqs)] at hsl
  have hd : deriv P.u q - deriv P.c q ≤
      deriv P.c P.qstar * (α * ((1 / β - 1 / γH) * γH / (σ * Rfun P (β / γH) (qHt P β γH)))) := by
    rw [deriv_sub_eq hS hq0]
    have h1 := ratio_qLa_le (P := P) hS hσ hβ hβH hα0 hα1
    have h2 := hS.deriv_c_mono hq0 hqs.le
    have h3 := hS.deriv_c_pos hq0
    have h4 := one_le_ratio hS hq0 hqs.le
    calc deriv P.c q * (ratio P q - 1) ≤ deriv P.c P.qstar * (ratio P q - 1) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (h3.le.trans h2)
  have := mul_le_mul_of_nonneg_right hd (sub_pos.mpr hqs).le
  linarith

/-- Nosal and Rocheteau (2011), p. 180: `(S(q_L(α)) − S(q*))/α → 0` as `α → 0⁺`. -/
theorem tendsto_slope_SL (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (fun a => (P.surplus (qLa P σ β γH a) - P.surplus P.qstar) / a) (𝓝[>] 0) (𝓝 0) := by
  set C := (1 / β - 1 / γH) * γH / (σ * Rfun P (β / γH) (qHt P β γH))
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  have hlow : Tendsto (fun a => -(deriv P.c P.qstar * C * (P.qstar - qLa P σ β γH a))) (𝓝[>] 0)
      (𝓝 0) := by
    have := ((tendsto_qLa (P := P) hS hσ hβ hβH).const_sub P.qstar).const_mul
      (deriv P.c P.qstar * C)
    rw [sub_self, mul_zero] at this
    simpa using this.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with a ha
    have h := (surplus_gap_le (P := P) hS hσ hβ hβH ha.1 ha.2.le).2
    rw [le_div_iff₀ ha.1]
    nlinarith
  · filter_upwards [hev] with a ha
    have h := (surplus_gap_le (P := P) hS hσ hβ hβH ha.1 ha.2.le).1
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha.1.le

/-- Nosal and Rocheteau (2011), p. 180: `S(q_L(α)) − S(q*) = o(α)` as `α → 0⁺`. -/
theorem surplus_qLa_isLittleO (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    (fun a => P.surplus (qLa P σ β γH a) - P.surplus P.qstar) =o[𝓝[>] 0] fun a => a := by
  rw [isLittleO_iff_tendsto']
  · exact tendsto_slope_SL hS hσ hβ hβH
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a) h0
    exact absurd h0 ha.ne'

/-- Nosal and Rocheteau (2011), p. 180: "`dq_H/dα|_{α≈0⁺} = 0`": `(q_H(α) − q̃_H)/α → 0` as
`α → 0⁺`, i.e. `q_H` extended by `q̃_H` at `0` has right derivative `0`. -/
theorem tendsto_slope_qHa (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (fun a => (qHa P σ β γH a - qHt P β γH) / a) (𝓝[>] 0) (𝓝 0) := by
  have hk := k_lt_one hβ hβH
  have hd := hasDerivAt_hinv hS hk (surplus_mem_Ioo (P := P) hk P.qstar_pos le_rfl)
  have hS' : Tendsto (fun a => P.surplus (qLa P σ β γH a)) (𝓝[>] 0) (𝓝 (P.surplus P.qstar)) :=
    (hasDerivAt_SL hS P.qstar_pos).continuousAt.tendsto.comp (tendsto_qLa hS hσ hβ hβH)
  have hO := hd.isBigO_sub.comp_tendsto hS'
  have ho := hO.trans_isLittleO (surplus_qLa_isLittleO hS hσ hβ hβH)
  exact ho.tendsto_div_nhds_zero

/-- Nosal and Rocheteau (2011), p. 181: `(S(q_H(α)) − S(q̃_H))/α → 0` as `α → 0⁺`. -/
theorem tendsto_slope_SH (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (fun a => (P.surplus (qHa P σ β γH a) - P.surplus (qHt P β γH)) / a) (𝓝[>] 0)
      (𝓝 0) := by
  have ht := (qHt_lt_qstar (P := P) hβ hβH).1
  have hO := (hasDerivAt_SL hS ht).isBigO_sub.comp_tendsto (tendsto_qHa hS hσ hβ hβH)
  have hlo : (fun a => qHa P σ β γH a - qHt P β γH) =o[𝓝[>] 0] fun a => a := by
    rw [isLittleO_iff_tendsto']
    · exact tendsto_slope_qHa hS hσ hβ hβH
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a) h0
      exact absurd h0 ha.ne'
  exact (hO.trans_isLittleO hlo).tendsto_div_nhds_zero

/-- Nosal and Rocheteau (2011), p. 180 (T7.17): "`dY/dα|_{α≈0⁺} = σ(q_L − q_H) > 0`": with
`γ̲ = β < γ̄`, `(Y(α) − σ q̃_H)/α → σ(q* − q̃_H) > 0` as `α → 0⁺`. -/
theorem tendsto_slope_Y (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (fun a => (Ya P σ β γH a - σ * qHt P β γH) / a) (𝓝[>] 0)
        (𝓝 (σ * (P.qstar - qHt P β γH))) ∧
      0 < σ * (P.qstar - qHt P β γH) := by
  refine ⟨?_, mul_pos hσ (sub_pos.mpr (qHt_lt_qstar hβ hβH).2)⟩
  have h1 := (tendsto_qLa (P := P) hS hσ hβ hβH).sub_const (qHt P β γH)
  have h2 : Tendsto (fun a : ℝ => 1 - a) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun a : ℝ => 1 - a) := by fun_prop
    have := hc.tendsto 0
    simp only [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := (h1.add (h2.mul (tendsto_slope_qHa hS hσ hβ hβH))).const_mul σ
  rw [one_mul, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [Ya]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 181 (T7.17): "`dW/dα|_{α≈0⁺} = σ[S(q_L) − S(q_H)] > 0`": with
`γ̲ = β < γ̄`, `(W(α) − σ S(q̃_H))/α → σ(S(q*) − S(q̃_H)) > 0` as `α → 0⁺`. -/
theorem tendsto_slope_W (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (fun a => (Wa P σ β γH a - σ * P.surplus (qHt P β γH)) / a) (𝓝[>] 0)
        (𝓝 (σ * (P.surplus P.qstar - P.surplus (qHt P β γH)))) ∧
      0 < σ * (P.surplus P.qstar - P.surplus (qHt P β γH)) := by
  have ht := qHt_lt_qstar (P := P) hβ hβH
  refine ⟨?_, mul_pos hσ (sub_pos.mpr (P.surplus_strictMonoOn ⟨ht.1.le, ht.2.le⟩
    ⟨P.qstar_pos.le, le_rfl⟩ ht.2))⟩
  have hSL : Tendsto (fun a => P.surplus (qLa P σ β γH a)) (𝓝[>] 0) (𝓝 (P.surplus P.qstar)) :=
    (hasDerivAt_SL hS P.qstar_pos).continuousAt.tendsto.comp (tendsto_qLa hS hσ hβ hβH)
  have h1 := hSL.sub_const (P.surplus (qHt P β γH))
  have h2 : Tendsto (fun a : ℝ => 1 - a) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun a : ℝ => 1 - a) := by fun_prop
    have := hc.tendsto 0
    simp only [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := (h1.add (h2.mul (tendsto_slope_SH hS hσ hβ hβH))).const_mul σ
  rw [one_mul, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [Wa]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), pp. 180–181 (T7.17), as one-sided derivatives: extending `Y`
and `W` at `α = 0` by their limits, the right derivatives at `0` are `σ(q* − q̃_H) > 0` and
`σ(S(q*) − S(q̃_H)) > 0`. -/
theorem hasDerivWithinAt_Y_W (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    HasDerivWithinAt (Function.update (Ya P σ β γH) 0 (σ * qHt P β γH))
        (σ * (P.qstar - qHt P β γH)) (Set.Ioi 0) 0 ∧
      HasDerivWithinAt (Function.update (Wa P σ β γH) 0 (σ * P.surplus (qHt P β γH)))
        (σ * (P.surplus P.qstar - P.surplus (qHt P β γH))) (Set.Ioi 0) 0 :=
  ⟨hasDerivWithinAt_update (tendsto_slope_Y hS hσ hβ hβH).1,
    hasDerivWithinAt_update (tendsto_slope_W hS hσ hβ hβH).1⟩

/-- Nosal and Rocheteau (2011), p. 181: at `α = 0` the money growth rate is deterministic,
`γ = γ̲ = β`, the Friedman rule holds (`R̄ = β⁻¹`) and every solution of the buyer's problem
(7.3) trades `q*`. -/
theorem alpha_zero_q_eq_qstar (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) {φ m : ℝ} (hφ : 0 < φ)
    (hm0 : 0 ≤ m) (hm : IsMaxOn (obj73 P β σ φ (Rbar 0 β γH * φ)) (Set.Ici 0) m) :
    Rbar 0 β γH = β⁻¹ ∧ tq P (Rbar 0 β γH * φ * m) = P.qstar := by
  have hR : Rbar 0 β γH = β⁻¹ := by
    simp only [Rbar, sub_zero, zero_div, add_zero, one_div]
  have hRp : 0 < Rbar 0 β γH := by
    rw [hR]
    exact inv_pos.mpr hβ
  exact ⟨hR, (uninformed_q_eq_qstar_iff hS hβ hσ hRp hφ hm0 hm).mpr hR⟩

/-- Nosal and Rocheteau (2011), p. 181 (T7.18): "the allocations and output levels are not
continuous at `α = 0`": with `γ̲ = β < γ̄`, `q_H(α) → q̃_H < q*` as `α → 0⁺`, whereas at `α = 0`
the quantity is `q*` (`alpha_zero_q_eq_qstar`); in particular `q_H(α) ↛ q*`. -/
theorem discontinuity_at_zero (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (qHa P σ β γH) (𝓝[>] 0) (𝓝 (qHt P β γH)) ∧ qHt P β γH < P.qstar ∧
      ¬ Tendsto (qHa P σ β γH) (𝓝[>] 0) (𝓝 P.qstar) := by
  have h := tendsto_qHa (P := P) hS hσ hβ hβH
  have hlt := (qHt_lt_qstar (P := P) hβ hβH).2
  exact ⟨h, hlt, fun h' => hlt.ne (tendsto_nhds_unique h h')⟩

/-- Nosal and Rocheteau (2011), pp. 180–182, instance `u = 2√q`, `c = q`, `σ = 1`, `β = γ̲ = 9/10`,
`γ̄ = 11/10` (Fig. 7.6): output rises with `α` at `α = 0⁺`. -/
theorem sqrtLinear_slope_Y_pos :
    Tendsto (fun a => (Ya Examples.sqrtLinear 1 (9 / 10) (11 / 10) a -
        1 * qHt Examples.sqrtLinear (9 / 10) (11 / 10)) / a) (𝓝[>] 0)
        (𝓝 (1 * (Examples.sqrtLinear.qstar - qHt Examples.sqrtLinear (9 / 10) (11 / 10)))) ∧
      0 < 1 * (Examples.sqrtLinear.qstar - qHt Examples.sqrtLinear (9 / 10) (11 / 10)) :=
  tendsto_slope_Y Examples.sqrtLinear_smooth one_pos (by norm_num) (by norm_num)

end NosalRocheteau.InformationInflation.TradeOff

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Informed sellers: the screening menu and its binding constraints

Nosal and Rocheteau (2011), Chapter 7 "Information, Monetary Policy, and the Inflation–Output
Trade-Off", Section 7.5, pp. 184–187, eqs. (7.32)–(7.39), and the appendix "Informed Sellers and
Uninformed Buyers", pp. 189–190, eqs. (7.42)–(7.49).

Sellers know the value of money, buyers do not: with probability `α` it is `φ_L` (high
inflation), with probability `1 − α` it is `φ_H > φ_L`. A buyer holding `m` offers a menu
`{(q_H, d_H), (q_L, d_L)}` (`Menu`) maximising (7.42) (`buyerObj`, equal to (7.32),
`buyerObj_eq_732`) subject to `d_L, d_H ∈ [0, m]`, the participation constraints (7.43)–(7.44)
and the incentive constraints (7.45)–(7.46) (`Feasible`; the main text's (7.33)–(7.36) are the
same four constraints in another order). An optimal menu is `IsOptimal`.

* The binding lemma (pp. 189–190): (7.44) and (7.46) are not both slack
  (`not_ir_H_lt_and_ic_H_lt`), nor are (7.43) and (7.45) (`not_ir_L_lt_and_ic_L_lt`); (7.46) binds
  (`ic_H_eq`); (7.43) binds (`ir_L_eq`); hence (7.47)–(7.48) = (7.37)–(7.38) and the
  informational rent (7.39) (`binding_747_748`, `rent_739`), positive iff `d_L > 0`
  (`rent_pos_iff`).
* For every feasible menu, (7.49) (`ineq_749`), `d_L ≤ d_H` and `q_L ≤ q_H` (`dL_le_dH`,
  `qL_le_qH`), and the menu is either pooling or strictly separating (`pooling_or_separating`).
* Conversely the binding equalities with `d_L ≤ d_H` give a feasible menu
  (`feasible_of_binding`, the reduction of p. 190).

**Printed error (p. 190).** The third step says "the seller would be able to increase his expected
payoff by lowering `q_L` and `q_H`". Lowering the common quantity of a pooling menu does raise the
*seller's* payoff, but it strictly *lowers the buyer's* objective (`lower_q_lowers_buyerObj`,
`lower_q_raises_seller`), so it contradicts nothing; the Lean counterexample
`printed_deviation_fails` exhibits a feasible pooling menu with (7.43) slack where the
printed deviation is feasible and the buyer loses. The deviation that works cuts the common
payment to `c(q)/φ_L` (`pooled_cut_payment`), which is how `ir_L_eq` is proved.
**Wrong cross-reference (p. 190).** "After `φ_H d_H` from (7.50) is substituted into (7.6)": the
substitution is into the objective `u(q_H) − φ_H d_H` of the `S_H^b` problem
(`substitute_750`); (7.6) is the money-demand condition of Section 7.1.

The existence of an optimal menu, which the book omits, is proved in the next module through the
reduction to one variable (`ScreeningReduction.exists_isOptimal`).
-/

namespace NosalRocheteau.InformationInflation.Screening

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), p. 185 and p. 189, eq. (7.42): a menu of terms of trade
`{(q_H, d_H), (q_L, d_L)}`; `(q_L, d_L)` is intended for the seller who knows that the value of
money is `φ_L` (high inflation), `(q_H, d_H)` for the seller who knows it is `φ_H`. -/
structure Menu where
  qL : ℝ
  dL : ℝ
  qH : ℝ
  dH : ℝ

variable (P : DMPrefs) (α φL φH m : ℝ)

/-- Nosal and Rocheteau (2011), p. 189, eq. (7.42): the buyer's expected surplus
`α [u(q_L) − φ_L d_L] + (1 − α) [u(q_H) − φ_H d_H]`. -/
def buyerObj (x : Menu) : ℝ := α * (P.u x.qL - φL * x.dL) + (1 - α) * (P.u x.qH - φH * x.dH)

/-- Nosal and Rocheteau (2011), p. 189: the feasibility constraints `q ≥ 0`, `d_L, d_H ∈ [0, m]`,
the participation constraints (7.43)–(7.44) and the incentive constraints (7.45)–(7.46). In the
main text, p. 186, these are (7.34), (7.33), (7.36), (7.35). -/
structure Feasible (x : Menu) : Prop where
  qL_nonneg : 0 ≤ x.qL
  qH_nonneg : 0 ≤ x.qH
  dL_nonneg : 0 ≤ x.dL
  dL_le : x.dL ≤ m
  dH_nonneg : 0 ≤ x.dH
  dH_le : x.dH ≤ m
  ir_L : P.c x.qL ≤ φL * x.dL
  ir_H : P.c x.qH ≤ φH * x.dH
  ic_L : -P.c x.qH + φL * x.dH ≤ -P.c x.qL + φL * x.dL
  ic_H : -P.c x.qL + φH * x.dL ≤ -P.c x.qH + φH * x.dH

/-- Nosal and Rocheteau (2011), p. 189, eqs. (7.42)–(7.46): the menu `x` solves the buyer's
problem: it is feasible and no feasible menu gives a higher expected surplus. -/
def IsOptimal (x : Menu) : Prop :=
  Feasible P φL φH m x ∧ ∀ y, Feasible P φL φH m y → buyerObj P α φL φH y ≤ buyerObj P α φL φH x

variable {P α φL φH m}

/-- Nosal and Rocheteau (2011), p. 185, eq. (7.32): the objective (7.32) is the objective (7.42)
with the two states listed in the other order. -/
theorem buyerObj_eq_732 (x : Menu) :
    buyerObj P α φL φH x = (1 - α) * (P.u x.qH - φH * x.dH) + α * (P.u x.qL - φL * x.dL) := by
  unfold buyerObj
  ring

/-- Nosal and Rocheteau (2011), p. 189 (continuity of `c`, used in the first step): if
`c(q) < b` at `q ≥ 0`, then `c(q') < b` for some `q' > q`. -/
theorem exists_gt_c_lt {q b : ℝ} (hq : 0 ≤ q) (hb : P.c q < b) : ∃ q', q < q' ∧ P.c q' < b := by
  have hc : ContinuousWithinAt P.c (Set.Ioi q) q :=
    (P.c_continuousOn q (Set.mem_Ici.mpr hq)).mono
      (fun y (hy : q < y) => Set.mem_Ici.mpr (hq.trans hy.le))
  have h : ∀ᶠ y in 𝓝[>] q, P.c y < b := hc.tendsto.eventually (gt_mem_nhds hb)
  obtain ⟨y, hy1, hy2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨y, hy2, hy1⟩

/-- Nosal and Rocheteau (2011), pp. 189–190, first step: at an optimal menu (7.44) and (7.46)
cannot both hold with strict inequality (otherwise raising `q_H` raises the buyer's surplus). -/
theorem not_ir_H_lt_and_ic_H_lt (hα1 : α < 1) {x : Menu} (hx : IsOptimal P α φL φH m x) :
    ¬ (P.c x.qH < φH * x.dH ∧ -P.c x.qL + φH * x.dL < -P.c x.qH + φH * x.dH) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hf, hmax⟩ := hx
  obtain ⟨q', hq', hcq'⟩ := exists_gt_c_lt (P := P) hf.qH_nonneg
    (lt_min h1 (by linarith : P.c x.qH < P.c x.qL - φH * x.dL + φH * x.dH))
  have hq'0 : 0 ≤ q' := hf.qH_nonneg.trans hq'.le
  have hcmono : P.c x.qH < P.c q' :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hf.qH_nonneg) (Set.mem_Ici.mpr hq'0) hq'
  have hu : P.u x.qH < P.u q' :=
    P.u_strictMonoOn (Set.mem_Ici.mpr hf.qH_nonneg) (Set.mem_Ici.mpr hq'0) hq'
  have hb1 := hcq'.trans_le (min_le_left _ _)
  have hb2 := hcq'.trans_le (min_le_right _ _)
  have hy : Feasible P φL φH m ⟨x.qL, x.dL, q', x.dH⟩ :=
    ⟨hf.qL_nonneg, hq'0, hf.dL_nonneg, hf.dL_le, hf.dH_nonneg, hf.dH_le, hf.ir_L, hb1.le,
      by have := hf.ic_L; dsimp only at this ⊢; linarith, by dsimp only; linarith⟩
  have hle := hmax _ hy
  unfold buyerObj at hle
  dsimp only at hle
  nlinarith

/-- Nosal and Rocheteau (2011), pp. 189–190, first step ("by identical reasoning"): at an optimal
menu (7.43) and (7.45) cannot both hold with strict inequality (otherwise raising `q_L` raises the
buyer's surplus). -/
theorem not_ir_L_lt_and_ic_L_lt (hα0 : 0 < α) {x : Menu} (hx : IsOptimal P α φL φH m x) :
    ¬ (P.c x.qL < φL * x.dL ∧ -P.c x.qH + φL * x.dH < -P.c x.qL + φL * x.dL) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hf, hmax⟩ := hx
  obtain ⟨q', hq', hcq'⟩ := exists_gt_c_lt (P := P) hf.qL_nonneg
    (lt_min h1 (by linarith : P.c x.qL < P.c x.qH - φL * x.dH + φL * x.dL))
  have hq'0 : 0 ≤ q' := hf.qL_nonneg.trans hq'.le
  have hcmono : P.c x.qL < P.c q' :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hf.qL_nonneg) (Set.mem_Ici.mpr hq'0) hq'
  have hu : P.u x.qL < P.u q' :=
    P.u_strictMonoOn (Set.mem_Ici.mpr hf.qL_nonneg) (Set.mem_Ici.mpr hq'0) hq'
  have hb1 := hcq'.trans_le (min_le_left _ _)
  have hb2 := hcq'.trans_le (min_le_right _ _)
  have hy : Feasible P φL φH m ⟨q', x.dL, x.qH, x.dH⟩ :=
    ⟨hq'0, hf.qH_nonneg, hf.dL_nonneg, hf.dL_le, hf.dH_nonneg, hf.dH_le, hb1.le, hf.ir_H,
      by dsimp only; linarith, by have := hf.ic_H; dsimp only at this ⊢; linarith⟩
  have hle := hmax _ hy
  unfold buyerObj at hle
  dsimp only at hle
  nlinarith

/-- Nosal and Rocheteau (2011), p. 190, second step: at an optimal menu the incentive constraint
(7.46) of the `H`-seller binds (= (7.35) binding, (7.38)). -/
theorem ic_H_eq (hα1 : α < 1) (hφ : φL ≤ φH) {x : Menu} (hx : IsOptimal P α φL φH m x) :
    -P.c x.qL + φH * x.dL = -P.c x.qH + φH * x.dH := by
  by_contra hne
  have hf := hx.1
  have hlt : -P.c x.qL + φH * x.dL < -P.c x.qH + φH * x.dH := lt_of_le_of_ne hf.ic_H hne
  have hmul : φL * x.dL ≤ φH * x.dL := mul_le_mul_of_nonneg_right hφ hf.dL_nonneg
  have h44 : P.c x.qH < φH * x.dH := by have := hf.ir_L; linarith
  exact not_ir_H_lt_and_ic_H_lt hα1 hx ⟨h44, hlt⟩

/-- Nosal and Rocheteau (2011), p. 190, third step (corrected): if a feasible menu is pooling,
`q_L = q_H = q` and `d_L = d_H = d`, and (7.43) is slack, then cutting the common payment to
`c(q)/φ_L` keeps every constraint and strictly raises the buyer's surplus. -/
theorem pooled_cut_payment (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL ≤ φH)
    {q d : ℝ} (hf : Feasible P φL φH m ⟨q, d, q, d⟩) (hs : P.c q < φL * d) :
    Feasible P φL φH m ⟨q, P.c q / φL, q, P.c q / φL⟩ ∧
      buyerObj P α φL φH ⟨q, d, q, d⟩ < buyerObj P α φL φH ⟨q, P.c q / φL, q, P.c q / φL⟩ := by
  have hc0 := P.c_nonneg hf.qL_nonneg
  have hd' : P.c q / φL < d := by rw [div_lt_iff₀ hφL]; linarith
  have hd'0 : 0 ≤ P.c q / φL := div_nonneg hc0 hφL.le
  have hmul : φL * (P.c q / φL) = P.c q := by field_simp
  have hφH : 0 < φH := hφL.trans_le hφ
  refine ⟨⟨hf.qL_nonneg, hf.qL_nonneg, hd'0, hd'.le.trans hf.dL_le, hd'0, hd'.le.trans hf.dL_le,
    hmul.ge, ?_, le_rfl, le_rfl⟩, ?_⟩
  · dsimp only
    have : φL * (P.c q / φL) ≤ φH * (P.c q / φL) := mul_le_mul_of_nonneg_right hφ hd'0
    linarith
  · unfold buyerObj
    dsimp only
    have h1 : 0 < α * (φL * (d - P.c q / φL)) := mul_pos hα0 (mul_pos hφL (by linarith))
    have h2 : 0 < (1 - α) * (φH * (d - P.c q / φL)) :=
      mul_pos (by linarith) (mul_pos hφH (by linarith))
    nlinarith

/-- Nosal and Rocheteau (2011), p. 190, third step: at an optimal menu the participation
constraint (7.43) of the `L`-seller binds (= (7.34) binding, (7.37)). -/
theorem ir_L_eq (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) {x : Menu}
    (hx : IsOptimal P α φL φH m x) : P.c x.qL = φL * x.dL := by
  by_contra hne
  have hf := hx.1
  have hlt : P.c x.qL < φL * x.dL := lt_of_le_of_ne hf.ir_L hne
  have h45 : -P.c x.qH + φL * x.dH = -P.c x.qL + φL * x.dL := by
    by_contra h2
    exact not_ir_L_lt_and_ic_L_lt hα0 hx ⟨hlt, lt_of_le_of_ne hf.ic_L h2⟩
  have h46 := ic_H_eq hα1 hφ.le hx
  have hd : x.dH = x.dL := by
    have h : (φH - φL) * (x.dH - x.dL) = 0 := by linarith
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (by linarith)
    · linarith
  have hcq : P.c x.qH = P.c x.qL := by rw [hd] at h46; linarith
  have hq : x.qH = x.qL :=
    P.c_strictMonoOn.injOn (Set.mem_Ici.mpr hf.qH_nonneg) (Set.mem_Ici.mpr hf.qL_nonneg) hcq
  obtain ⟨qL, dL, qH, dH⟩ := x
  dsimp only at hq hd hlt
  subst hq hd
  obtain ⟨hy, hgt⟩ := pooled_cut_payment hα0 hα1 hφL hφ.le hf hlt
  exact absurd (hx.2 _ hy) (not_le.mpr hgt)

/-- Nosal and Rocheteau (2011), p. 190, eqs. (7.47)–(7.48) (= (7.37)–(7.38), p. 186): at an
optimal menu the `L`-seller gets no surplus and the `H`-seller's incentive constraint binds, so
`−c(q_H) + φ_H d_H = −c(q_L) + φ_H d_L = (φ_H − φ_L) d_L`. -/
theorem binding_747_748 (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) {x : Menu}
    (hx : IsOptimal P α φL φH m x) :
    -P.c x.qL + φL * x.dL = 0 ∧ -P.c x.qH + φH * x.dH = -P.c x.qL + φH * x.dL ∧
      -P.c x.qL + φH * x.dL = (φH - φL) * x.dL := by
  have h43 := ir_L_eq hα0 hα1 hφL hφ hx
  have h46 := ic_H_eq hα1 hφ.le hx
  refine ⟨by linarith, h46.symm, by linarith⟩

/-- Nosal and Rocheteau (2011), p. 186, eq. (7.39): the informational rent of the seller in the
low-inflation state, `−c(q_H) + φ_H d_H = (φ_H − φ_L) d_L`. -/
theorem rent_739 (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) {x : Menu}
    (hx : IsOptimal P α φL φH m x) : -P.c x.qH + φH * x.dH = (φH - φL) * x.dL := by
  obtain ⟨_, h2, h3⟩ := binding_747_748 hα0 hα1 hφL hφ hx
  rw [h2, h3]

/-- Nosal and Rocheteau (2011), p. 186, eq. (7.38), "`> 0`": at an optimal menu the `H`-seller's
rent is positive iff `d_L > 0`. -/
theorem rent_pos_iff (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) {x : Menu}
    (hx : IsOptimal P α φL φH m x) : 0 < -P.c x.qH + φH * x.dH ↔ 0 < x.dL := by
  rw [rent_739 hα0 hα1 hφL hφ hx]
  constructor
  · intro h
    by_contra h'
    have : (φH - φL) * x.dL ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp h')
    linarith
  · intro h
    exact mul_pos (by linarith) h

/-- Nosal and Rocheteau (2011), p. 190, eq. (7.49): for every feasible menu,
`φ_L (d_H − d_L) ≤ c(q_H) − c(q_L) ≤ φ_H (d_H − d_L)` (a rearrangement of (7.45)–(7.46)). -/
theorem ineq_749 {x : Menu} (hf : Feasible P φL φH m x) :
    φL * (x.dH - x.dL) ≤ P.c x.qH - P.c x.qL ∧ P.c x.qH - P.c x.qL ≤ φH * (x.dH - x.dL) := by
  have h1 := hf.ic_L
  have h2 := hf.ic_H
  constructor <;> linarith

/-- Nosal and Rocheteau (2011), p. 190 and p. 186: for every feasible menu, `d_L ≤ d_H` (sellers
in the high-inflation state receive less money). -/
theorem dL_le_dH (hφ : φL < φH) {x : Menu} (hf : Feasible P φL φH m x) : x.dL ≤ x.dH := by
  obtain ⟨h1, h2⟩ := ineq_749 hf
  by_contra h
  have : φH * (x.dH - x.dL) < φL * (x.dH - x.dL) :=
    mul_lt_mul_of_neg_right hφ (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), p. 190 ("It also implies that `q_L ≤ q_H`") and p. 186: for every
feasible menu, `q_L ≤ q_H`. -/
theorem qL_le_qH (hφL : 0 < φL) (hφ : φL < φH) {x : Menu} (hf : Feasible P φL φH m x) :
    x.qL ≤ x.qH := by
  obtain ⟨h1, _⟩ := ineq_749 hf
  have hd := dL_le_dH hφ hf
  have : 0 ≤ φL * (x.dH - x.dL) := mul_nonneg hφL.le (by linarith)
  exact (P.c_strictMonoOn.le_iff_le (Set.mem_Ici.mpr hf.qL_nonneg)
    (Set.mem_Ici.mpr hf.qH_nonneg)).mp (by linarith)

/-- Nosal and Rocheteau (2011), pp. 186–187: every feasible menu is either pooling, `d_L = d_H`
and `q_L = q_H`, or strictly separating, `d_L < d_H` and `q_L < q_H`. -/
theorem pooling_or_separating (hφL : 0 < φL) (hφ : φL < φH) {x : Menu}
    (hf : Feasible P φL φH m x) :
    (x.dL = x.dH ∧ x.qL = x.qH) ∨ (x.dL < x.dH ∧ x.qL < x.qH) := by
  obtain ⟨h1, h2⟩ := ineq_749 hf
  have hq0 := Set.mem_Ici.mpr hf.qL_nonneg
  have hq1 := Set.mem_Ici.mpr hf.qH_nonneg
  rcases (dL_le_dH hφ hf).lt_or_eq with h | h
  · right
    refine ⟨h, (P.c_strictMonoOn.lt_iff_lt hq0 hq1).mp ?_⟩
    have : 0 < φL * (x.dH - x.dL) := mul_pos hφL (by linarith)
    linarith
  · left
    refine ⟨h, P.c_strictMonoOn.injOn hq0 hq1 ?_⟩
    rw [h, sub_self, mul_zero] at h1 h2
    linarith

/-- Nosal and Rocheteau (2011), p. 190, the reduction: a menu with `q ≥ 0`, `d_L ∈ [0, m]`,
`d_H ≤ m`, the binding equalities (7.47)–(7.48) and `d_L ≤ d_H` is feasible ((7.44) follows from
(7.48), and (7.45) from `d_L ≤ d_H`). -/
theorem feasible_of_binding (hφ : φL ≤ φH) {x : Menu} (hqL : 0 ≤ x.qL) (hqH : 0 ≤ x.qH)
    (hdL : 0 ≤ x.dL) (hdLm : x.dL ≤ m) (hdHm : x.dH ≤ m) (h747 : P.c x.qL = φL * x.dL)
    (h748 : -P.c x.qH + φH * x.dH = (φH - φL) * x.dL) (hd : x.dL ≤ x.dH) :
    Feasible P φL φH m x := by
  have hr : 0 ≤ (φH - φL) * x.dL := mul_nonneg (by linarith) hdL
  have hr2 : 0 ≤ (φH - φL) * (x.dH - x.dL) := mul_nonneg (by linarith) (by linarith)
  refine ⟨hqL, hqH, hdL, hdLm, hdL.trans hd, hdHm, h747.le, by linarith, ?_, by linarith⟩
  nlinarith

/-- Nosal and Rocheteau (2011), p. 190, eq. (7.45) "holds whenever `d_L ≤ d_H`": under the binding
equalities (7.47)–(7.48) and `φ_L < φ_H`, (7.45) holds iff `d_L ≤ d_H`. -/
theorem ic_L_iff_of_binding (hφ : φL < φH) {x : Menu} (h747 : P.c x.qL = φL * x.dL)
    (h748 : -P.c x.qH + φH * x.dH = (φH - φL) * x.dL) :
    -P.c x.qH + φL * x.dH ≤ -P.c x.qL + φL * x.dL ↔ x.dL ≤ x.dH := by
  have key : -P.c x.qH + φL * x.dH - (-P.c x.qL + φL * x.dL) = (φH - φL) * (x.dL - x.dH) := by
    linarith
  constructor
  · intro h
    by_contra h'
    have : 0 < (φH - φL) * (x.dL - x.dH) := mul_pos (by linarith) (by linarith)
    linarith
  · intro h
    have : (φH - φL) * (x.dL - x.dH) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (by linarith)
    linarith

/-- Nosal and Rocheteau (2011), p. 190 (the reference "(7.6)" should be to the objective of the
`S_H^b` problem): under the constraint (7.50), `−c(q_H) + φ_H d_H = (φ_H − φ_L) d_L`, the
objective `u(q_H) − φ_H d_H` equals `u(q_H) − c(q_H) − (φ_H − φ_L) d_L`. -/
theorem substitute_750 {qH dH dL : ℝ} (h : -P.c qH + φH * dH = (φH - φL) * dL) :
    P.u qH - φH * dH = P.u qH - P.c qH - (φH - φL) * dL := by
  linarith

/-- Nosal and Rocheteau (2011), p. 190, third step (printed error): lowering the common quantity
of a pooling menu from `q` to `q' ∈ [0, q)` strictly lowers the buyer's expected surplus (for
every `α`, since the two states then receive the same terms). -/
theorem lower_q_lowers_buyerObj {q q' d : ℝ} (hq' : 0 ≤ q')
    (hlt : q' < q) : buyerObj P α φL φH ⟨q', d, q', d⟩ < buyerObj P α φL φH ⟨q, d, q, d⟩ := by
  have hu := P.u_strictMonoOn (Set.mem_Ici.mpr hq') (Set.mem_Ici.mpr (hq'.trans hlt.le)) hlt
  unfold buyerObj
  dsimp only
  nlinarith

/-- Nosal and Rocheteau (2011), p. 190, third step (printed error): lowering the common quantity
of a pooling menu does raise the seller's payoff `−c(q) + φ d` in either state, which is what the
printed sentence asserts, but that is no contradiction with the buyer's optimality. -/
theorem lower_q_raises_seller {φ q q' d : ℝ} (hq' : 0 ≤ q') (hlt : q' < q) :
    -P.c q + φ * d < -P.c q' + φ * d := by
  have := P.c_strictMonoOn (Set.mem_Ici.mpr hq') (Set.mem_Ici.mpr (hq'.trans hlt.le)) hlt
  linarith

/-- Nosal and Rocheteau (2011), p. 190, third step (Lean counterexample to the printed argument):
with `u = 2√q`, `c = q`, `α = 1/2`, `φ_L = 1`, `φ_H = 2`, `m = 2`, the pooling menu
`q_L = q_H = 1`, `d_L = d_H = 2` is feasible with (7.43) slack, the printed deviation to
`q_L = q_H = 0` is feasible, and it strictly lowers the buyer's expected surplus. -/
theorem printed_deviation_fails :
    Feasible Examples.sqrtLinear 1 2 2 ⟨1, 2, 1, 2⟩ ∧ Examples.sqrtLinear.c 1 < 1 * 2 ∧
      Feasible Examples.sqrtLinear 1 2 2 ⟨0, 2, 0, 2⟩ ∧
      buyerObj Examples.sqrtLinear (1 / 2) 1 2 ⟨0, 2, 0, 2⟩ <
        buyerObj Examples.sqrtLinear (1 / 2) 1 2 ⟨1, 2, 1, 2⟩ := by
  have hc : ∀ q, Examples.sqrtLinear.c q = q := fun _ => rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    lower_q_lowers_buyerObj le_rfl one_pos⟩ <;>
    simp only [hc] <;> norm_num

end NosalRocheteau.InformationInflation.Screening

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Informed sellers: the two-step reduction of the screening problem

Nosal and Rocheteau (2011), Chapter 7, appendix "Informed Sellers and Uninformed Buyers",
pp. 190–192, eqs. (7.50)–(7.59).

The buyer's problem of `Screening` is solved in two steps.

**Step 1, the `H`-state (7.50)–(7.53).** Given `d_L`, the buyer chooses `(q_H, d_H)` with
`−c(q_H) + φ_H d_H = (φ_H − φ_L) d_L` and `d_H ≤ m`. This is the Ch 4 take-it-or-leave-it problem
with real balances `φ_H m − (φ_H − φ_L) d_L` (`budgetH`): `q_H = q(φ_H m − (φ_H − φ_L) d_L)`
(`qHof`), `S_H^b(d_L) = S(φ_H m − (φ_H − φ_L) d_L) − (φ_H − φ_L) d_L` (`SHb`; `SHb_attained`,
`le_SHb`, `SHb_unique`), which is (7.52) or (7.53) (`SHb_eq_752`, `SHb_eq_753`). `S_H^b` is
strictly decreasing (`SHb_strictAntiOn`), concave (`SHb_concaveOn`, the book's "easy to check"),
and differentiable wherever the budget is positive, including the kink `c(q*) + (φ_H − φ_L) d_L =
φ_H m`, with `S_H^b'(d_L) = −(φ_H − φ_L) u'(q_H)/c'(q_H)` (`hasDerivAt_SHb`, `hasDerivAt_SHb_752`,
`hasDerivAt_SHb_753`; at the kink both lines agree because `u'(q*) = c'(q*)`,
`hasDerivAt_tS_ratio`); `q_H(d_L)` is nonincreasing (`qHof_antitoneOn`).

**Step 2, the `L`-state (7.54)–(7.56).** With `d_L = c(q_L)/φ_L` the buyer maximises
`F(q_L) = (1 − α) S_H^b(c(q_L)/φ_L) + α [u(q_L) − c(q_L)]` (`Fobj`) over `[0, c⁻¹(φ_L m)]`
(`Qmax`). A menu is optimal iff it is generated in this way from a maximiser of `F`
(`isOptimal_iff`); an optimal menu exists (`exists_isMaxOn_Fobj`, `exists_isOptimal`: the
existence the book omits). `F` is strictly concave (`Fobj_strictConcaveOn`), so its maximiser is
unique (`isMaxOn_unique`), positive (`pos_of_isMaxOn`; so the rent (7.38) is positive,
`rent_pos_of_isOptimal`) and at most `q*` (`le_qstar_of_isMaxOn`);
its derivative is the left side of (7.57) (`Fderiv`, `hasDerivAt_Fobj`), which vanishes at an
interior optimum (`foc_757`) and characterises it (`isMaxOn_of_foc`).

**The three cases.** Case 1 (7.58): if `c(q*) + ((φ_H − φ_L)/φ_L) c(q̃_L) ≤ φ_H m` (equivalently the
book's `m ≥ c(q̃_L)/φ_L + [c(q*) − c(q̃_L)]/φ_H`, `case1_condition_iff`), then `q_L = q̃_L < q*`
(`qtilde`, `qtilde_mem`, `ratio_qtilde`, `eq_qtilde_iff`) and `q_H = q*` (`case1`), and conversely
(`case1_converse`). Case 2 (7.59): an interior optimum with `d_H ≤ m` binding solves (7.59)
(`case2_759`); (7.59) has at most one root (`root_759_unique`), below `q*` (`root_759_lt_qstar`);
`d_L ≤ m` iff `q_L ≤ q_H` (`case2_dL_iff`); the ratio of (7.59) (`ratio_quotient_759`). Case 3:
`q_L = q_H = c⁻¹(φ_L m)` is optimal iff `α φ_L ≤ (u'/c')(c⁻¹(φ_L m)) (φ_L − (1 − α) φ_H)`
(`case3_iff`).

**The threshold (corrected).** The book says the case-2/3 threshold "exists if
`φ_L > (1 − α) φ_H`". It exists *iff* `φ_L > (1 − α) φ_H` (`threshold_exists_iff`); then `d_L ≤ m`
binds iff `φ_L m ≤ c(q̄)` with `q̄` the root of the book's threshold equation (`qbar3`,
`threshold_eq`, `case3_iff_threshold`); if `φ_L ≤ (1 − α) φ_H`, `d_L ≤ m` never binds
(`never_case3`), a case the book does not treat. Both optimal quantities are nondecreasing in
`m` (`qL_mono_m`, `qH_mono_m`).

Instances with `u = 2√q`, `c = q`: `q̃_L` in closed form (`sqrtLinear_qtilde`); with `α = 3/4`,
`φ_L = 1`, `φ_H = 2`, `q̃_L = 9/16`, `q̄ = 4/9`, case 1 for `m ≥ 25/32`, case 3 iff `m ≤ 4/9`
(`sqrtLinear_qtilde_num`, `sqrtLinear_qbar3_num`, `sqrtLinear_case1`, `sqrtLinear_case3_iff`);
with `α = 1/2` case 3 never occurs (`sqrtLinear_never_case3`).
-/

namespace NosalRocheteau.InformationInflation.ScreeningReduction

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-! ## Calculus tools -/

/-- Nosal and Rocheteau (2011), p. 191 (concavity used for the first-order conditions): a concave
function lies below its tangent, `f(y) ≤ f(x) + f'(x)(y − x)`. -/
theorem concave_le_tangent {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f) {x y d : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hd : HasDerivAt f d x) : f y ≤ f x + d * (y - x) := by
  rcases lt_trichotomy y x with h | h | h
  · have hs := hf.le_slope_of_hasDerivAt hy hx h hd
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith
  · rw [h, sub_self, mul_zero, add_zero]
  · have hs := hf.slope_le_of_hasDerivAt hx hy h hd
    rw [slope_def_field] at hs
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    linarith

/-- Nosal and Rocheteau (2011), p. 192 (corner of the `q_L` problem): if `f'(x) < 0`, then
`f(y) > f(x)` at some `y ∈ (a, x)`, for any `a < x`. -/
theorem exists_left_gt_of_deriv_neg {f : ℝ → ℝ} {x d a : ℝ} (hd : HasDerivAt f d x)
    (hneg : d < 0) (ha : a < x) : ∃ y, a < y ∧ y < x ∧ f x < f y := by
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ • (f (x + t) - f x) < 0 :=
    hd.tendsto_slope_zero_left.eventually (gt_mem_nhds hneg)
  obtain ⟨t, ht1, ht2⟩ := (hev.and (Ioo_mem_nhdsLT (show a - x < 0 by linarith))).exists
  refine ⟨x + t, by linarith [ht2.1], by linarith [ht2.2], ?_⟩
  rw [smul_eq_mul] at ht1
  by_contra hc
  have : 0 ≤ t⁻¹ * (f (x + t) - f x) :=
    mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht2.2.le) (by linarith [not_lt.mp hc])
  linarith

/-- Nosal and Rocheteau (2011), p. 192 (interior of the `q_L` problem): if `f'(x) > 0`, then
`f(y) > f(x)` at some `y ∈ (x, b)`, for any `b > x`. -/
theorem exists_right_gt_of_deriv_pos {f : ℝ → ℝ} {x d b : ℝ} (hd : HasDerivAt f d x)
    (hpos : 0 < d) (hb : x < b) : ∃ y, x < y ∧ y < b ∧ f x < f y := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (f (x + t) - f x) :=
    hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  obtain ⟨t, ht1, ht2⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < b - x by linarith))).exists
  refine ⟨x + t, by linarith [ht2.1], by linarith [ht2.2], ?_⟩
  rw [smul_eq_mul] at ht1
  by_contra hc
  have : t⁻¹ * (f (x + t) - f x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht2.1.le) (by linarith [not_lt.mp hc])
  linarith

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), p. 192 ("the left side of (7.59) is decreasing from `∞`"): under
`DMPrefs.Smooth`, `u'(q)/c'(q) → ∞` as `q → 0⁺`. -/
theorem tendsto_ratio (hS : P.Smooth) : Tendsto (ratio P) (𝓝[>] 0) atTop := by
  have hc1 := hS.deriv_c_pos (by norm_num : (0 : ℝ) < 1)
  refine tendsto_atTop_mono' _ ?_ (hS.deriv_u_tendsto.atTop_div_const hc1)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
    hS.deriv_u_tendsto.eventually_gt_atTop 0] with q hq hu
  exact div_le_div_of_nonneg_left hu.le (hS.deriv_c_pos hq.1) (hS.deriv_c_mono hq.1 hq.2.le)

/-- Nosal and Rocheteau (2011), p. 17: under `DMPrefs.Smooth`, `u'(q*)/c'(q*) = 1`. -/
theorem ratio_qstar (hS : P.Smooth) : ratio P P.qstar = 1 := by
  rw [ratio, hS.deriv_u_qstar, div_self (hS.deriv_c_pos P.qstar_pos).ne']

/-- Nosal and Rocheteau (2011), (7.57): under `DMPrefs.Smooth`, `u'(q) = (u'(q)/c'(q)) c'(q)` for
`q > 0`. -/
theorem deriv_u_eq_ratio_mul (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    deriv P.u q = ratio P q * deriv P.c q := by
  rw [ratio, div_mul_cancel₀ _ (hS.deriv_c_pos hq).ne']

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.2: the take-it-or-leave-it surplus is nondecreasing
in real balances on `[0, ∞)`. -/
theorem tS_monotoneOn : MonotoneOn (tS P) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [tS_eq_surplus, tS_eq_surplus]
  have hq := tioli_qMonotone (P := P) (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) hxy
  exact P.surplus_strictMonoOn.monotoneOn ⟨tq_nonneg x, tq_le_qstar hx⟩
    ⟨tq_nonneg y, tq_le_qstar hy⟩ hq

/-- Nosal and Rocheteau (2011), (7.52)–(7.53) (differentiability at the kink): under
`DMPrefs.Smooth`, the take-it-or-leave-it surplus has derivative `u'(q(z))/c'(q(z)) − 1` at every
`z > 0`, including the satiation point `z = c(q*)`, where it is `0`. -/
theorem hasDerivAt_tS_ratio (hS : P.Smooth) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (tS P) (ratio P (tq P z) - 1) z := by
  rcases lt_trichotomy z (P.c P.qstar) with h | h | h
  · rw [tq_of_lt h]
    exact hasDerivAt_tS hS hz h
  · subst h
    rw [tq_of_le le_rfl, ratio_qstar hS, sub_self]
    have hL : HasDerivWithinAt (tS P) 0 (Set.Iic (P.c P.qstar)) (P.c P.qstar) := by
      refine (hasDerivAt_g_zbar hS).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (tS_eq_g (zbar_pos P).le le_rfl)
      filter_upwards [Ioc_mem_nhdsLE (zbar_pos P)] with y hy
      exact tS_eq_g hy.1.le hy.2
    have hR : HasDerivWithinAt (tS P) 0 (Set.Ici (P.c P.qstar)) (P.c P.qstar) :=
      (hasDerivWithinAt_const (P.c P.qstar) (Set.Ici (P.c P.qstar)) (P.surplus P.qstar)).congr
        (fun y hy => tS_of_le hy) (tS_of_le le_rfl)
    have hU := hL.union hR
    rw [Set.Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · rw [tq_of_le h.le, ratio_qstar hS, sub_self]
    refine (hasDerivAt_const z (P.surplus P.qstar)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact tS_of_le (le_of_lt hy)

/-! ## The `H`-state problem (7.50)–(7.53) -/

variable (P) (α φL φH m : ℝ)

/-- Nosal and Rocheteau (2011), p. 190, (7.50)–(7.51): the real resources left for the `H`-seller's
production, `φ_H m − (φ_H − φ_L) d_L`, once his informational rent is paid. -/
def budgetH (dL : ℝ) : ℝ := φH * m - (φH - φL) * dL

/-- Nosal and Rocheteau (2011), p. 191: the `H`-state quantity `q_H(d_L)`: `q*` if
`c(q*) + (φ_H − φ_L) d_L ≤ φ_H m`, `c⁻¹(φ_H m − (φ_H − φ_L) d_L)` otherwise. -/
noncomputable def qHof (dL : ℝ) : ℝ := tq P (budgetH φL φH m dL)

/-- Nosal and Rocheteau (2011), p. 191: the `H`-state payment, `φ_H d_H = c(q_H) + (φ_H − φ_L) d_L`
from (7.50). -/
noncomputable def dHof (dL : ℝ) : ℝ := (P.c (qHof P φL φH m dL) + (φH - φL) * dL) / φH

/-- Nosal and Rocheteau (2011), p. 190, (7.50)–(7.53): the buyer's surplus in the `H`-state,
`S_H^b(d_L) = S(φ_H m − (φ_H − φ_L) d_L) − (φ_H − φ_L) d_L` with `S` the take-it-or-leave-it
surplus of Ch 4. -/
noncomputable def SHb (dL : ℝ) : ℝ := tS P (budgetH φL φH m dL) - (φH - φL) * dL

variable {P α φL φH m}

/-- Nosal and Rocheteau (2011), p. 190: for `d_L ∈ [0, m]`, the `H`-budget is at least `φ_L m`. -/
theorem budgetH_ge (hφ : φL ≤ φH) {dL : ℝ} (hdL : dL ≤ m) :
    φL * m ≤ budgetH φL φH m dL := by
  unfold budgetH
  nlinarith

/-- Nosal and Rocheteau (2011), p. 190: `budgetH` at `d_L = c(q)/φ_L` rewritten. -/
theorem budgetH_c_div (hφL : 0 < φL) (q : ℝ) :
    budgetH φL φH m (P.c q / φL) = φH * m - (φH - φL) / φL * P.c q := by
  unfold budgetH
  field_simp

/-- Nosal and Rocheteau (2011), p. 191, (7.50)–(7.51): the terms `(q_H(d_L), d_H(d_L))` satisfy
(7.50), `d_H ∈ [0, m]`, and attain `S_H^b(d_L)`. -/
theorem SHb_attained (hφL : 0 ≤ φL) (hφ : φL < φH) {dL : ℝ} (hdL0 : 0 ≤ dL) (hdL : dL ≤ m) :
    0 ≤ qHof P φL φH m dL ∧
      -P.c (qHof P φL φH m dL) + φH * dHof P φL φH m dL = (φH - φL) * dL ∧
      0 ≤ dHof P φL φH m dL ∧ dHof P φL φH m dL ≤ m ∧
      P.u (qHof P φL φH m dL) - φH * dHof P φL φH m dL = SHb P φL φH m dL := by
  have hφH : 0 < φH := lt_of_le_of_lt hφL hφ
  have hB : 0 ≤ budgetH φL φH m dL := le_trans (by nlinarith [hdL0.trans hdL])
    (budgetH_ge hφ.le hdL)
  have hctq := c_tq_le (P := P) hB
  have hc0 := P.c_nonneg (tq_nonneg (P := P) (budgetH φL φH m dL))
  have hmul : φH * dHof P φL φH m dL = P.c (qHof P φL φH m dL) + (φH - φL) * dL := by
    unfold dHof; field_simp
  refine ⟨tq_nonneg _, by linarith, ?_, ?_, ?_⟩
  · unfold dHof
    exact div_nonneg (by unfold qHof; nlinarith) hφH.le
  · have hq : P.c (qHof P φL φH m dL) ≤ budgetH φL φH m dL := hctq
    have hBe : budgetH φL φH m dL = φH * m - (φH - φL) * dL := rfl
    have : φH * dHof P φL φH m dL ≤ φH * m := by
      rw [hmul]; linarith
    exact le_of_mul_le_mul_left this hφH
  · rw [hmul, SHb, tS_eq_surplus]
    unfold qHof DMPrefs.surplus
    ring

/-- Nosal and Rocheteau (2011), p. 190, (7.50)–(7.51): `S_H^b(d_L)` is an upper bound of the
`H`-state problem: every `(q_H, d_H)` with `q_H ≥ 0`, `d_H ≤ m` and (7.50) gives
`u(q_H) − φ_H d_H ≤ S_H^b(d_L)`. -/
theorem le_SHb {dL qH dH : ℝ} (hqH : 0 ≤ qH) (hdH : dH ≤ m) (hφH : 0 ≤ φH)
    (h750 : -P.c qH + φH * dH = (φH - φL) * dL) :
    P.u qH - φH * dH ≤ SHb P φL φH m dL := by
  have hcB : P.c qH ≤ budgetH φL φH m dL := by
    unfold budgetH; nlinarith
  have hB : 0 ≤ budgetH φL φH m dL := (P.c_nonneg hqH).trans hcB
  have hmax := (tioli_isMaxOn (P := P) hB).2
    (show MoneyInEquilibrium.TakeItOrLeaveIt.Feasible (P := P) (budgetH φL φH m dL)
      (qH, P.c qH) from ⟨hqH, le_rfl, hcB⟩)
  simp only [Set.mem_ofPred_eq] at hmax
  have hS : tS P (budgetH φL φH m dL) = P.u (tq P (budgetH φL φH m dL)) -
      P.c (tq P (budgetH φL φH m dL)) := rfl
  rw [SHb, hS]
  linarith

/-- Nosal and Rocheteau (2011), p. 191: the solution of the `H`-state problem is unique: if
`(q_H, d_H)` satisfies (7.50), `q_H ≥ 0`, `d_H ≤ m` and attains `S_H^b(d_L)`, then
`q_H = q_H(d_L)` and `d_H = d_H(d_L)`. -/
theorem SHb_unique (hφ : φL < φH) (hφL : 0 ≤ φL) {dL qH dH : ℝ} (hqH : 0 ≤ qH) (hdH : dH ≤ m)
    (h750 : -P.c qH + φH * dH = (φH - φL) * dL) (hge : SHb P φL φH m dL ≤ P.u qH - φH * dH) :
    qH = qHof P φL φH m dL ∧ dH = dHof P φL φH m dL := by
  have hφH : 0 < φH := lt_of_le_of_lt hφL hφ
  have hcB : P.c qH ≤ budgetH φL φH m dL := by
    unfold budgetH; nlinarith
  have hB : 0 ≤ budgetH φL φH m dL := (P.c_nonneg hqH).trans hcB
  have hS : tS P (budgetH φL φH m dL) = P.u (tq P (budgetH φL φH m dL)) -
      P.c (tq P (budgetH φL φH m dL)) := rfl
  have hp := tioli_unique (P := P) hB (p := (qH, P.c qH)) ⟨hqH, le_rfl, hcB⟩
    (by rw [SHb, hS] at hge; dsimp only; linarith)
  have hq : qH = qHof P φL φH m dL := (Prod.mk.inj hp).1
  refine ⟨hq, ?_⟩
  unfold dHof
  rw [← hq]
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), p. 191, eq. (7.52): if `c(q*) + (φ_H − φ_L) d_L ≤ φ_H m`, then
`q_H = q*` and `S_H^b(d_L) = u(q*) − c(q*) − (φ_H − φ_L) d_L`. -/
theorem SHb_eq_752 {dL : ℝ} (h : P.c P.qstar + (φH - φL) * dL ≤ φH * m) :
    qHof P φL φH m dL = P.qstar ∧
      SHb P φL φH m dL = P.u P.qstar - P.c P.qstar - (φH - φL) * dL := by
  have hB : P.c P.qstar ≤ budgetH φL φH m dL := by unfold budgetH; linarith
  refine ⟨tq_of_le hB, ?_⟩
  rw [SHb, tS_of_le hB]
  rfl

/-- Nosal and Rocheteau (2011), p. 191, eq. (7.53): if `c(q*) + (φ_H − φ_L) d_L > φ_H m` (and the
budget is nonnegative), then `q_H = c⁻¹(φ_H m − (φ_H − φ_L) d_L)` and
`S_H^b(d_L) = u ∘ c⁻¹(φ_H m − (φ_H − φ_L) d_L) − φ_H m`. -/
theorem SHb_eq_753 {dL : ℝ} (h : φH * m < P.c P.qstar + (φH - φL) * dL)
    (hB : 0 ≤ budgetH φL φH m dL) :
    qHof P φL φH m dL = P.cinv (φH * m - (φH - φL) * dL) ∧
      SHb P φL φH m dL = P.u (P.cinv (φH * m - (φH - φL) * dL)) - φH * m := by
  have hlt : budgetH φL φH m dL < P.c P.qstar := by unfold budgetH; linarith
  refine ⟨tq_of_lt hlt, ?_⟩
  rw [SHb, tS_eq_g hB hlt.le, g]
  unfold budgetH
  ring

/-- Nosal and Rocheteau (2011), p. 191 ("`q_H` is a decreasing function of `d_L`"): `q_H(d_L)` is
nonincreasing on `[0, m]`, constant (`= q*`) where (7.52) applies. -/
theorem qHof_antitoneOn (hφL : 0 ≤ φL) (hφ : φL ≤ φH) :
    AntitoneOn (qHof P φL φH m) (Set.Icc 0 m) := by
  intro x hx y hy hxy
  have hBx : 0 ≤ budgetH φL φH m x := le_trans (by nlinarith [hx.1.trans hx.2])
    (budgetH_ge hφ hx.2)
  have hBy : 0 ≤ budgetH φL φH m y := le_trans (by nlinarith [hy.1.trans hy.2])
    (budgetH_ge hφ hy.2)
  have hle : budgetH φL φH m y ≤ budgetH φL φH m x := by unfold budgetH; nlinarith
  exact tioli_qMonotone (P := P) (Set.mem_Ici.mpr hBy) (Set.mem_Ici.mpr hBx) hle

/-- Nosal and Rocheteau (2011), p. 191 ("`S_H^b(d_L)` is a decreasing function of `d_L`"):
`S_H^b` is strictly decreasing on `[0, m]` when `φ_L < φ_H`. -/
theorem SHb_strictAntiOn (hφL : 0 ≤ φL) (hφ : φL < φH) :
    StrictAntiOn (SHb P φL φH m) (Set.Icc 0 m) := by
  intro x hx y hy hxy
  have hBx : 0 ≤ budgetH φL φH m x := le_trans (by nlinarith [hx.1.trans hx.2])
    (budgetH_ge hφ.le hx.2)
  have hBy : 0 ≤ budgetH φL φH m y := le_trans (by nlinarith [hy.1.trans hy.2])
    (budgetH_ge hφ.le hy.2)
  have hle : budgetH φL φH m y ≤ budgetH φL φH m x := by unfold budgetH; nlinarith
  have hmono := tS_monotoneOn (P := P) (Set.mem_Ici.mpr hBy) (Set.mem_Ici.mpr hBx) hle
  have : (φH - φL) * x < (φH - φL) * y := mul_lt_mul_of_pos_left hxy (by linarith)
  unfold SHb
  linarith

/-- Nosal and Rocheteau (2011), p. 191 ("it is easy to check that `S_H^b(d_L)` is a concave function
of `d_L`", not proved in the book): `S_H^b` is concave on `[0, m]`. -/
theorem SHb_concaveOn (hφL : 0 ≤ φL) (hφ : φL ≤ φH) :
    ConcaveOn ℝ (Set.Icc 0 m) (SHb P φL φH m) := by
  refine ⟨convex_Icc 0 m, fun x hx y hy a b ha hb hab => ?_⟩
  have hBx : 0 ≤ budgetH φL φH m x := le_trans (by nlinarith [hx.1.trans hx.2])
    (budgetH_ge hφ hx.2)
  have hBy : 0 ≤ budgetH φL φH m y := le_trans (by nlinarith [hy.1.trans hy.2])
    (budgetH_ge hφ hy.2)
  have hc := (tS_concaveOn (P := P)).2 (Set.mem_Ici.mpr hBx) (Set.mem_Ici.mpr hBy) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have hlin : budgetH φL φH m (a * x + b * y) =
      a * budgetH φL φH m x + b * budgetH φL φH m y := by
    unfold budgetH
    have : b = 1 - a := by linarith
    subst this
    ring
  unfold SHb
  rw [hlin]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 191 (`S_H^b` "is differentiable"): under `DMPrefs.Smooth`, at
every `d_L` with a positive `H`-budget, `S_H^b'(d_L) = −(φ_H − φ_L) u'(q_H)/c'(q_H)` with
`q_H = q_H(d_L)` (which is `−(φ_H − φ_L)` when `q_H = q*`). -/
theorem hasDerivAt_SHb (hS : P.Smooth) {dL : ℝ} (hB : 0 < budgetH φL φH m dL) :
    HasDerivAt (SHb P φL φH m) (-(φH - φL) * ratio P (qHof P φL φH m dL)) dL := by
  have hb : HasDerivAt (budgetH φL φH m) (-(φH - φL)) dL := by
    have h := ((hasDerivAt_id dL).const_mul (φH - φL)).const_sub (φH * m)
    rw [mul_one] at h
    exact h
  have h1 := (hasDerivAt_tS_ratio hS hB).comp dL hb
  have h2 := h1.sub ((hasDerivAt_id dL).const_mul (φH - φL))
  convert h2 using 1
  · rfl
  · unfold qHof
    ring

/-- Nosal and Rocheteau (2011), p. 191, first line of the derivative of (7.52): if
`c(q*) + (φ_H − φ_L) d_L ≤ φ_H m`, then `S_H^b'(d_L) = −(φ_H − φ_L)`. -/
theorem hasDerivAt_SHb_752 (hS : P.Smooth) {dL : ℝ}
    (h : P.c P.qstar + (φH - φL) * dL ≤ φH * m) :
    HasDerivAt (SHb P φL φH m) (-(φH - φL)) dL := by
  have hB : 0 < budgetH φL φH m dL := by unfold budgetH; linarith [zbar_pos P]
  have := hasDerivAt_SHb hS hB
  rwa [(SHb_eq_752 h).1, ratio_qstar hS, mul_one] at this

/-- Nosal and Rocheteau (2011), p. 191, second line of the derivative of (7.53): if
`c(q*) + (φ_H − φ_L) d_L > φ_H m` and the budget is positive, then
`S_H^b'(d_L) = −(u'(q_H)/c'(q_H)) (φ_H − φ_L)` with `q_H = c⁻¹(φ_H m − (φ_H − φ_L) d_L)`. -/
theorem hasDerivAt_SHb_753 (hS : P.Smooth) {dL : ℝ}
    (h : φH * m < P.c P.qstar + (φH - φL) * dL) (hB : 0 < budgetH φL φH m dL) :
    HasDerivAt (SHb P φL φH m)
      (-(deriv P.u (P.cinv (φH * m - (φH - φL) * dL)) /
        deriv P.c (P.cinv (φH * m - (φH - φL) * dL))) * (φH - φL)) dL := by
  have := hasDerivAt_SHb hS hB
  rw [(SHb_eq_753 h hB.le).1, ratio] at this
  convert this using 1
  ring

/-! ## The `L`-state problem (7.54)–(7.56) -/

variable (P α φL φH m)

/-- Nosal and Rocheteau (2011), p. 191, eq. (7.54) with (7.55) substituted: the buyer's expected
surplus as a function of `q_L`, `(1 − α) S_H^b(c(q_L)/φ_L) + α [u(q_L) − c(q_L)]`. -/
noncomputable def Fobj (qL : ℝ) : ℝ := (1 - α) * SHb P φL φH m (P.c qL / φL) + α * P.surplus qL

/-- Nosal and Rocheteau (2011), p. 191, (7.56): the largest feasible `q_L`, `c⁻¹(φ_L m)`; the
constraint `c(q_L) ∈ [0, φ_L m]` is `q_L ∈ [0, c⁻¹(φ_L m)]` (`mem_Icc_Qmax_iff`). -/
noncomputable def Qmax : ℝ := P.cinv (φL * m)

/-- Nosal and Rocheteau (2011), pp. 190–191: the menu generated by `q_L`: `d_L = c(q_L)/φ_L` from
(7.55) and the solution `(q_H(d_L), d_H(d_L))` of the `H`-state problem. -/
noncomputable def menuOf (qL : ℝ) : Screening.Menu :=
  ⟨qL, P.c qL / φL, qHof P φL φH m (P.c qL / φL), dHof P φL φH m (P.c qL / φL)⟩

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.57): the left side of the first-order condition,
`−(1 − α) (u'(q_H)/c'(q_H)) ((φ_H − φ_L)/φ_L) c'(q_L) + α [u'(q_L) − c'(q_L)]`, with
`q_H = q_H(c(q_L)/φ_L)`. -/
noncomputable def Fderiv (q : ℝ) : ℝ :=
  -(1 - α) * ratio P (qHof P φL φH m (P.c q / φL)) * ((φH - φL) / φL) * deriv P.c q +
    α * (deriv P.u q - deriv P.c q)

variable {P α φL φH m}

/-- Nosal and Rocheteau (2011), p. 191, (7.56): for `q ≥ 0`, `c(q) ≤ φ_L m` iff
`q ≤ c⁻¹(φ_L m)`. -/
theorem mem_Icc_Qmax_iff (hφL : 0 ≤ φL) (hm : 0 ≤ m) {q : ℝ} :
    q ∈ Set.Icc 0 (Qmax P φL m) ↔ 0 ≤ q ∧ P.c q ≤ φL * m := by
  have hy : 0 ≤ φL * m := mul_nonneg hφL hm
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, not_lt.mp (fun h => (not_lt.mpr h1) ((P.cinv_lt_iff hy h0).mpr h))⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, not_lt.mp (fun h => (not_lt.mpr h1) ((P.cinv_lt_iff hy h0).mp h))⟩

/-- Nosal and Rocheteau (2011), p. 191: for `q_L ∈ [0, c⁻¹(φ_L m)]`, `d_L = c(q_L)/φ_L ∈ [0, m]`. -/
theorem c_div_mem (hφL : 0 < φL) (hm : 0 ≤ m) {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m)) :
    P.c q / φL ∈ Set.Icc 0 m := by
  obtain ⟨h0, h1⟩ := (mem_Icc_Qmax_iff hφL.le hm).mp hq
  exact ⟨div_nonneg (P.c_nonneg h0) hφL.le, by rw [div_le_iff₀ hφL]; linarith⟩

/-- Nosal and Rocheteau (2011), p. 191: `c⁻¹(φ_L m) > 0` when `m > 0`. -/
theorem Qmax_pos (hφL : 0 < φL) (hm : 0 < m) : 0 < Qmax P φL m :=
  P.cinv_pos (mul_pos hφL hm)

/-- Nosal and Rocheteau (2011), p. 191: `c(c⁻¹(φ_L m))/φ_L = m`. -/
theorem c_Qmax_div (hφL : 0 < φL) (hm : 0 ≤ m) : P.c (Qmax P φL m) / φL = m := by
  rw [Qmax, P.c_cinv (mul_nonneg hφL.le hm)]
  field_simp

/-- Nosal and Rocheteau (2011), p. 191: `q(c(q)) = q` for the take-it-or-leave-it quantity when
`0 ≤ q ≤ q*`. -/
theorem tq_c_of_le {q : ℝ} (hq : 0 ≤ q) (hqs : q ≤ P.qstar) : tq P (P.c q) = q := by
  rcases hqs.lt_or_eq with h | h
  · rw [tq_of_lt (P.c_strictMonoOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr P.qstar_pos.le) h),
      P.cinv_c hq]
  · rw [h, tq_of_le le_rfl]

/-- Nosal and Rocheteau (2011), p. 191: the reduced objective is continuous on the feasible set. -/
theorem Fobj_continuousOn (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m) :
    ContinuousOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) := by
  have hc : ContinuousOn P.c (Set.Icc 0 (Qmax P φL m)) :=
    P.c_continuousOn.mono Set.Icc_subset_Ici_self
  have hcd : ContinuousOn (fun q => P.c q / φL) (Set.Icc 0 (Qmax P φL m)) := hc.div_const φL
  have hB : ContinuousOn (fun q => budgetH φL φH m (P.c q / φL)) (Set.Icc 0 (Qmax P φL m)) :=
    continuousOn_const.sub (continuousOn_const.mul hcd)
  have hmaps : Set.MapsTo (fun q => budgetH φL φH m (P.c q / φL)) (Set.Icc 0 (Qmax P φL m))
      (Set.Ici 0) := fun q hq => Set.mem_Ici.mpr
    (le_trans (mul_nonneg hφL.le hm) (budgetH_ge hφ.le (c_div_mem hφL hm hq).2))
  have hT := (tS_demandShape (P := P)).continuousOn_Ici.comp hB hmaps
  have hsur : ContinuousOn P.surplus (Set.Icc 0 (Qmax P φL m)) :=
    P.surplus_continuousOn.mono Set.Icc_subset_Ici_self
  exact (continuousOn_const.mul (hT.sub (continuousOn_const.mul hcd))).add
    (continuousOn_const.mul hsur)

/-- Nosal and Rocheteau (2011), p. 191 (omitted in the book): the reduced problem has a solution:
`F` attains its maximum on `[0, c⁻¹(φ_L m)]` (a continuous function on a compact interval). -/
theorem exists_isMaxOn_Fobj (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m) :
    ∃ q ∈ Set.Icc 0 (Qmax P φL m), IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (P.cinv_nonneg _))
    (Fobj_continuousOn hφL hφ hm)

/-- Nosal and Rocheteau (2011), p. 191: the reduced objective is strictly concave in `q_L` on
the feasible set (`S_H^b` is concave and decreasing, `c` convex, `u − c` strictly concave). -/
theorem Fobj_strictConcaveOn (hα0 : 0 < α) (hα1 : α ≤ 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 ≤ m) : StrictConcaveOn ℝ (Set.Icc 0 (Qmax P φL m)) (Fobj P α φL φH m) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx' := c_div_mem hφL hm hx
  have hy' := c_div_mem hφL hm hy
  have hxy' : a • x + b • y ∈ Set.Icc 0 (Qmax P φL m) := (convex_Icc _ _) hx hy ha.le hb.le hab
  have hz' := c_div_mem hφL hm hxy'
  have hcv := P.c_convexOn.2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) ha.le hb.le hab
  have hcomb : a • (P.c x / φL) + b • (P.c y / φL) ∈ Set.Icc 0 m :=
    (convex_Icc 0 m) hx' hy' ha.le hb.le hab
  have hle : P.c (a • x + b • y) / φL ≤ a • (P.c x / φL) + b • (P.c y / φL) := by
    simp only [smul_eq_mul] at hcv ⊢
    have : a * (P.c x / φL) + b * (P.c y / φL) = (a * P.c x + b * P.c y) / φL := by ring
    rw [this]
    exact div_le_div_of_nonneg_right hcv hφL.le
  have hanti := (SHb_strictAntiOn (P := P) (m := m) hφL.le hφ).antitoneOn hz' hcomb hle
  have hconc := (SHb_concaveOn (P := P) (m := m) hφL.le hφ.le).2 hx' hy' ha.le hb.le hab
  have hsur := P.surplus_strictConcaveOn.2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy
    ha hb hab
  simp only [smul_eq_mul] at hanti hconc hsur ⊢
  unfold Fobj
  have key : a * ((1 - α) * SHb P φL φH m (P.c x / φL) + α * P.surplus x) +
      b * ((1 - α) * SHb P φL φH m (P.c y / φL) + α * P.surplus y) =
      (1 - α) * (a * SHb P φL φH m (P.c x / φL) + b * SHb P φL φH m (P.c y / φL)) +
        α * (a * P.surplus x + b * P.surplus y) := by ring
  rw [key]
  have h1 := mul_le_mul_of_nonneg_left (hconc.trans hanti) (by linarith : (0 : ℝ) ≤ 1 - α)
  have h2 := mul_lt_mul_of_pos_left hsur hα0
  linarith

/-- Nosal and Rocheteau (2011), p. 192 (`q̂_L ∈ [0, q*]`): a `q_L > q*` is never optimal: if
`q* < q ≤ c⁻¹(φ_L m)`, then `q*` is feasible and `F(q) < F(q*)`. -/
theorem Fobj_lt_qstar (hα0 : 0 < α) (hα1 : α ≤ 1) (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m)
    {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m)) (hlt : P.qstar < q) :
    P.qstar ∈ Set.Icc 0 (Qmax P φL m) ∧ Fobj P α φL φH m q < Fobj P α φL φH m P.qstar := by
  obtain ⟨hq0, hcq⟩ := (mem_Icc_Qmax_iff hφL.le hm).mp hq
  have hc : P.c P.qstar < P.c q :=
    P.c_strictMonoOn (Set.mem_Ici.mpr P.qstar_pos.le) (Set.mem_Ici.mpr hq0) hlt
  have hqs : P.qstar ∈ Set.Icc 0 (Qmax P φL m) :=
    (mem_Icc_Qmax_iff hφL.le hm).mpr ⟨P.qstar_pos.le, by linarith⟩
  refine ⟨hqs, ?_⟩
  have hS := SHb_strictAntiOn (P := P) (m := m) hφL.le hφ (c_div_mem hφL hm hqs)
    (c_div_mem hφL hm hq) (div_lt_div_of_pos_right hc hφL)
  have hs := P.surplus_lt_qstar hq0 hlt.ne'
  unfold Fobj
  have h1 := mul_le_mul_of_nonneg_left hS.le (by linarith : (0 : ℝ) ≤ 1 - α)
  have h2 := mul_lt_mul_of_pos_left hs hα0
  linarith

/-- Nosal and Rocheteau (2011), pp. 190–191: for `q_L ∈ [0, min(q*, c⁻¹(φ_L m))]`, the menu
generated by `q_L` is feasible and its expected surplus is `F(q_L)`. -/
theorem menuOf_feasible (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m) {q : ℝ}
    (hq : q ∈ Set.Icc 0 (Qmax P φL m)) (hqs : q ≤ P.qstar) :
    Screening.Feasible P φL φH m (menuOf P φL φH m q) ∧
      Screening.buyerObj P α φL φH (menuOf P φL φH m q) = Fobj P α φL φH m q := by
  have hφH : 0 < φH := hφL.trans hφ
  have hd := c_div_mem hφL hm hq
  obtain ⟨hq0, hcq⟩ := (mem_Icc_Qmax_iff hφL.le hm).mp hq
  obtain ⟨hqH0, h750, _, hdHm, hval⟩ := SHb_attained (P := P) hφL.le hφ hd.1 hd.2
  have h747 : P.c q = φL * (P.c q / φL) := by field_simp
  have hB : P.c q ≤ budgetH φL φH m (P.c q / φL) := hcq.trans (budgetH_ge hφ.le hd.2)
  have hqqH : q ≤ qHof P φL φH m (P.c q / φL) := by
    have := tioli_qMonotone (P := P) (Set.mem_Ici.mpr (P.c_nonneg hq0))
      (Set.mem_Ici.mpr ((P.c_nonneg hq0).trans hB)) hB
    change tq P (P.c q) ≤ tq P _ at this
    rwa [tq_c_of_le hq0 hqs] at this
  have hcqH : P.c q ≤ P.c (qHof P φL φH m (P.c q / φL)) :=
    P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq0) (Set.mem_Ici.mpr hqH0) hqqH
  have hdLdH : P.c q / φL ≤ dHof P φL φH m (P.c q / φL) := by
    unfold dHof
    rw [le_div_iff₀ hφH]
    have : φL * (P.c q / φL) = P.c q := by field_simp
    nlinarith
  refine ⟨Screening.feasible_of_binding hφ.le hq0 hqH0 hd.1 hd.2 hdHm h747 h750 hdLdH, ?_⟩
  unfold Screening.buyerObj Fobj menuOf
  dsimp only
  rw [← hval]
  unfold DMPrefs.surplus
  rw [← h747]
  ring

/-- Nosal and Rocheteau (2011), pp. 190–191: every feasible menu gives the buyer at most
`F(q_L)`: `buyerObj ≤ (1 − α) S_H^b(c(q_L)/φ_L) + α [u(q_L) − c(q_L)]`. -/
theorem buyerObj_le_Fobj (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hφL : 0 < φL) (hφ : φL < φH)
    {x : Screening.Menu} (hf : Screening.Feasible P φL φH m x) :
    Screening.buyerObj P α φL φH x ≤ Fobj P α φL φH m x.qL := by
  have hφH : 0 < φH := hφL.trans hφ
  set d' := P.c x.qL / φL with hd'
  have hφd' : φL * d' = P.c x.qL := by rw [hd']; field_simp
  have hd'le : d' ≤ x.dL := by
    rw [hd', div_le_iff₀ hφL]; have := hf.ir_L; linarith
  set dH' := (P.c x.qH + (φH - φL) * d') / φH with hdH'
  have hφdH' : φH * dH' = P.c x.qH + (φH - φL) * d' := by rw [hdH']; field_simp
  have hdH'le : dH' ≤ x.dH := by
    have h46 := hf.ic_H
    have : φH * dH' ≤ φH * x.dH := by nlinarith
    exact le_of_mul_le_mul_left this hφH
  have hH := le_SHb (P := P) (φL := φL) (m := m) (dL := d') hf.qH_nonneg
    (hdH'le.trans hf.dH_le) hφH.le
    (by linarith)
  have hL : P.u x.qL - φL * x.dL ≤ P.surplus x.qL := by
    unfold DMPrefs.surplus; have := hf.ir_L; linarith
  have hHH : P.u x.qH - φH * x.dH ≤ SHb P φL φH m d' := by nlinarith
  unfold Screening.buyerObj Fobj
  have h1 := mul_le_mul_of_nonneg_left hL hα0
  have h2 := mul_le_mul_of_nonneg_left hHH (by linarith : (0 : ℝ) ≤ 1 - α)
  linarith

/-- Nosal and Rocheteau (2011), pp. 190–192 (the two-step reduction): a menu is optimal iff `q_L`
maximises `F` on `[0, c⁻¹(φ_L m)]`, `d_L = c(q_L)/φ_L` (7.55), and `(q_H, d_H)` solves the
`H`-state problem (7.50)–(7.51) at `d_L`. -/
theorem isOptimal_iff (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m)
    {x : Screening.Menu} :
    Screening.IsOptimal P α φL φH m x ↔
      (x.qL ∈ Set.Icc 0 (Qmax P φL m) ∧
        IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) x.qL) ∧
        x.dL = P.c x.qL / φL ∧ x.qH = qHof P φL φH m x.dL ∧ x.dH = dHof P φL φH m x.dL := by
  constructor
  · intro hx
    have hf := hx.1
    have h43 := Screening.ir_L_eq hα0 hα1 hφL hφ hx
    have hdL : x.dL = P.c x.qL / φL := by field_simp; linarith
    have hqL : x.qL ∈ Set.Icc 0 (Qmax P φL m) :=
      (mem_Icc_Qmax_iff hφL.le hm).mpr ⟨hf.qL_nonneg, by
        rw [h43]; exact mul_le_mul_of_nonneg_left hf.dL_le hφL.le⟩
    have hup := buyerObj_le_Fobj hα0.le hα1.le hφL hφ hf
    have hlow : ∀ q ∈ Set.Icc 0 (Qmax P φL m),
        Fobj P α φL φH m q ≤ Screening.buyerObj P α φL φH x := by
      intro q hq
      by_cases hqs : q ≤ P.qstar
      · obtain ⟨hfq, hvq⟩ := menuOf_feasible (α := α) hφL hφ hm hq hqs
        rw [← hvq]
        exact hx.2 _ hfq
      · obtain ⟨hqs', hlt⟩ := Fobj_lt_qstar hα0 hα1.le hφL hφ hm hq (not_le.mp hqs)
        obtain ⟨hfq, hvq⟩ := menuOf_feasible (α := α) hφL hφ hm hqs' le_rfl
        rw [← hvq] at hlt
        exact hlt.le.trans (hx.2 _ hfq)
    have hmax : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) x.qL :=
      fun q hq => (hlow q hq).trans hup
    refine ⟨⟨hqL, hmax⟩, hdL, ?_⟩
    have hge : SHb P φL φH m x.dL ≤ P.u x.qH - φH * x.dH := by
      have h1 := hlow x.qL hqL
      unfold Fobj Screening.buyerObj DMPrefs.surplus at h1
      rw [← hdL, ← h43] at h1
      have h2 : (1 - α) * SHb P φL φH m x.dL ≤ (1 - α) * (P.u x.qH - φH * x.dH) := by linarith
      exact le_of_mul_le_mul_left h2 (by linarith)
    exact SHb_unique hφ hφL.le hf.qH_nonneg hf.dH_le (Screening.rent_739 hα0 hα1 hφL hφ hx) hge
  · rintro ⟨⟨hqL, hmax⟩, hdL, hqH, hdH⟩
    have hqs : x.qL ≤ P.qstar := by
      by_contra h
      obtain ⟨hqs', hlt⟩ := Fobj_lt_qstar hα0 hα1.le hφL hφ hm hqL (not_le.mp h)
      exact absurd (hmax hqs') (not_le.mpr hlt)
    obtain ⟨hfx, hvx⟩ := menuOf_feasible (α := α) hφL hφ hm hqL hqs
    have hx : x = menuOf P φL φH m x.qL := by
      obtain ⟨qL, dL, qH, dH⟩ := x
      dsimp only at hdL hqH hdH ⊢
      subst hqH hdH hdL
      rfl
    rw [hx]
    refine ⟨hfx, fun y hy => ?_⟩
    rw [hvx]
    have hyq : y.qL ∈ Set.Icc 0 (Qmax P φL m) :=
      (mem_Icc_Qmax_iff hφL.le hm).mpr ⟨hy.qL_nonneg,
        hy.ir_L.trans (mul_le_mul_of_nonneg_left hy.dL_le hφL.le)⟩
    exact (buyerObj_le_Fobj hα0.le hα1.le hφL hφ hy).trans (hmax hyq)

/-- Nosal and Rocheteau (2011), pp. 189–190 (omitted in the book): an optimal menu exists. -/
theorem exists_isOptimal (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 ≤ m) : ∃ x, Screening.IsOptimal P α φL φH m x := by
  obtain ⟨q, hq, hmax⟩ := exists_isMaxOn_Fobj (α := α) hφL hφ hm
  exact ⟨menuOf P φL φH m q, (isOptimal_iff hα0 hα1 hφL hφ hm).mpr ⟨⟨hq, hmax⟩, rfl, rfl, rfl⟩⟩

/-! ## The first-order condition (7.57) -/

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.57): under `DMPrefs.Smooth`, at `q_L > 0` with a
positive `H`-budget, `F` is differentiable with derivative the left side of (7.57). -/
theorem hasDerivAt_Fobj (hS : P.Smooth) {q : ℝ} (hq : 0 < q)
    (hB : 0 < budgetH φL φH m (P.c q / φL)) :
    HasDerivAt (Fobj P α φL φH m) (Fderiv P α φL φH m q) q := by
  have hc := (hS.c_differentiableAt q hq).hasDerivAt
  have hu := (hS.u_differentiableAt q hq).hasDerivAt
  have h1 : HasDerivAt (fun x => P.c x / φL) (deriv P.c q / φL) q := hc.div_const φL
  have h2 := (hasDerivAt_SHb hS hB).comp q h1
  have h3 := (h2.const_mul (1 - α)).add ((hu.sub hc).const_mul α)
  convert h3 using 1
  · rfl
  · unfold Fderiv
    ring

/-- Nosal and Rocheteau (2011), p. 192, (7.57) divided by `c'(q_L)`: under `DMPrefs.Smooth`, for
`q > 0`, `F'(q) = c'(q) [α (u'(q)/c'(q) − 1) − (1 − α) ((φ_H − φ_L)/φ_L) u'(q_H)/c'(q_H)]`. -/
theorem Fderiv_eq (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    Fderiv P α φL φH m q = deriv P.c q * (α * (ratio P q - 1) -
      (1 - α) * ((φH - φL) / φL) * ratio P (qHof P φL φH m (P.c q / φL))) := by
  unfold Fderiv
  rw [deriv_u_eq_ratio_mul hS hq]
  ring

/-- Nosal and Rocheteau (2011), p. 192: on the feasible set with `m > 0` the `H`-budget is
positive (at least `φ_L m`). -/
theorem budgetH_pos_of_mem (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 < m) {q : ℝ}
    (hq : q ∈ Set.Icc 0 (Qmax P φL m)) : 0 < budgetH φL φH m (P.c q / φL) :=
  lt_of_lt_of_le (mul_pos hφL hm) (budgetH_ge hφ.le (c_div_mem hφL hm.le hq).2)

/-- Nosal and Rocheteau (2011), Ch 4: under `DMPrefs.Smooth`, `u'(q)/c'(q) > 0` for `q > 0`. -/
theorem ratio_pos (hS : P.Smooth) {q : ℝ} (hq : 0 < q) : 0 < ratio P q :=
  div_pos (hS.deriv_u_pos hq) (hS.deriv_c_pos hq)

/-- Nosal and Rocheteau (2011), p. 192: with `m > 0`, the optimal `q_L` is positive (the left side
of (7.59) tends to `∞` as `q_L → 0`, while `u'(q_H)/c'(q_H)` stays bounded). -/
theorem pos_of_isMaxOn (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m))
    (hmax : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q) : 0 < q := by
  rcases hq.1.lt_or_eq with h | h
  · exact h
  exfalso
  subst h
  have hQ := Qmax_pos (P := P) hφL hm
  have hκ : 0 < (φH - φL) / φL := div_pos (by linarith) hφL
  set rbar := ratio P (tq P (φL * m)) with hrbar
  have htq : 0 < tq P (φL * m) := by
    rw [tq_eq_min (mul_nonneg hφL.le hm.le)]
    exact lt_min P.qstar_pos (P.cinv_pos (mul_pos hφL hm))
  have hev := (tendsto_ratio hS).eventually_gt_atTop (1 + (1 - α) * ((φH - φL) / φL) * rbar / α)
  obtain ⟨x, hx1, hx2⟩ := (hev.and (Ioo_mem_nhdsGT hQ)).exists
  have hxI : x ∈ Set.Icc 0 (Qmax P φL m) := ⟨hx2.1.le, hx2.2.le⟩
  have hxd := c_div_mem hφL hm.le hxI
  have hanti := qHof_antitoneOn (P := P) (m := m) hφL.le hφ.le hxd ⟨hm.le, le_rfl⟩ hxd.2
  have hbm : budgetH φL φH m m = φL * m := by unfold budgetH; ring
  have hqHm : qHof P φL φH m m = tq P (φL * m) := by rw [qHof, hbm]
  rw [hqHm] at hanti
  have hr : ratio P (qHof P φL φH m (P.c x / φL)) ≤ rbar :=
    (ratio_strictAntiOn hS).antitoneOn htq (htq.trans_le hanti) hanti
  have hbr : 0 < α * (ratio P x - 1) - (1 - α) * ((φH - φL) / φL) *
      ratio P (qHof P φL φH m (P.c x / φL)) := by
    have h1 : (1 - α) * ((φH - φL) / φL) * ratio P (qHof P φL φH m (P.c x / φL)) ≤
        (1 - α) * ((φH - φL) / φL) * rbar :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg (by linarith) hκ.le)
    have h2 : (1 - α) * ((φH - φL) / φL) * rbar < α * (ratio P x - 1) := by
      have := (div_lt_iff₀ hα0).mp (by linarith : (1 - α) * ((φH - φL) / φL) * rbar / α <
        ratio P x - 1)
      linarith
    linarith
  have hd := hasDerivAt_Fobj (α := α) hS hx2.1 (budgetH_pos_of_mem hφL hφ hm hxI)
  have hpos : 0 < Fderiv P α φL φH m x := by
    rw [Fderiv_eq hS hx2.1]
    exact mul_pos (hS.deriv_c_pos hx2.1) hbr
  have ht := concave_le_tangent (Fobj_strictConcaveOn hα0 hα1.le hφL hφ hm.le).concaveOn hxI
    ⟨le_rfl, hQ.le⟩ hd
  have := hmax hxI
  simp only [Set.mem_ofPred_eq] at this
  nlinarith

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.57): if the optimal `q_L` is interior,
`q_L < c⁻¹(φ_L m)` (the constraint `d_L ≤ m` does not bind), the first-order condition (7.57)
holds. -/
theorem foc_757 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 < m) {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m)) (hqQ : q < Qmax P φL m)
    (hmax : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q) :
    -(1 - α) * (deriv P.u (qHof P φL φH m (P.c q / φL)) /
        deriv P.c (qHof P φL φH m (P.c q / φL))) * ((φH - φL) / φL) * deriv P.c q +
      α * (deriv P.u q - deriv P.c q) = 0 := by
  have hq0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm hq hmax
  have hd := hasDerivAt_Fobj (α := α) hS hq0 (budgetH_pos_of_mem hφL hφ hm hq)
  exact (hmax.isLocalMax (Icc_mem_nhds hq0 hqQ)).hasDerivAt_eq_zero hd

/-- Nosal and Rocheteau (2011), p. 192 (sufficiency of (7.57), from concavity): an interior root
of (7.57) maximises `F`. -/
theorem isMaxOn_of_foc (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) {q : ℝ} (hq0 : 0 < q) (hq : q ∈ Set.Icc 0 (Qmax P φL m))
    (hfoc : Fderiv P α φL φH m q = 0) :
    IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q := by
  intro y hy
  have hd := hasDerivAt_Fobj (α := α) hS hq0 (budgetH_pos_of_mem hφL hφ hm hq)
  have := concave_le_tangent (Fobj_strictConcaveOn hα0 hα1.le hφL hφ hm.le).concaveOn hq hy hd
  rw [hfoc, zero_mul, add_zero] at this
  exact this

/-- Nosal and Rocheteau (2011), p. 191: the maximiser of `F` is unique (strict concavity). -/
theorem isMaxOn_unique (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m)
    {q₁ q₂ : ℝ} (h₁ : q₁ ∈ Set.Icc 0 (Qmax P φL m)) (h₂ : q₂ ∈ Set.Icc 0 (Qmax P φL m))
    (hm₁ : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q₁)
    (hm₂ : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q₂) : q₁ = q₂ := by
  by_contra hne
  have := lt_of_isMaxOn_strictConcave (Fobj_strictConcaveOn hα0 hα1.le hφL hφ hm) hm₂ h₂ h₁ hne
  exact absurd (hm₁ h₂) (not_le.mpr this)

/-- Nosal and Rocheteau (2011), p. 192: at `q_L = c⁻¹(φ_L m)` the `H`-quantity is
`q(φ_L m) = min(q*, c⁻¹(φ_L m))` and (7.57) reads
`c'(Q) [α (u'(Q)/c'(Q) − 1) − (1 − α) ((φ_H − φ_L)/φ_L) u'(q_H)/c'(q_H)]`. -/
theorem Fderiv_Qmax (hS : P.Smooth) (hφL : 0 < φL) (hm : 0 < m) :
    Fderiv P α φL φH m (Qmax P φL m) = deriv P.c (Qmax P φL m) * (α * (ratio P (Qmax P φL m) - 1) -
      (1 - α) * ((φH - φL) / φL) * ratio P (tq P (φL * m))) := by
  rw [Fderiv_eq hS (Qmax_pos hφL hm), c_Qmax_div hφL hm.le]
  have hbm : budgetH φL φH m m = φL * m := by unfold budgetH; ring
  rw [qHof, hbm]

/-- Nosal and Rocheteau (2011), p. 192, case 3: `q_L = c⁻¹(φ_L m)` (the constraint `d_L ≤ m`
binds) is optimal iff `F'` is nonnegative there. -/
theorem isMaxOn_Qmax_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) :
    IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) (Qmax P φL m) ↔
      0 ≤ Fderiv P α φL φH m (Qmax P φL m) := by
  have hQ := Qmax_pos (P := P) hφL hm
  have hQI : Qmax P φL m ∈ Set.Icc 0 (Qmax P φL m) := ⟨hQ.le, le_rfl⟩
  have hd := hasDerivAt_Fobj (α := α) hS hQ (budgetH_pos_of_mem hφL hφ hm hQI)
  constructor
  · intro hmax
    by_contra hneg
    obtain ⟨y, hy0, hyQ, hlt⟩ := exists_left_gt_of_deriv_neg hd (not_le.mp hneg) hQ
    exact absurd (hmax ⟨hy0.le, hyQ.le⟩) (not_le.mpr hlt)
  · intro hnn y hy
    have := concave_le_tangent (Fobj_strictConcaveOn hα0 hα1.le hφL hφ hm.le).concaveOn hQI hy hd
    have : Fderiv P α φL φH m (Qmax P φL m) * (y - Qmax P φL m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnn (by linarith [hy.2])
    simp only [Set.mem_ofPred_eq]
    linarith

/-- Nosal and Rocheteau (2011), p. 192, case 3: when `c⁻¹(φ_L m) ≥ q*` the condition
`α φ_L ≤ (u'/c')(c⁻¹(φ_L m)) (φ_L − (1 − α) φ_H)` fails. -/
theorem not_case3_of_qstar_le (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) (hQ : P.qstar ≤ Qmax P φL m) :
    ¬ α * φL ≤ ratio P (Qmax P φL m) * (φL - (1 - α) * φH) := by
  intro h
  have hr1 := ratio_le_one hS hQ
  have hr0 := ratio_pos hS (Qmax_pos (P := P) hφL hm)
  have hD : φL - (1 - α) * φH < α * φL := by nlinarith
  rcases le_or_gt (φL - (1 - α) * φH) 0 with hD0 | hD0
  · have : ratio P (Qmax P φL m) * (φL - (1 - α) * φH) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr0.le hD0
    nlinarith
  · have : ratio P (Qmax P φL m) * (φL - (1 - α) * φH) ≤ φL - (1 - α) * φH := by nlinarith
    linarith

/-- Nosal and Rocheteau (2011), p. 192, case 3 (corrected and completed): `q_L = q_H = c⁻¹(φ_L m)`
is optimal iff `α φ_L ≤ (u'/c')(c⁻¹(φ_L m)) (φ_L − (1 − α) φ_H)`, i.e. the book's threshold
expression `(u'(q)/c'(q)) (φ_L − (1 − α) φ_H)/(α φ_L)` is at least `1` at `q = c⁻¹(φ_L m)`. -/
theorem case3_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 < m) :
    IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) (Qmax P φL m) ↔
      α * φL ≤ ratio P (Qmax P φL m) * (φL - (1 - α) * φH) := by
  rw [isMaxOn_Qmax_iff hS hα0 hα1 hφL hφ hm, Fderiv_Qmax hS hφL hm]
  have hQ := Qmax_pos (P := P) hφL hm
  have hc := hS.deriv_c_pos hQ
  have hκ : (φH - φL) / φL * φL = φH - φL := by field_simp
  by_cases hs : P.c P.qstar ≤ φL * m
  · have hQs : P.qstar ≤ Qmax P φL m := by
      rw [Qmax, ← P.cinv_c P.qstar_pos.le]
      exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg P.qstar_pos.le))
        (Set.mem_Ici.mpr (mul_nonneg hφL.le hm.le)) hs
    rw [tq_of_le hs, ratio_qstar hS, mul_one]
    have hr1 := ratio_le_one hS hQs
    have hκ0 : 0 < (φH - φL) / φL := div_pos (by linarith) hφL
    refine iff_of_false ?_ (not_case3_of_qstar_le hS hα0 hα1 hφL hφ hm hQs)
    intro h
    have h2 := (mul_nonneg_iff_of_pos_left hc).mp h
    nlinarith
  · have hlt : φL * m < P.c P.qstar := not_le.mp hs
    rw [tq_of_lt hlt, ← Qmax, mul_nonneg_iff_of_pos_left hc]
    have key : φL * (α * (ratio P (Qmax P φL m) - 1) -
        (1 - α) * ((φH - φL) / φL) * ratio P (Qmax P φL m)) =
        ratio P (Qmax P φL m) * (φL - (1 - α) * φH) - α * φL := by
      field_simp
      ring
    constructor
    · intro h
      have := mul_nonneg hφL.le h
      linarith
    · intro h
      have : 0 ≤ φL * (α * (ratio P (Qmax P φL m) - 1) -
          (1 - α) * ((φH - φL) / φL) * ratio P (Qmax P φL m)) := by linarith
      exact (mul_nonneg_iff_of_pos_left hφL).mp this

/-! ## The three cases (7.58)–(7.59) and the case-2/3 threshold -/

variable (P α φL φH)

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.58): `q̃_L`, the solution of
`u'(q)/c'(q) = 1 + ((1 − α)/α) (φ_H − φ_L)/φ_L` (the Ch 4 money-demand quantity `q(i)` with
`σ = 1` and `i = ((1 − α)/α) (φ_H − φ_L)/φ_L`). -/
noncomputable def qtilde : ℝ := qD P 1 ((1 - α) / α * ((φH - φL) / φL))

/-- Nosal and Rocheteau (2011), p. 192, the case-2/3 threshold quantity: the root `q̄` of
`(u'(q)/c'(q)) (φ_L − (1 − α) φ_H)/(α φ_L) = 1`, i.e. `q(i)` with `σ = 1` and
`i = α φ_L/(φ_L − (1 − α) φ_H) − 1`. -/
noncomputable def qbar3 : ℝ := qD P 1 (α * φL / (φL - (1 - α) * φH) - 1)

variable {P α φL φH}

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.58): `0 < q̃_L < q*`. -/
theorem qtilde_mem (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) :
    qtilde P α φL φH ∈ Set.Ioo 0 P.qstar :=
  (qD_mem hS one_pos (mul_pos (div_pos (by linarith) hα0) (div_pos (by linarith) hφL))).1

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.58): `q̃_L` solves (7.58). -/
theorem ratio_qtilde (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) :
    ratio P (qtilde P α φL φH) = 1 + (1 - α) / α * ((φH - φL) / φL) := by
  rw [qtilde, ratio_qD hS one_pos (mul_pos (div_pos (by linarith) hα0) (div_pos (by linarith) hφL)),
    div_one]

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.58): `q̃_L` is the unique positive solution of
(7.58). -/
theorem eq_qtilde_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    {q : ℝ} (hq : 0 < q) :
    ratio P q = 1 + (1 - α) / α * ((φH - φL) / φL) ↔ q = qtilde P α φL φH := by
  have h := eq_qD_iff (σ := 1) (i := (1 - α) / α * ((φH - φL) / φL)) hS one_pos
    (mul_pos (div_pos (by linarith) hα0) (div_pos (by linarith) hφL)) hq
  rw [div_one] at h
  rw [qtilde]
  exact h

/-- Nosal and Rocheteau (2011), p. 192, case 1: the condition `d_H ≤ m` at `q_H = q*`,
`q_L = q̃_L`, `c(q*) + ((φ_H − φ_L)/φ_L) c(q̃_L) ≤ φ_H m`, is the book's
`m ≥ c(q̃_L)/φ_L + [c(q*) − c(q̃_L)]/φ_H`. -/
theorem case1_condition_iff (hφL : 0 < φL) (hφ : φL < φH) :
    P.c P.qstar + (φH - φL) / φL * P.c (qtilde P α φL φH) ≤ φH * m ↔
      P.c (qtilde P α φL φH) / φL + (P.c P.qstar - P.c (qtilde P α φL φH)) / φH ≤ m := by
  have hφH : 0 < φH := hφL.trans hφ
  have : P.c (qtilde P α φL φH) / φL + (P.c P.qstar - P.c (qtilde P α φL φH)) / φH =
      (P.c P.qstar + (φH - φL) / φL * P.c (qtilde P α φL φH)) / φH := by
    field_simp
    ring
  rw [this, div_le_iff₀ hφH, mul_comm m]

/-- Nosal and Rocheteau (2011), p. 192, case 1 (`d_H ≤ m` and `d_L ≤ m` not binding): if
`c(q*) + ((φ_H − φ_L)/φ_L) c(q̃_L) ≤ φ_H m`, the optimal `q_L` is `q̃_L` of (7.58), `q_H = q*`
by (7.52), and `d_H = d_L + [c(q*) − c(q̃_L)]/φ_H` with `d_L = c(q̃_L)/φ_L`. -/
theorem case1 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (h : P.c P.qstar + (φH - φL) / φL * P.c (qtilde P α φL φH) ≤ φH * m) :
    (qtilde P α φL φH ∈ Set.Icc 0 (Qmax P φL m) ∧
      IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) (qtilde P α φL φH)) ∧
      qHof P φL φH m (P.c (qtilde P α φL φH) / φL) = P.qstar ∧
      dHof P φL φH m (P.c (qtilde P α φL φH) / φL) =
        P.c (qtilde P α φL φH) / φL + (P.c P.qstar - P.c (qtilde P α φL φH)) / φH := by
  have hφH : 0 < φH := hφL.trans hφ
  obtain ⟨hq0, hqs⟩ := qtilde_mem hS hα0 hα1 hφL hφ
  have hκ : 0 < (φH - φL) / φL := div_pos (by linarith) hφL
  have hcq : P.c (qtilde P α φL φH) < P.c P.qstar :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hq0.le) (Set.mem_Ici.mpr P.qstar_pos.le) hqs
  have hc0 := P.c_pos hq0
  have hm : 0 < m := by
    have : 0 < φH * m := by nlinarith [zbar_pos P]
    exact pos_of_mul_pos_right this hφH.le
  have hcL : P.c (qtilde P α φL φH) < φL * m := by
    have h1 : φH / φL * P.c (qtilde P α φL φH) < φH * m := by
      have : φH / φL = 1 + (φH - φL) / φL := by field_simp; ring
      rw [this]
      nlinarith
    have h2 : φH / φL * P.c (qtilde P α φL φH) = φH * (P.c (qtilde P α φL φH) / φL) := by ring
    rw [h2] at h1
    have h3 := lt_of_mul_lt_mul_left h1 hφH.le
    rwa [div_lt_iff₀ hφL, mul_comm] at h3
  have hI : qtilde P α φL φH ∈ Set.Icc 0 (Qmax P φL m) :=
    (mem_Icc_Qmax_iff hφL.le hm.le).mpr ⟨hq0.le, hcL.le⟩
  have hB : P.c P.qstar ≤ budgetH φL φH m (P.c (qtilde P α φL φH) / φL) := by
    rw [budgetH_c_div hφL]; linarith
  have hqH : qHof P φL φH m (P.c (qtilde P α φL φH) / φL) = P.qstar := tq_of_le hB
  refine ⟨⟨hI, isMaxOn_of_foc hS hα0 hα1 hφL hφ hm hq0 hI ?_⟩, hqH, ?_⟩
  · rw [Fderiv_eq hS hq0, hqH, ratio_qstar hS, ratio_qtilde hS hα0 hα1 hφL hφ]
    field_simp
    ring
  · unfold dHof
    rw [hqH]
    field_simp
    ring

/-- Nosal and Rocheteau (2011), p. 192, case 1 (converse): if at the optimal `q_L` the
`H`-quantity is `q*` (`c(q*) ≤ φ_H m − (φ_H − φ_L) d_L`), then `q_L = q̃_L` and the case-1
condition holds. -/
theorem case1_converse (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m))
    (hmax : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q)
    (hB : P.c P.qstar ≤ budgetH φL φH m (P.c q / φL)) :
    q = qtilde P α φL φH ∧ P.c P.qstar + (φH - φL) / φL * P.c (qtilde P α φL φH) ≤ φH * m := by
  have hq0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm hq hmax
  have hqQ : q < Qmax P φL m := by
    rcases hq.2.lt_or_eq with h | h
    · exact h
    exfalso
    have h3 := (case3_iff hS hα0 hα1 hφL hφ hm).mp (h ▸ hmax)
    refine not_case3_of_qstar_le hS hα0 hα1 hφL hφ hm ?_ h3
    rw [h, c_Qmax_div hφL hm.le] at hB
    have hbm : budgetH φL φH m m = φL * m := by unfold budgetH; ring
    rw [hbm] at hB
    rw [Qmax, ← P.cinv_c P.qstar_pos.le]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg P.qstar_pos.le))
      (Set.mem_Ici.mpr (mul_nonneg hφL.le hm.le)) hB
  have hfoc := (hmax.isLocalMax (Icc_mem_nhds hq0 hqQ)).hasDerivAt_eq_zero
    (hasDerivAt_Fobj (α := α) hS hq0 (budgetH_pos_of_mem hφL hφ hm hq))
  rw [Fderiv_eq hS hq0, qHof, tq_of_le hB, ratio_qstar hS, mul_one] at hfoc
  have hbr := (mul_eq_zero.mp hfoc).resolve_left (hS.deriv_c_pos hq0).ne'
  have hr : ratio P q = 1 + (1 - α) / α * ((φH - φL) / φL) := by
    have : ratio P q - 1 = (1 - α) / α * ((φH - φL) / φL) := by
      rw [div_mul_eq_mul_div, eq_div_iff hα0.ne']
      linarith
    linarith
  have heq := (eq_qtilde_iff hS hα0 hα1 hφL hφ hq0).mp hr
  refine ⟨heq, ?_⟩
  rw [budgetH_c_div hφL, heq] at hB
  linarith

/-- Nosal and Rocheteau (2011), p. 192, case 2, eq. (7.59): if at the optimal `q_L` the constraint
`d_L ≤ m` does not bind and `d_H ≤ m` binds (the `H`-budget is below `c(q*)`), then
`q_H = c⁻¹(φ_H m − ((φ_H − φ_L)/φ_L) c(q_L))` and
`u'(q_L)/c'(q_L) = 1 + ((1 − α)/α) (u'(q_H)/c'(q_H)) (φ_H − φ_L)/φ_L`. -/
theorem case2_759 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 < m) {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m)) (hqQ : q < Qmax P φL m)
    (hmax : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q)
    (hB : budgetH φL φH m (P.c q / φL) < P.c P.qstar) :
    qHof P φL φH m (P.c q / φL) = P.cinv (φH * m - (φH - φL) / φL * P.c q) ∧
      ratio P q = 1 + (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q)) *
        ((φH - φL) / φL) := by
  have hq0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm hq hmax
  have hqH : qHof P φL φH m (P.c q / φL) = P.cinv (φH * m - (φH - φL) / φL * P.c q) := by
    rw [qHof, tq_of_lt hB, budgetH_c_div hφL]
  refine ⟨hqH, ?_⟩
  have hfoc := (hmax.isLocalMax (Icc_mem_nhds hq0 hqQ)).hasDerivAt_eq_zero
    (hasDerivAt_Fobj (α := α) hS hq0 (budgetH_pos_of_mem hφL hφ hm hq))
  rw [Fderiv_eq hS hq0, hqH] at hfoc
  have hbr := (mul_eq_zero.mp hfoc).resolve_left (hS.deriv_c_pos hq0).ne'
  have e : (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q)) * ((φH - φL) / φL) =
      (1 - α) * ((φH - φL) / φL) * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q)) / α := by
    ring
  have : ratio P q - 1 =
      (1 - α) * ((φH - φL) / φL) * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q)) / α := by
    rw [eq_div_iff hα0.ne']
    linarith
  rw [e]
  linarith

/-- Nosal and Rocheteau (2011), p. 192, case 2: (7.59) has at most one root `q_L > 0` with
`φ_H m − ((φ_H − φ_L)/φ_L) c(q_L) > 0` (its left side is strictly decreasing and its right side
strictly increasing in `q_L`). -/
theorem root_759_unique (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₂ : 0 < q₂)
    (hB₁ : 0 < φH * m - (φH - φL) / φL * P.c q₁) (hB₂ : 0 < φH * m - (φH - φL) / φL * P.c q₂)
    (e₁ : ratio P q₁ = 1 + (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q₁)) *
      ((φH - φL) / φL))
    (e₂ : ratio P q₂ = 1 + (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q₂)) *
      ((φH - φL) / φL)) : q₁ = q₂ := by
  have hk : 0 < (1 - α) / α * ((φH - φL) / φL) := mul_pos (div_pos (by linarith) hα0)
    (div_pos (by linarith) hφL)
  have key : ∀ x y : ℝ, 0 < x → 0 < y → x < y →
      0 < φH * m - (φH - φL) / φL * P.c x → 0 < φH * m - (φH - φL) / φL * P.c y →
      ratio P x = 1 + (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c x)) *
        ((φH - φL) / φL) →
      ratio P y = 1 + (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c y)) *
        ((φH - φL) / φL) → False := by
    intro x y hx hy hxy hBx hBy ex ey
    have hc : P.c x < P.c y := P.c_strictMonoOn (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le) hxy
    have hBlt : φH * m - (φH - φL) / φL * P.c y < φH * m - (φH - φL) / φL * P.c x := by
      have : (φH - φL) / φL * P.c x < (φH - φL) / φL * P.c y :=
        mul_lt_mul_of_pos_left hc (div_pos (by linarith) hφL)
      linarith
    have hci := P.cinv_strictMonoOn (Set.mem_Ici.mpr hBy.le) (Set.mem_Ici.mpr hBx.le) hBlt
    have hrH := ratio_strictAntiOn hS (P.cinv_pos hBy) (P.cinv_pos hBx) hci
    have hrL := ratio_strictAntiOn hS hx hy hxy
    have : (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c x)) * ((φH - φL) / φL) <
        (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c y)) * ((φH - φL) / φL) := by
      have := mul_lt_mul_of_pos_left hrH hk
      linarith
    linarith
  rcases lt_trichotomy q₁ q₂ with h | h | h
  · exact (key q₁ q₂ h₁ h₂ h hB₁ hB₂ e₁ e₂).elim
  · exact h
  · exact (key q₂ q₁ h₂ h₁ h hB₂ hB₁ e₂ e₁).elim

/-- Nosal and Rocheteau (2011), p. 192, case 2 (`q̂_L ∈ [0, q*]`): every positive root of (7.59)
lies below `q*`. -/
theorem root_759_lt_qstar (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) {q : ℝ} (hB : 0 < φH * m - (φH - φL) / φL * P.c q)
    (e : ratio P q = 1 + (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q)) *
      ((φH - φL) / φL)) : q < P.qstar := by
  by_contra h
  have h1 := ratio_le_one hS (not_lt.mp h)
  have h2 := ratio_pos hS (P.cinv_pos hB)
  have : 0 < (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q)) *
      ((φH - φL) / φL) :=
    mul_pos (mul_pos (div_pos (by linarith) hα0) h2) (div_pos (by linarith) hφL)
  linarith

/-- Nosal and Rocheteau (2011), p. 192, case 2: "the condition `d_L ≤ m` is equivalent to
`c(q_L) ≤ φ_L m`, which can be rearranged as `q_L ≤ q_H`" with
`q_H = c⁻¹(φ_H m − ((φ_H − φ_L)/φ_L) c(q_L))`. -/
theorem case2_dL_iff (hφL : 0 < φL) (hφ : φL < φH) {q : ℝ} (hq : 0 ≤ q)
    (hB : 0 ≤ φH * m - (φH - φL) / φL * P.c q) :
    P.c q ≤ φL * m ↔ q ≤ P.cinv (φH * m - (φH - φL) / φL * P.c q) := by
  have hφH : 0 < φH := hφL.trans hφ
  have h1 : q ≤ P.cinv (φH * m - (φH - φL) / φL * P.c q) ↔
      P.c q ≤ φH * m - (φH - φL) / φL * P.c q :=
    ⟨fun h => not_lt.mp (fun h' => (not_lt.mpr h) ((P.cinv_lt_iff hB hq).mpr h')),
      fun h => not_lt.mp (fun h' => (not_lt.mpr h) ((P.cinv_lt_iff hB hq).mp h'))⟩
  rw [h1]
  have h2 : P.c q + (φH - φL) / φL * P.c q = φH / φL * P.c q := by field_simp; ring
  constructor
  · intro h
    have : φH / φL * P.c q ≤ φH * m := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hφL]; nlinarith
    linarith
  · intro h
    have : φH / φL * P.c q ≤ φH * m := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hφL] at this
    nlinarith

/-- Nosal and Rocheteau (2011), p. 192, case 2: under (7.59),
`(u'(q_L)/c'(q_L)) / (u'(q_H)/c'(q_H)) = 1/(u'(q_H)/c'(q_H)) + ((1 − α)/α)(φ_H − φ_L)/φ_L`, which
rises with `q_H`. -/
theorem ratio_quotient_759 (hS : P.Smooth) {q qH : ℝ} (hqH : 0 < qH)
    (e : ratio P q = 1 + (1 - α) / α * ratio P qH * ((φH - φL) / φL)) :
    ratio P q / ratio P qH = 1 / ratio P qH + (1 - α) / α * ((φH - φL) / φL) := by
  have := (ratio_pos hS hqH).ne'
  rw [e]
  field_simp

/-- Nosal and Rocheteau (2011), p. 192, case 3 never occurs when `φ_L ≤ (1 − α) φ_H` (what the
book leaves out): then for every `m > 0` the constraint `d_L ≤ m` does not bind. -/
theorem never_case3 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 < m) (hle : φL ≤ (1 - α) * φH) :
    ¬ IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) (Qmax P φL m) := by
  rw [case3_iff hS hα0 hα1 hφL hφ hm]
  intro h
  have : ratio P (Qmax P φL m) * (φL - (1 - α) * φH) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (ratio_pos hS (Qmax_pos hφL hm)).le (by linarith)
  nlinarith

/-- Nosal and Rocheteau (2011), p. 192: when `φ_L > (1 − α) φ_H`,
`α φ_L/(φ_L − (1 − α) φ_H) − 1 > 0`. -/
theorem threshold_rate_pos (hα1 : α < 1) (hφ : φL < φH)
    (hD : (1 - α) * φH < φL) : 0 < α * φL / (φL - (1 - α) * φH) - 1 := by
  have hD0 : 0 < φL - (1 - α) * φH := by linarith
  rw [sub_pos, one_lt_div hD0]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 192: the threshold quantity `q̄` solves the book's equation
`(u'(q)/c'(q)) (φ_L − (1 − α) φ_H)/(α φ_L) = 1`, and `0 < q̄ < q*`. -/
theorem threshold_eq (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hD : (1 - α) * φH < φL) :
    ratio P (qbar3 P α φL φH) * (φL - (1 - α) * φH) / (α * φL) = 1 ∧
      qbar3 P α φL φH ∈ Set.Ioo 0 P.qstar := by
  have hi := threshold_rate_pos hα1 hφ hD
  refine ⟨?_, (qD_mem hS one_pos hi).1⟩
  rw [qbar3, ratio_qD hS one_pos hi, div_one]
  have hD0 : 0 < φL - (1 - α) * φH := by linarith
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 192, the threshold: when `φ_L > (1 − α) φ_H`, the constraint
`d_L ≤ m` binds (case 3) iff `φ_L m ≤ c(q̄)`, i.e. `m ≤ c(q̄)/φ_L`. -/
theorem case3_iff_threshold (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) (hD : (1 - α) * φH < φL) :
    IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) (Qmax P φL m) ↔
      φL * m ≤ P.c (qbar3 P α φL φH) := by
  rw [case3_iff hS hα0 hα1 hφL hφ hm]
  have hi := threshold_rate_pos hα1 hφ hD
  have hD0 : 0 < φL - (1 - α) * φH := by linarith
  have hr : ratio P (qbar3 P α φL φH) = α * φL / (φL - (1 - α) * φH) := by
    rw [qbar3, ratio_qD hS one_pos hi, div_one]
    ring
  have hqb : 0 < qbar3 P α φL φH := (qD_mem hS one_pos hi).1.1
  have hQ := Qmax_pos (P := P) hφL hm
  have h1 : α * φL ≤ ratio P (Qmax P φL m) * (φL - (1 - α) * φH) ↔
      ratio P (qbar3 P α φL φH) ≤ ratio P (Qmax P φL m) := by
    rw [hr, div_le_iff₀ hD0]
  rw [h1, StrictAntiOn.le_iff_ge (ratio_strictAntiOn hS) hqb hQ]
  have hy : 0 ≤ φL * m := mul_nonneg hφL.le hm.le
  exact ⟨fun h => not_lt.mp (fun h' => (not_lt.mpr h) ((P.lt_cinv_iff hy hqb.le).mpr h')),
    fun h => not_lt.mp (fun h' => (not_lt.mpr h) ((P.lt_cinv_iff hy hqb.le).mp h'))⟩

/-- Nosal and Rocheteau (2011), p. 192 ("This threshold exists if `φ_L > (1 − α) φ_H`", corrected
to an equivalence): there is `m̄ > 0` such that, for every `m > 0`, `d_L ≤ m` binds iff `m ≤ m̄`,
if and only if `φ_L > (1 − α) φ_H`; then `m̄ = c(q̄)/φ_L`. -/
theorem threshold_exists_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) :
    (∃ mbar, 0 < mbar ∧ ∀ m, 0 < m →
      (IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) (Qmax P φL m) ↔ m ≤ mbar)) ↔
      (1 - α) * φH < φL := by
  constructor
  · rintro ⟨mbar, hmbar, h⟩
    by_contra hD
    exact never_case3 hS hα0 hα1 hφL hφ hmbar (not_lt.mp hD) ((h mbar hmbar).mpr le_rfl)
  · intro hD
    have hqb := (threshold_eq hS hα0 hα1 hφL hφ hD).2.1
    refine ⟨P.c (qbar3 P α φL φH) / φL, div_pos (P.c_pos hqb) hφL, fun m hm => ?_⟩
    rw [case3_iff_threshold hS hα0 hα1 hφL hφ hm hD, le_div_iff₀ hφL, mul_comm]

/-! ## Comparative statics in `m` -/

/-- Nosal and Rocheteau (2011), p. 191: at `q_L ∈ [0, min(q*, c⁻¹(φ_L m))]`,
`q_L ≤ q_H(c(q_L)/φ_L)`. -/
theorem le_qHof (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m) {q : ℝ}
    (hq : q ∈ Set.Icc 0 (Qmax P φL m)) (hqs : q ≤ P.qstar) : q ≤ qHof P φL φH m (P.c q / φL) := by
  have hd := c_div_mem hφL hm hq
  obtain ⟨hq0, hcq⟩ := (mem_Icc_Qmax_iff hφL.le hm).mp hq
  have hB : P.c q ≤ budgetH φL φH m (P.c q / φL) := hcq.trans (budgetH_ge hφ.le hd.2)
  have := tioli_qMonotone (P := P) (Set.mem_Ici.mpr (P.c_nonneg hq0))
    (Set.mem_Ici.mpr ((P.c_nonneg hq0).trans hB)) hB
  change tq P (P.c q) ≤ tq P _ at this
  rwa [tq_c_of_le hq0 hqs] at this

/-- Nosal and Rocheteau (2011), p. 192: the optimal `q_L` is at most `q*`. -/
theorem le_qstar_of_isMaxOn (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 ≤ m) {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m))
    (hmax : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q) : q ≤ P.qstar := by
  by_contra h
  obtain ⟨hqs', hlt⟩ := Fobj_lt_qstar hα0 hα1.le hφL hφ hm hq (not_le.mp h)
  exact absurd (hmax hqs') (not_le.mpr hlt)

/-- Nosal and Rocheteau (2011), p. 192 ("It can be checked that `q_L` ... [is] increasing in
`m`"): the optimal `q_L` is nondecreasing in the buyer's money holdings (constant, `= q̃_L`, in
case 1). -/
theorem qL_mono_m (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    {m₁ m₂ q₁ q₂ : ℝ} (hm₁ : 0 < m₁) (hm : m₁ < m₂) (h₁ : q₁ ∈ Set.Icc 0 (Qmax P φL m₁))
    (hmax₁ : IsMaxOn (Fobj P α φL φH m₁) (Set.Icc 0 (Qmax P φL m₁)) q₁)
    (h₂ : q₂ ∈ Set.Icc 0 (Qmax P φL m₂))
    (hmax₂ : IsMaxOn (Fobj P α φL φH m₂) (Set.Icc 0 (Qmax P φL m₂)) q₂) : q₁ ≤ q₂ := by
  by_contra hlt
  push Not at hlt
  have hm₂ : 0 < m₂ := hm₁.trans hm
  have hq₂0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm₂ h₂ hmax₂
  have hQ : Qmax P φL m₁ ≤ Qmax P φL m₂ :=
    P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (mul_nonneg hφL.le hm₁.le))
      (Set.mem_Ici.mpr (mul_nonneg hφL.le hm₂.le)) (by nlinarith)
  have hq₂1 : q₂ ∈ Set.Icc 0 (Qmax P φL m₁) := ⟨hq₂0.le, hlt.le.trans h₁.2⟩
  have hfoc₂ := (hmax₂.isLocalMax (Icc_mem_nhds hq₂0 ((hlt.trans_le h₁.2).trans_le hQ))
    ).hasDerivAt_eq_zero (hasDerivAt_Fobj (α := α) hS hq₂0 (budgetH_pos_of_mem hφL hφ hm₂ h₂))
  have hd₁ := hasDerivAt_Fobj (α := α) hS hq₂0 (budgetH_pos_of_mem hφL hφ hm₁ hq₂1)
  have ht := concave_le_tangent (Fobj_strictConcaveOn hα0 hα1.le hφL hφ hm₁.le).concaveOn hq₂1
    h₁ hd₁
  have hge := hmax₁ hq₂1
  simp only [Set.mem_ofPred_eq] at hge
  have hF₁ : 0 < Fderiv P α φL φH m₁ q₂ := by
    rcases lt_trichotomy (Fderiv P α φL φH m₁ q₂) 0 with h | h | h
    · nlinarith
    · exact absurd (isMaxOn_unique hα0 hα1 hφL hφ hm₁.le h₁ hq₂1 hmax₁
        (isMaxOn_of_foc hS hα0 hα1 hφL hφ hm₁ hq₂0 hq₂1 h)) hlt.ne'
    · exact h
  have hd₁m := c_div_mem hφL hm₁.le hq₂1
  have hB : budgetH φL φH m₁ (P.c q₂ / φL) ≤ budgetH φL φH m₂ (P.c q₂ / φL) := by
    unfold budgetH; nlinarith
  have hB₁ : 0 ≤ budgetH φL φH m₁ (P.c q₂ / φL) :=
    (budgetH_pos_of_mem hφL hφ hm₁ hq₂1).le
  have hqH := tioli_qMonotone (P := P) (Set.mem_Ici.mpr hB₁) (Set.mem_Ici.mpr (hB₁.trans hB)) hB
  change qHof P φL φH m₁ (P.c q₂ / φL) ≤ qHof P φL φH m₂ (P.c q₂ / φL) at hqH
  have hqH0 : 0 < qHof P φL φH m₁ (P.c q₂ / φL) := by
    rw [qHof, tq_eq_min hB₁]
    exact lt_min P.qstar_pos (P.cinv_pos (budgetH_pos_of_mem hφL hφ hm₁ hq₂1))
  have hr := (ratio_strictAntiOn hS).antitoneOn hqH0 (hqH0.trans_le hqH) hqH
  rw [Fderiv_eq hS hq₂0] at hF₁ hfoc₂
  have hc := hS.deriv_c_pos hq₂0
  have hk : 0 ≤ (1 - α) * ((φH - φL) / φL) :=
    mul_nonneg (by linarith) (div_pos (by linarith) hφL).le
  have h3 := mul_le_mul_of_nonneg_left hr hk
  have h4 := (mul_pos_iff_of_pos_left hc).mp hF₁
  have h5 := (mul_eq_zero.mp hfoc₂).resolve_left hc.ne'
  nlinarith

/-- Nosal and Rocheteau (2011), p. 192 ("It can be checked that `q_L` and `q_H` are increasing in
`m`"): the optimal `q_H` is nondecreasing in the buyer's money holdings. -/
theorem qH_mono_m (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    {m₁ m₂ q₁ q₂ : ℝ} (hm₁ : 0 < m₁) (hm : m₁ < m₂) (h₁ : q₁ ∈ Set.Icc 0 (Qmax P φL m₁))
    (hmax₁ : IsMaxOn (Fobj P α φL φH m₁) (Set.Icc 0 (Qmax P φL m₁)) q₁)
    (h₂ : q₂ ∈ Set.Icc 0 (Qmax P φL m₂))
    (hmax₂ : IsMaxOn (Fobj P α φL φH m₂) (Set.Icc 0 (Qmax P φL m₂)) q₂) :
    qHof P φL φH m₁ (P.c q₁ / φL) ≤ qHof P φL φH m₂ (P.c q₂ / φL) := by
  have hq12 := qL_mono_m hS hα0 hα1 hφL hφ hm₁ hm h₁ hmax₁ h₂ hmax₂
  have hm₂ : 0 < m₂ := hm₁.trans hm
  by_contra hlt
  push Not at hlt
  have hB₁ := budgetH_pos_of_mem hφL hφ hm₁ h₁
  have hB₂ := budgetH_pos_of_mem hφL hφ hm₂ h₂
  have hqH₂0 : 0 < qHof P φL φH m₂ (P.c q₂ / φL) := by
    rw [qHof, tq_eq_min hB₂.le]
    exact lt_min P.qstar_pos (P.cinv_pos hB₂)
  have hq₂s := le_qstar_of_isMaxOn hα0 hα1 hφL hφ hm₂.le h₂ hmax₂
  have hq₂H := le_qHof hφL hφ hm₂.le h₂ hq₂s
  have hq₁0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm₁ h₁ hmax₁
  have hq₂0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm₂ h₂ hmax₂
  rcases h₁.2.lt_or_eq with hQ₁ | hQ₁
  · have hfoc₁ := (hmax₁.isLocalMax (Icc_mem_nhds hq₁0 hQ₁)).hasDerivAt_eq_zero
      (hasDerivAt_Fobj (α := α) hS hq₁0 hB₁)
    have hF₂ : 0 ≤ Fderiv P α φL φH m₂ q₂ := by
      rcases h₂.2.lt_or_eq with hQ₂ | hQ₂
      · exact ((hmax₂.isLocalMax (Icc_mem_nhds hq₂0 hQ₂)).hasDerivAt_eq_zero
          (hasDerivAt_Fobj (α := α) hS hq₂0 hB₂)).ge
      · rw [hQ₂] at hmax₂ ⊢
        exact (isMaxOn_Qmax_iff hS hα0 hα1 hφL hφ hm₂).mp hmax₂
    rw [Fderiv_eq hS hq₁0] at hfoc₁
    rw [Fderiv_eq hS hq₂0] at hF₂
    have e₁ := (mul_eq_zero.mp hfoc₁).resolve_left (hS.deriv_c_pos hq₁0).ne'
    have e₂ := (mul_nonneg_iff_of_pos_left (hS.deriv_c_pos hq₂0)).mp hF₂
    have hr := ratio_strictAntiOn hS hqH₂0 (hqH₂0.trans hlt) hlt
    have hk : 0 < (1 - α) * ((φH - φL) / φL) := mul_pos (by linarith) (div_pos (by linarith) hφL)
    have h3 := mul_lt_mul_of_pos_left hr hk
    have h4 : ratio P q₁ < ratio P q₂ := by nlinarith
    exact absurd hq12 (not_le.mpr ((ratio_strictAntiOn hS).lt_iff_gt hq₁0 hq₂0 |>.mp h4))
  · have hqH₁ : qHof P φL φH m₁ (P.c q₁ / φL) ≤ q₁ := by
      have hbm : budgetH φL φH m₁ m₁ = φL * m₁ := by unfold budgetH; ring
      rw [hQ₁, c_Qmax_div hφL hm₁.le, qHof, hbm, tq_eq_min (mul_nonneg hφL.le hm₁.le)]
      exact min_le_right _ _
    linarith

/-- Nosal and Rocheteau (2011), p. 186, eq. (7.38), "`> 0`": under `DMPrefs.Smooth`, with
`m > 0` the `H`-seller's informational rent at an optimal menu is positive (the optimal `q_L`,
hence `d_L`, is positive). -/
theorem rent_pos_of_isOptimal (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) {x : Screening.Menu} (hx : Screening.IsOptimal P α φL φH m x) :
    0 < -P.c x.qH + φH * x.dH := by
  obtain ⟨⟨hqL, hmax⟩, hdL, _, _⟩ := (isOptimal_iff hα0 hα1 hφL hφ hm.le).mp hx
  have hq0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm hqL hmax
  refine (Screening.rent_pos_iff hα0 hα1 hφL hφ hx).mpr ?_
  rw [hdL]
  exact div_pos (P.c_pos hq0) hφL

/-! ## Instances: `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), p. 192, (7.58) with `u = 2√q`, `c = q`:
`q̃_L = (1/(1 + ((1 − α)/α)(φ_H − φ_L)/φ_L))²`. -/
theorem sqrtLinear_qtilde (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) :
    qtilde Examples.sqrtLinear α φL φH = (1 / (1 + (1 - α) / α * ((φH - φL) / φL))) ^ 2 :=
  sqrtLinear_qD one_pos (mul_pos (div_pos (by linarith) hα0) (div_pos (by linarith) hφL))

/-- Nosal and Rocheteau (2011), p. 192, with `u = 2√q`, `c = q`, `α = 3/4`, `φ_L = 1`, `φ_H = 2`:
`q̃_L = 9/16`. -/
theorem sqrtLinear_qtilde_num : qtilde Examples.sqrtLinear (3 / 4) 1 2 = 9 / 16 := by
  rw [sqrtLinear_qtilde (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 192, with `u = 2√q`, `c = q`, `α = 3/4`, `φ_L = 1`, `φ_H = 2`
(so `φ_L > (1 − α) φ_H`): the threshold quantity is `q̄ = 4/9`. -/
theorem sqrtLinear_qbar3_num : qbar3 Examples.sqrtLinear (3 / 4) 1 2 = 4 / 9 := by
  rw [qbar3, sqrtLinear_qD one_pos (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 192, case 1 with `u = 2√q`, `c = q`, `α = 3/4`, `φ_L = 1`,
`φ_H = 2`: for `m ≥ 25/32` the optimal `q_L` is `9/16` and `q_H = q* = 1`. -/
theorem sqrtLinear_case1 {m : ℝ} (hm : 25 / 32 ≤ m) :
    IsMaxOn (Fobj Examples.sqrtLinear (3 / 4) 1 2 m) (Set.Icc 0 (Qmax Examples.sqrtLinear 1 m))
      (9 / 16) ∧ qHof Examples.sqrtLinear 1 2 m (Examples.sqrtLinear.c (9 / 16) / 1) = 1 := by
  have h := case1 (m := m) Examples.sqrtLinear_smooth (α := 3 / 4) (φL := 1) (φH := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      rw [sqrtLinear_qtilde_num, Examples.sqrtLinear_qstar]
      change (1 : ℝ) + (2 - 1) / 1 * (9 / 16) ≤ 2 * m
      linarith)
  rw [sqrtLinear_qtilde_num, Examples.sqrtLinear_qstar] at h
  exact ⟨h.1.2, h.2.1⟩

/-- Nosal and Rocheteau (2011), p. 192, the threshold with `u = 2√q`, `c = q`, `α = 3/4`,
`φ_L = 1`, `φ_H = 2`: for `m > 0`, `d_L ≤ m` binds iff `m ≤ 4/9`. -/
theorem sqrtLinear_case3_iff {m : ℝ} (hm : 0 < m) :
    IsMaxOn (Fobj Examples.sqrtLinear (3 / 4) 1 2 m) (Set.Icc 0 (Qmax Examples.sqrtLinear 1 m))
      (Qmax Examples.sqrtLinear 1 m) ↔ m ≤ 4 / 9 := by
  rw [case3_iff_threshold Examples.sqrtLinear_smooth (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hm (by norm_num), sqrtLinear_qbar3_num]
  change 1 * m ≤ 4 / 9 ↔ m ≤ 4 / 9
  rw [one_mul]

/-- Nosal and Rocheteau (2011), p. 192, the threshold fails with `u = 2√q`, `c = q`, `α = 1/2`,
`φ_L = 1`, `φ_H = 2` (`φ_L = (1 − α) φ_H`): `d_L ≤ m` never binds. -/
theorem sqrtLinear_never_case3 {m : ℝ} (hm : 0 < m) :
    ¬ IsMaxOn (Fobj Examples.sqrtLinear (1 / 2) 1 2 m) (Set.Icc 0 (Qmax Examples.sqrtLinear 1 m))
      (Qmax Examples.sqrtLinear 1 m) :=
  never_case3 Examples.sqrtLinear_smooth (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hm (by norm_num)

end NosalRocheteau.InformationInflation.ScreeningReduction

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Informed sellers: money demand and the inflation–output relation

Nosal and Rocheteau (2011), Chapter 7, Section 7.5, pp. 186–187, eqs. (7.40)–(7.41), and the
appendix, pp. 192–193, eqs. (7.60)–(7.61).

Real balances are `z = φ_t m`, so that `φ_L = φ_t/γ̄` and `φ_H = φ_t/γ̲` become `1/γ̄` and `1/γ̲`
(`γ_l = γ̲ < γ_h = γ̄`). The cost of holding money is `ı̂ = β⁻¹ − [α/γ̄ + (1 − α)/γ̲]` (`ihat`,
`ihat_eq_zero_iff`). The buyer's problem (7.60) is `max −ı̂ z + σ F(z, q_L)` over `z ≥ 0`,
`c(q_L) ≤ z/γ̄` (`obj760`, `dom760`), with `F` the reduced screening objective of
`ScreeningReduction`; it is the book's (7.60) with `q_H` given by the two-line formula below it
(`obj760_eq`, `Fobj760_eq`, `qH760`, `qH760_eq`, `budget760`).

**The Friedman rule `ı̂ = 0`, (7.40)–(7.41).** (7.37) and (7.39) turn (7.32) into (7.40)
(`obj732_eq_740`). (7.40) separates (`obj740_eq`); its unique maximiser is `q_H = q*` and the root
`q_L` of (7.41) (`qL740`, `ratio_qL740`, `eq_qL740_iff`, `isMaxOn_objL`, `isMaxOn_740_iff`); with
`γ̲ = γ̄` it is `q_H = q_L = q*` (`isMaxOn_740_iff_eq`). So `q_L < q*` iff `γ̲ < γ̄`
(`qL_lt_qstar_iff`), and the allocation is efficient iff `γ̲ = γ̄` (`efficient_iff`). In the
money-demand problem, `(z, q_L)` is optimal at `ı̂ = 0` iff `q_L` solves (7.41) and
`z ≥ γ̲ c(q*) + (γ̄ − γ̲) c(q_L)` (`isMaxOn_ihat_zero_iff`, via `Fobj_le_Wstar` and
`Fobj_at_case1`): buyers hold enough money for the constraints `d ≤ m` not to bind. With `ı̂ < 0`
there is no solution (`not_isMaxOn_of_ihat_neg`).

**`ı̂ > 0`.** A solution exists (`exists_isMaxOn_760`, by compactness; omitted in the book), has
`z > 0` and `q_L > 0` (`pos_z_of_isMaxOn`, `pos_qL_of_isMaxOn`), and `d_H ≤ m` binds
(`budget_le_of_isMaxOn`, `dH_binds`). The first-order condition (7.61) holds at every solution
(`foc_761`), with its second term zero when `d_L ≤ m` does not bind (`foc_761_interior`): the
corner case is handled by differentiating along `q_L = c⁻¹(z/γ̄)` (`Fobj_diag`).

**Limits.** As `ı̂ → 0⁺`, along any choice of solutions, `q_H → q*` and `q_L → q̃_L < q*`
(`tendsto_ihat_zero`, genuine `Tendsto` statements; a choice exists, `exists_selection`); the
proof compares values with the `ı̂ = 0` optimum and uses strict concavity
(`tendsto_of_value`).

**The sign of the correlation.** With informed sellers, at every solution `q_L ≤ q_H` and
`d_L ≤ d_H = m` (`output_velocity_order`), strictly in the limit (`limit_qL_lt_qH`): output and
velocity are lower when inflation is high, the opposite of Section 7.2 (informed buyers).

Instances with `u = 2√q`, `c = q`, `α = 1/2`, `γ̲ = 1`, `γ̄ = 2`, `σ = 1`: `q_L = 1/4` in (7.41)
(`sqrtLinear_qL740`), the `ı̂ = 0` solutions are `q_L = 1/4`, `z ≥ 5/4` (`sqrtLinear_ihat_zero`),
and the limits are `1/4` and `1` (`sqrtLinear_tendsto`).
-/

namespace NosalRocheteau.InformationInflation.ScreeningEquilibrium

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.InformationInflation.ScreeningReduction

/-- Nosal and Rocheteau (2011), p. 193 (used for the limits as `ı̂ → 0`): if `f` is strictly
concave on `[0, ∞)` with maximiser `x₀ ≥ 0`, and `f(x_i) → f(x₀)` from below along a filter with
`x_i ≥ 0`, then `x_i → x₀`. -/
theorem tendsto_of_value {ι : Type*} {l : Filter ι} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Set.Ici 0) f) {x0 : ℝ} (hx0 : 0 ≤ x0)
    (hmax : IsMaxOn f (Set.Ici 0) x0) {xs : ι → ℝ} (hxs : ∀ᶠ i in l, 0 ≤ xs i)
    (hv : ∀ ε, 0 < ε → ∀ᶠ i in l, f x0 - ε < f (xs i)) : Tendsto xs l (𝓝 x0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have h1 : f (x0 + δ) < f x0 := lt_of_isMaxOn_strictConcave hf hmax (Set.mem_Ici.mpr hx0)
    (Set.mem_Ici.mpr (by linarith)) (by linarith)
  obtain ⟨η, hη, hηr, hηl⟩ : ∃ η, 0 < η ∧ f (x0 + δ) ≤ f x0 - η ∧
      (0 ≤ x0 - δ → f (x0 - δ) ≤ f x0 - η) := by
    by_cases h : 0 ≤ x0 - δ
    · have h2 : f (x0 - δ) < f x0 := lt_of_isMaxOn_strictConcave hf hmax (Set.mem_Ici.mpr hx0)
        (Set.mem_Ici.mpr h) (by linarith)
      refine ⟨min (f x0 - f (x0 + δ)) (f x0 - f (x0 - δ)), lt_min (by linarith) (by linarith),
        ?_, fun _ => ?_⟩
      · linarith [min_le_left (f x0 - f (x0 + δ)) (f x0 - f (x0 - δ))]
      · linarith [min_le_right (f x0 - f (x0 + δ)) (f x0 - f (x0 - δ))]
    · exact ⟨f x0 - f (x0 + δ), by linarith, by linarith, fun h' => absurd h' h⟩
  filter_upwards [hv η hη, hxs] with i hi hi0
  have hfi : f (xs i) ≤ f x0 := hmax (Set.mem_Ici.mpr hi0)
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_contra hc
    have hle : xs i ≤ x0 - δ := by linarith [not_lt.mp hc]
    have hm := hf.concaveOn.min_le_of_mem_Icc (Set.mem_Ici.mpr hi0) (Set.mem_Ici.mpr hx0)
      ⟨hle, by linarith⟩
    rw [min_eq_left hfi] at hm
    linarith [hηl (hi0.trans hle)]
  · by_contra hc
    have hle : x0 + δ ≤ xs i := by linarith [not_lt.mp hc]
    have hm := hf.concaveOn.min_le_of_mem_Icc (Set.mem_Ici.mpr hx0) (Set.mem_Ici.mpr hi0)
      ⟨by linarith, hle⟩
    rw [min_eq_right hfi] at hm
    linarith

variable (P : DMPrefs) (α σ γl γh : ℝ)

/-- Nosal and Rocheteau (2011), p. 193: the expected cost of holding money,
`ı̂ = β⁻¹ − [α/γ̄ + (1 − α)/γ̲]`, with `γ_l = γ̲`, `γ_h = γ̄`. -/
noncomputable def ihat (β : ℝ) : ℝ := β⁻¹ - (α / γh + (1 - α) / γl)

/-- Nosal and Rocheteau (2011), p. 187, eq. (7.40): the buyer's objective at `ı̂ = 0`,
`(1 − α)[u(q_H) − c(q_H) − ((γ̄ − γ̲)/γ̲) c(q_L)] + α [u(q_L) − c(q_L)]`. -/
noncomputable def obj740 (qH qL : ℝ) : ℝ :=
  (1 - α) * (P.u qH - P.c qH - (γh - γl) / γl * P.c qL) + α * (P.u qL - P.c qL)

/-- Nosal and Rocheteau (2011), p. 187, (7.40): the `q_L` part of (7.40),
`α [u(q_L) − c(q_L)] − (1 − α) ((γ̄ − γ̲)/γ̲) c(q_L)`. -/
noncomputable def objL (qL : ℝ) : ℝ := α * P.surplus qL - (1 - α) * ((γh - γl) / γl) * P.c qL

/-- Nosal and Rocheteau (2011), p. 187, eq. (7.41): the high-inflation quantity at `ı̂ = 0`, the
solution of `u'(q_L)/c'(q_L) = 1 + ((1 − α)/α)(γ̄/γ̲ − 1)` (it is `q̃_L` of (7.58) with
`φ_L = 1/γ̄`, `φ_H = 1/γ̲`). -/
noncomputable def qL740 : ℝ := qtilde P α γh⁻¹ γl⁻¹

/-- Nosal and Rocheteau (2011), p. 193, (7.60): the buyer's objective in real balances
`z = φ_t m` and `q_L`, `−ı̂ z + σ F(q_L)`, where `F` is the reduced screening objective with
`φ_L = 1/γ̄`, `φ_H = 1/γ̲`, `m = z`. -/
noncomputable def obj760 (ih z qL : ℝ) : ℝ := -ih * z + σ * Fobj P α γh⁻¹ γl⁻¹ z qL

/-- Nosal and Rocheteau (2011), p. 193: the choice set of (7.60): `z ≥ 0` and
`q_L ∈ [0, c⁻¹(z/γ̄)]` (the constraint `d_L ≤ m`). -/
def dom760 : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 ∈ Set.Icc 0 (Qmax P γh⁻¹ p.1)}

/-- Nosal and Rocheteau (2011), p. 193: the `H`-state quantity of (7.60),
`q_H = q*` if `z ≥ γ̲ c(q*) + (γ̄ − γ̲) c(q_L)`, `c⁻¹(z/γ̲ − ((γ̄ − γ̲)/γ̲) c(q_L))` otherwise. -/
noncomputable def qH760 (z qL : ℝ) : ℝ := qHof P γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹)

variable {P α σ γl γh}

/-- Nosal and Rocheteau (2011), p. 193: `ı̂ = 0` iff the expected gross real return of money
`R̄ = (1 − α)/γ̲ + α/γ̄` equals `β⁻¹` (the Friedman rule of Section 7.1). -/
theorem ihat_eq_zero_iff {β : ℝ} : ihat α γl γh β = 0 ↔ (1 - α) / γl + α / γh = β⁻¹ := by
  unfold ihat
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 193: with `φ_L = 1/γ̄` and `φ_H = 1/γ̲`,
`(φ_H − φ_L)/φ_L = (γ̄ − γ̲)/γ̲`. -/
theorem kappa_eq (hl : 0 < γl) (hh : 0 < γh) : (γl⁻¹ - γh⁻¹) / γh⁻¹ = (γh - γl) / γl := by
  field_simp

/-- Nosal and Rocheteau (2011), p. 193: `φ_L = 1/γ̄ < φ_H = 1/γ̲` iff `γ̲ < γ̄`. -/
theorem phi_lt (hl : 0 < γl) (hlh : γl < γh) : γh⁻¹ < γl⁻¹ := inv_strictAnti₀ hl hlh

/-- Nosal and Rocheteau (2011), p. 193: the `H`-budget of (7.60) is
`z/γ̲ − ((γ̄ − γ̲)/γ̲) c(q_L)`. -/
theorem budget760 (hl : 0 < γl) (hh : 0 < γh) (z qL : ℝ) :
    budgetH γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹) = z / γl - (γh - γl) / γl * P.c qL := by
  rw [budgetH_c_div (inv_pos.mpr hh), kappa_eq hl hh, div_eq_inv_mul z γl]

/-- Nosal and Rocheteau (2011), p. 193, the two-line formula for `q_H` below (7.60). -/
theorem qH760_eq (hl : 0 < γl) (hh : 0 < γh) (z qL : ℝ) :
    qH760 P γl γh z qL = if γl * P.c P.qstar + (γh - γl) * P.c qL ≤ z then P.qstar
      else P.cinv (z / γl - (γh - γl) / γl * P.c qL) := by
  have key : γl * P.c P.qstar + (γh - γl) * P.c qL ≤ z ↔
      P.c P.qstar ≤ z / γl - (γh - γl) / γl * P.c qL := by
    rw [show z / γl - (γh - γl) / γl * P.c qL = (z - (γh - γl) * P.c qL) / γl by ring,
      le_div_iff₀ hl]
    constructor <;> intro h <;> linarith
  unfold qH760 qHof
  rw [budget760 hl hh]
  unfold tq
  simp only [key]

/-- Nosal and Rocheteau (2011), p. 193, eq. (7.60): the objective is
`−ı̂ z + σ {(1 − α)[u(q_H) − c(q_H) − ((γ̄ − γ̲)/γ̲) c(q_L)] + α [u(q_L) − c(q_L)]}`, i.e. the
`H`-state surplus is the match surplus net of the informational rent. -/
theorem obj760_eq (hl : 0 < γl) (hh : 0 < γh) (ih z qL : ℝ) :
    obj760 P α σ γl γh ih z qL = -ih * z + σ * obj740 P α γl γh (qH760 P γl γh z qL) qL := by
  unfold obj760 Fobj SHb obj740 qH760 qHof
  rw [tS_eq_surplus]
  unfold DMPrefs.surplus
  have : (γl⁻¹ - γh⁻¹) * (P.c qL / γh⁻¹) = (γh - γl) / γl * P.c qL := by
    rw [← kappa_eq hl hh]; ring
  rw [this]

/-- Nosal and Rocheteau (2011), p. 187: (7.40) separates into the `H`-surplus and the `q_L`
part. -/
theorem obj740_eq (qH qL : ℝ) :
    obj740 P α γl γh qH qL = (1 - α) * P.surplus qH + objL P α γl γh qL := by
  unfold obj740 objL DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), pp. 186–187: with `φ_H = φ_t/γ̲`, `φ_L = φ_t/γ̄`, the binding
constraints (7.37) and (7.39) turn the objective (7.32) into (7.40). -/
theorem obj732_eq_740 {φt qL dL qH dH : ℝ} (hφt : 0 < φt) (hl : 0 < γl) (hh : 0 < γh)
    (h737 : P.c qL = φt / γh * dL) (h739 : -P.c qH + φt / γl * dH = (φt / γl - φt / γh) * dL) :
    Screening.buyerObj P α (φt / γh) (φt / γl) ⟨qL, dL, qH, dH⟩ = obj740 P α γl γh qH qL := by
  unfold Screening.buyerObj obj740
  dsimp only
  have h1 : φt / γl * dH = P.c qH + (γh - γl) / γl * P.c qL := by
    rw [h737]
    have : (φt / γl - φt / γh) * dL = (γh - γl) / γl * (φt / γh * dL) := by
      field_simp
    linarith
  rw [h1, ← h737]
  ring

/-! ## The Friedman rule `ı̂ = 0`: (7.40)–(7.41) -/

/-- Nosal and Rocheteau (2011), p. 187: the `q_L` part of (7.40) is strictly concave when
`γ̲ ≤ γ̄`. -/
theorem objL_strictConcaveOn (hα0 : 0 < α) (hα1 : α ≤ 1) (hl : 0 < γl) (hlh : γl ≤ γh) :
    StrictConcaveOn ℝ (Set.Ici 0) (objL P α γl γh) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hs := P.surplus_strictConcaveOn.2 hx hy hxy ha hb hab
  have hc := P.c_convexOn.2 hx hy ha.le hb.le hab
  have hk : 0 ≤ (1 - α) * ((γh - γl) / γl) := mul_nonneg (by linarith) (div_nonneg (by linarith)
    hl.le)
  simp only [smul_eq_mul] at hs hc ⊢
  unfold objL
  have key : a * (α * P.surplus x - (1 - α) * ((γh - γl) / γl) * P.c x) +
      b * (α * P.surplus y - (1 - α) * ((γh - γl) / γl) * P.c y) =
      α * (a * P.surplus x + b * P.surplus y) -
        (1 - α) * ((γh - γl) / γl) * (a * P.c x + b * P.c y) := by ring
  rw [key]
  have h1 := mul_lt_mul_of_pos_left hs hα0
  have h2 := mul_le_mul_of_nonneg_left hc hk
  linarith

/-- Nosal and Rocheteau (2011), p. 187: under `DMPrefs.Smooth`, the derivative of the `q_L` part of
(7.40) is `c'(q) [α (u'(q)/c'(q) − 1) − (1 − α)(γ̄ − γ̲)/γ̲]`. -/
theorem hasDerivAt_objL (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (objL P α γl γh)
      (deriv P.c q * (α * (ratio P q - 1) - (1 - α) * ((γh - γl) / γl))) q := by
  have hc := (hS.c_differentiableAt q hq).hasDerivAt
  have hu := (hS.u_differentiableAt q hq).hasDerivAt
  have h := ((hu.sub hc).const_mul α).sub (hc.const_mul ((1 - α) * ((γh - γl) / γl)))
  convert h using 1
  · rfl
  · rw [deriv_u_eq_ratio_mul hS hq]
    ring

/-- Nosal and Rocheteau (2011), p. 187, eq. (7.41): `q_L` of (7.41) solves
`u'(q_L)/c'(q_L) = 1 + ((1 − α)/α)(γ̄/γ̲ − 1)` and `0 < q_L < q*` when `γ̲ < γ̄`. -/
theorem ratio_qL740 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh) :
    ratio P (qL740 P α γl γh) = 1 + (1 - α) / α * (γh / γl - 1) ∧
      qL740 P α γl γh ∈ Set.Ioo 0 P.qstar := by
  have hh : 0 < γh := hl.trans hlh
  refine ⟨?_, qtilde_mem hS hα0 hα1 (inv_pos.mpr hh) (phi_lt hl hlh)⟩
  have e : γh / γl - 1 = (γl⁻¹ - γh⁻¹) / γh⁻¹ := by rw [kappa_eq hl hh]; field_simp
  rw [qL740, ratio_qtilde hS hα0 hα1 (inv_pos.mpr hh) (phi_lt hl hlh), ← e]

/-- Nosal and Rocheteau (2011), p. 187, (7.41): `q_L` of (7.41) is the unique positive solution
of (7.41). -/
theorem eq_qL740_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    {q : ℝ} (hq : 0 < q) :
    ratio P q = 1 + (1 - α) / α * (γh / γl - 1) ↔ q = qL740 P α γl γh := by
  have hh : 0 < γh := hl.trans hlh
  have e : γh / γl - 1 = (γl⁻¹ - γh⁻¹) / γh⁻¹ := by rw [kappa_eq hl hh]; field_simp
  rw [e, qL740]
  exact eq_qtilde_iff hS hα0 hα1 (inv_pos.mpr hh) (phi_lt hl hlh) hq

/-- Nosal and Rocheteau (2011), p. 187: when `γ̲ < γ̄`, `q_L` of (7.41) maximises the `q_L` part of
(7.40) over `q ≥ 0`. -/
theorem isMaxOn_objL (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh) :
    IsMaxOn (objL P α γl γh) (Set.Ici 0) (qL740 P α γl γh) := by
  obtain ⟨hr, hq0, _⟩ := ratio_qL740 hS hα0 hα1 hl hlh
  have hd := hasDerivAt_objL (α := α) (γl := γl) (γh := γh) hS hq0
  have h0 : deriv P.c (qL740 P α γl γh) * (α * (ratio P (qL740 P α γl γh) - 1) -
      (1 - α) * ((γh - γl) / γl)) = 0 := by
    rw [hr]
    have : α * (1 + (1 - α) / α * (γh / γl - 1) - 1) - (1 - α) * ((γh - γl) / γl) = 0 := by
      field_simp
      ring
    rw [this, mul_zero]
  rw [h0] at hd
  intro y hy
  have := concave_le_tangent (objL_strictConcaveOn (P := P) hα0 hα1.le hl hlh.le).concaveOn
    (Set.mem_Ici.mpr hq0.le) hy hd
  simp only [Set.mem_ofPred_eq]
  linarith

/-- Nosal and Rocheteau (2011), p. 187: the unique maximiser of (7.40) over `q_H, q_L ≥ 0` is
`q_H = q*` and `q_L` of (7.41), when `γ̲ < γ̄`. -/
theorem isMaxOn_740_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) {qH qL : ℝ} (hqH : 0 ≤ qH) (hqL : 0 ≤ qL) :
    IsMaxOn (fun p : ℝ × ℝ => obj740 P α γl γh p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) (qH, qL) ↔
      qH = P.qstar ∧ qL = qL740 P α γl γh := by
  have hmaxL := isMaxOn_objL hS hα0 hα1 hl hlh
  have hconcL := objL_strictConcaveOn (P := P) hα0 hα1.le hl hlh.le
  have hq0 := (ratio_qL740 hS hα0 hα1 hl hlh).2.1
  constructor
  · intro hmax
    have h1 := hmax (show (P.qstar, qL) ∈ Set.Ici 0 ×ˢ Set.Ici 0 from
      ⟨Set.mem_Ici.mpr P.qstar_pos.le, Set.mem_Ici.mpr hqL⟩)
    have h2 := hmax (show (qH, qL740 P α γl γh) ∈ Set.Ici 0 ×ˢ Set.Ici 0 from
      ⟨Set.mem_Ici.mpr hqH, Set.mem_Ici.mpr hq0.le⟩)
    simp only [Set.mem_ofPred_eq, obj740_eq] at h1 h2
    constructor
    · by_contra hne
      have := P.surplus_lt_qstar hqH hne
      nlinarith
    · by_contra hne
      have := lt_of_isMaxOn_strictConcave hconcL hmaxL (Set.mem_Ici.mpr hq0.le)
        (Set.mem_Ici.mpr hqL) hne
      linarith
  · rintro ⟨rfl, rfl⟩ p hp
    simp only [Set.mem_ofPred_eq, obj740_eq]
    have h1 := P.qstar_isMaxOn hp.1
    have h2 := hmaxL hp.2
    simp only [Set.mem_ofPred_eq] at h1 h2
    nlinarith

/-- Nosal and Rocheteau (2011), p. 187: when `γ̲ = γ̄` (no informational asymmetry about the value
of money), (7.40) is maximised uniquely at `q_H = q_L = q*`. -/
theorem isMaxOn_740_iff_eq (hα0 : 0 < α) (hα1 : α < 1) {qH qL : ℝ} (hqH : 0 ≤ qH)
    (hqL : 0 ≤ qL) :
    IsMaxOn (fun p : ℝ × ℝ => obj740 P α γl γl p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) (qH, qL) ↔
      qH = P.qstar ∧ qL = P.qstar := by
  have hsimp : ∀ a b, obj740 P α γl γl a b = (1 - α) * P.surplus a + α * P.surplus b := by
    intro a b; unfold obj740 DMPrefs.surplus; ring
  constructor
  · intro hmax
    have h1 := hmax (show (P.qstar, qL) ∈ Set.Ici 0 ×ˢ Set.Ici 0 from
      ⟨Set.mem_Ici.mpr P.qstar_pos.le, Set.mem_Ici.mpr hqL⟩)
    have h2 := hmax (show (qH, P.qstar) ∈ Set.Ici 0 ×ˢ Set.Ici 0 from
      ⟨Set.mem_Ici.mpr hqH, Set.mem_Ici.mpr P.qstar_pos.le⟩)
    simp only [Set.mem_ofPred_eq, hsimp] at h1 h2
    constructor
    · by_contra hne
      have := P.surplus_lt_qstar hqH hne
      nlinarith
    · by_contra hne
      have := P.surplus_lt_qstar hqL hne
      nlinarith
  · rintro ⟨rfl, rfl⟩ p hp
    simp only [Set.mem_ofPred_eq, hsimp]
    have h1 := P.qstar_isMaxOn hp.1
    have h2 := P.qstar_isMaxOn hp.2
    simp only [Set.mem_ofPred_eq] at h1 h2
    nlinarith

/-- Nosal and Rocheteau (2011), p. 187 ("When the Friedman rule is implemented, the quantity traded
in the low-inflation state is socially efficient, while the quantity traded in the high-inflation
state is inefficiently low, provided that `γ̲ < γ̄`"): at the maximiser of (7.40), `q_H = q*`, and
`q_L < q*` iff `γ̲ < γ̄` (with `γ̲ ≤ γ̄`). -/
theorem qL_lt_qstar_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl ≤ γh) {qH qL : ℝ} (hqH : 0 ≤ qH) (hqL : 0 ≤ qL)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj740 P α γl γh p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)
      (qH, qL)) : qH = P.qstar ∧ (qL < P.qstar ↔ γl < γh) := by
  rcases hlh.lt_or_eq with h | h
  · obtain ⟨h1, h2⟩ := (isMaxOn_740_iff hS hα0 hα1 hl h hqH hqL).mp hmax
    exact ⟨h1, iff_of_true (h2 ▸ (ratio_qL740 hS hα0 hα1 hl h).2.2) h⟩
  · subst h
    obtain ⟨h1, h2⟩ := (isMaxOn_740_iff_eq hα0 hα1 hqH hqL).mp hmax
    exact ⟨h1, iff_of_false (by rw [h2]; exact lt_irrefl _) (lt_irrefl _)⟩

/-- Nosal and Rocheteau (2011), p. 187 ("In order to implement the efficient allocation, the money
growth rate must also be constant, `γ̄ = γ̲`"): `q_H = q_L = q*` maximises (7.40) iff `γ̲ = γ̄`. -/
theorem efficient_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl ≤ γh) :
    IsMaxOn (fun p : ℝ × ℝ => obj740 P α γl γh p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)
      (P.qstar, P.qstar) ↔ γl = γh := by
  constructor
  · intro hmax
    have := (qL_lt_qstar_iff hS hα0 hα1 hl hlh P.qstar_pos.le P.qstar_pos.le hmax).2
    by_contra hne
    exact lt_irrefl _ (this.mpr (lt_of_le_of_ne hlh hne))
  · rintro rfl
    exact (isMaxOn_740_iff_eq hα0 hα1 P.qstar_pos.le P.qstar_pos.le).mpr ⟨rfl, rfl⟩

/-! ## The money-demand problem (7.60) -/

/-- Nosal and Rocheteau (2011), p. 193, (7.60): `F(z, q_L)` equals the bracket of (7.60). -/
theorem Fobj760_eq (hl : 0 < γl) (hh : 0 < γh) (z qL : ℝ) :
    Fobj P α γh⁻¹ γl⁻¹ z qL = obj740 P α γl γh (qH760 P γl γh z qL) qL := by
  have h := obj760_eq (P := P) (α := α) (σ := 1) hl hh 0 z qL
  unfold obj760 at h
  linarith

/-- Nosal and Rocheteau (2011), p. 193: `(z, q_L)` is in the choice set iff `z ≥ 0`, `q_L ≥ 0`
and `c(q_L) ≤ z/γ̄`. -/
theorem mem_dom760_iff (hh : 0 < γh) {p : ℝ × ℝ} :
    p ∈ dom760 P γh ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ P.c p.2 ≤ γh⁻¹ * p.1 := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, ((mem_Icc_Qmax_iff (inv_pos.mpr hh).le h0).mp h1).1,
      ((mem_Icc_Qmax_iff (inv_pos.mpr hh).le h0).mp h1).2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, (mem_Icc_Qmax_iff (inv_pos.mpr hh).le h0).mpr ⟨h1, h2⟩⟩

/-- Nosal and Rocheteau (2011), p. 193: in the choice set, `F(z, q_L) = (1 − α)[u(q_H) − c(q_H)] +
[α (u(q_L) − c(q_L)) − (1 − α)((γ̄ − γ̲)/γ̲) c(q_L)]` is at most its value
`(1 − α)[u(q*) − c(q*)] + (the (7.41) value)` at `q_H = q*`, `q_L` of (7.41). -/
theorem Fobj_le_Wstar (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) {p : ℝ × ℝ} (hp : p ∈ dom760 P γh) :
    Fobj P α γh⁻¹ γl⁻¹ p.1 p.2 ≤
      (1 - α) * P.surplus P.qstar + objL P α γl γh (qL740 P α γl γh) := by
  have hh : 0 < γh := hl.trans hlh
  obtain ⟨_, hq0, _⟩ := (mem_dom760_iff hh).mp hp
  rw [Fobj760_eq hl hh, obj740_eq]
  have h1 := P.qstar_isMaxOn (Set.mem_Ici.mpr (tq_nonneg (P := P)
    (budgetH γh⁻¹ γl⁻¹ p.1 (P.c p.2 / γh⁻¹))))
  have h2 := isMaxOn_objL hS hα0 hα1 hl hlh (Set.mem_Ici.mpr hq0)
  simp only [Set.mem_ofPred_eq] at h1 h2
  unfold qH760 qHof
  nlinarith

/-- Nosal and Rocheteau (2011), p. 192, case 1, in real balances: if
`z ≥ γ̲ c(q*) + (γ̄ − γ̲) c(q_L)` with `q_L` of (7.41), then `(z, q_L)` is feasible, `q_H = q*`,
and `F(z, q_L)` attains the bound of `Fobj_le_Wstar`. -/
theorem Fobj_at_case1 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) {z : ℝ}
    (hz : γl * P.c P.qstar + (γh - γl) * P.c (qL740 P α γl γh) ≤ z) :
    (z, qL740 P α γl γh) ∈ dom760 P γh ∧ qH760 P γl γh z (qL740 P α γl γh) = P.qstar ∧
      Fobj P α γh⁻¹ γl⁻¹ z (qL740 P α γl γh) =
        (1 - α) * P.surplus P.qstar + objL P α γl γh (qL740 P α γl γh) := by
  have hh : 0 < γh := hl.trans hlh
  have hc : P.c P.qstar + (γl⁻¹ - γh⁻¹) / γh⁻¹ * P.c (qtilde P α γh⁻¹ γl⁻¹) ≤ γl⁻¹ * z := by
    rw [kappa_eq hl hh, ← div_eq_inv_mul, le_div_iff₀ hl]
    have : (P.c P.qstar + (γh - γl) / γl * P.c (qtilde P α γh⁻¹ γl⁻¹)) * γl =
        γl * P.c P.qstar + (γh - γl) * P.c (qL740 P α γl γh) := by
      unfold qL740; field_simp
    linarith
  obtain ⟨⟨hI, _⟩, hqH, _⟩ := case1 hS hα0 hα1 (inv_pos.mpr hh) (phi_lt hl hlh) hc
  have hqH' : qH760 P γl γh z (qL740 P α γl γh) = P.qstar := hqH
  have hcq0 : 0 ≤ P.c (qL740 P α γl γh) :=
    P.c_nonneg (ratio_qL740 hS hα0 hα1 hl hlh).2.1.le
  have h1 := mul_nonneg hl.le (zbar_pos P).le
  have h2 := mul_nonneg (sub_nonneg.mpr hlh.le) hcq0
  have hz0 : 0 ≤ z := by linarith
  refine ⟨⟨hz0, hI⟩, hqH', ?_⟩
  rw [Fobj760_eq hl hh, obj740_eq, hqH']

/-- Nosal and Rocheteau (2011), p. 187 and p. 193 (the Friedman rule `ı̂ = 0`): `(z, q_L)` solves
(7.60) iff `q_L` is the (7.41) quantity and `z ≥ γ̲ c(q*) + (γ̄ − γ̲) c(q_L)` (buyers hold enough
money to be unconstrained, so the constraints `d ≤ m` can be ignored). -/
theorem isMaxOn_ihat_zero_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) (hσ : 0 < σ) {z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh) :
    IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh 0 p.1 p.2) (dom760 P γh) (z, qL) ↔
      qL = qL740 P α γl γh ∧ γl * P.c P.qstar + (γh - γl) * P.c (qL740 P α γl γh) ≤ z := by
  have hh : 0 < γh := hl.trans hlh
  obtain ⟨hz0, hq0, hcq⟩ := (mem_dom760_iff hh).mp hp
  have hq0' := (ratio_qL740 hS hα0 hα1 hl hlh).2.1
  set z1 := γl * P.c P.qstar + (γh - γl) * P.c (qL740 P α γl γh) with hz1
  constructor
  · intro hmax
    obtain ⟨hd1, _, hv1⟩ := Fobj_at_case1 hS hα0 hα1 hl hlh (le_refl z1)
    have h1 := hmax hd1
    simp only [Set.mem_ofPred_eq, obj760, zero_mul, neg_zero, zero_add] at h1
    have hge := le_of_mul_le_mul_left (hv1 ▸ h1) hσ
    rw [Fobj760_eq hl hh, obj740_eq] at hge
    have hsur := P.qstar_isMaxOn (Set.mem_Ici.mpr (tq_nonneg (P := P)
      (budgetH γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹))))
    have hL := isMaxOn_objL hS hα0 hα1 hl hlh (Set.mem_Ici.mpr hq0)
    simp only [Set.mem_ofPred_eq] at hsur hL
    have hqLeq : qL = qL740 P α γl γh := by
      by_contra hne
      have := lt_of_isMaxOn_strictConcave (objL_strictConcaveOn (P := P) hα0 hα1.le hl hlh.le)
        (isMaxOn_objL hS hα0 hα1 hl hlh) (Set.mem_Ici.mpr hq0'.le) (Set.mem_Ici.mpr hq0) hne
      unfold qH760 qHof at hge
      nlinarith
    refine ⟨hqLeq, ?_⟩
    have hqH : qH760 P γl γh z qL = P.qstar := by
      by_contra hne
      have := P.surplus_lt_qstar (tq_nonneg (P := P) (budgetH γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹))) hne
      unfold qH760 qHof at hge
      nlinarith
    rw [qH760_eq hl hh] at hqH
    by_contra hlt
    have hlt' : ¬ γl * P.c P.qstar + (γh - γl) * P.c qL ≤ z := by rw [hqLeq]; exact hlt
    simp only [hlt', ↓reduceIte] at hqH
    have hB : 0 ≤ z / γl - (γh - γl) / γl * P.c qL := by
      rw [← budget760 hl hh]
      exact le_trans (mul_nonneg (inv_pos.mpr hh).le hz0)
        (budgetH_ge (phi_lt hl hlh).le ((c_div_mem (inv_pos.mpr hh) hz0 hp.2).2))
    have hlt2 : z / γl - (γh - γl) / γl * P.c qL < P.c P.qstar := by
      rw [show z / γl - (γh - γl) / γl * P.c qL = (z - (γh - γl) * P.c qL) / γl by ring,
        div_lt_iff₀ hl]
      push Not at hlt'
      linarith
    have := (P.cinv_lt_iff hB P.qstar_pos.le).mpr hlt2
    rw [hqH] at this
    exact lt_irrefl _ this
  · rintro ⟨rfl, hz⟩ p hp'
    obtain ⟨_, _, hv⟩ := Fobj_at_case1 hS hα0 hα1 hl hlh hz
    have := Fobj_le_Wstar hS hα0 hα1 hl hlh hp'
    simp only [Set.mem_ofPred_eq, obj760, zero_mul, neg_zero, zero_add]
    rw [hv]
    exact mul_le_mul_of_nonneg_left this hσ.le

/-- Nosal and Rocheteau (2011), p. 193 (`ı̂ < 0`): when the expected return on money exceeds the
rate of time preference, (7.60) has no solution (holding more money is always better). -/
theorem not_isMaxOn_of_ihat_neg (hα1 : α ≤ 1) (hl : 0 < γl) (hlh : γl < γh) (hσ : 0 ≤ σ)
    {ih : ℝ}
    (hih : ih < 0) {p : ℝ × ℝ} (hp : p ∈ dom760 P γh) :
    ¬ IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) p := by
  have hh : 0 < γh := hl.trans hlh
  obtain ⟨hz0, hq0, hcq⟩ := (mem_dom760_iff hh).mp hp
  intro hmax
  have hp' : (p.1 + 1, p.2) ∈ dom760 P γh := (mem_dom760_iff hh).mpr
    ⟨by linarith, hq0, by dsimp only; nlinarith [inv_pos.mpr hh]⟩
  have h1 := hmax hp'
  simp only [Set.mem_ofPred_eq] at h1
  have hd := c_div_mem (inv_pos.mpr hh) hz0 hp.2
  have hB : 0 ≤ budgetH γh⁻¹ γl⁻¹ p.1 (P.c p.2 / γh⁻¹) :=
    le_trans (mul_nonneg (inv_pos.mpr hh).le hz0) (budgetH_ge (phi_lt hl hlh).le hd.2)
  have hBB : budgetH γh⁻¹ γl⁻¹ p.1 (P.c p.2 / γh⁻¹) ≤
      budgetH γh⁻¹ γl⁻¹ (p.1 + 1) (P.c p.2 / γh⁻¹) := by
    unfold budgetH; nlinarith [inv_pos.mpr hl]
  have hT := tS_monotoneOn (P := P) (Set.mem_Ici.mpr hB) (Set.mem_Ici.mpr (hB.trans hBB)) hBB
  unfold obj760 Fobj SHb at h1
  have : σ * ((1 - α) * (tS P (budgetH γh⁻¹ γl⁻¹ p.1 (P.c p.2 / γh⁻¹)))) ≤
      σ * ((1 - α) * (tS P (budgetH γh⁻¹ γl⁻¹ (p.1 + 1) (P.c p.2 / γh⁻¹)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (by linarith)) hσ
  nlinarith

/-- Nosal and Rocheteau (2011), p. 193: the bracket of (7.60) is at most `u(q*) − c(q*)`. -/
theorem Fobj_le_sstar (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    {p : ℝ × ℝ} (hp : p ∈ dom760 P γh) :
    Fobj P α γh⁻¹ γl⁻¹ p.1 p.2 ≤ P.surplus P.qstar := by
  have hh : 0 < γh := hl.trans hlh
  obtain ⟨_, hq0, _⟩ := (mem_dom760_iff hh).mp hp
  rw [Fobj760_eq hl hh, obj740_eq]
  have h1 := P.qstar_isMaxOn (Set.mem_Ici.mpr (tq_nonneg (P := P)
    (budgetH γh⁻¹ γl⁻¹ p.1 (P.c p.2 / γh⁻¹))))
  have h2 := P.qstar_isMaxOn (Set.mem_Ici.mpr hq0)
  simp only [Set.mem_ofPred_eq] at h1 h2
  have hk : 0 ≤ (1 - α) * ((γh - γl) / γl) * P.c p.2 :=
    mul_nonneg (mul_nonneg (by linarith) (div_nonneg (by linarith) hl.le)) (P.c_nonneg hq0)
  unfold qH760 qHof objL
  nlinarith

/-- Nosal and Rocheteau (2011), p. 193: with no money, `z = q_L = 0`, the bracket of (7.60) is
`0`. -/
theorem Fobj_zero (φL φH : ℝ) : Fobj P α φL φH 0 0 = 0 := by
  unfold Fobj SHb budgetH
  rw [P.c_zero, zero_div, mul_zero, mul_zero, sub_zero, sub_zero, P.surplus_zero,
    (tS_demandShape (P := P)).map_zero]
  ring

/-- Nosal and Rocheteau (2011), p. 193 (omitted in the book): for `ı̂ > 0` the money-demand
problem (7.60) has a solution. -/
theorem exists_isMaxOn_760 (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    (hσ : 0 ≤ σ) {ih : ℝ} (hih : 0 < ih) :
    ∃ p ∈ dom760 P γh, IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2)
      (dom760 P γh) p := by
  have hh : 0 < γh := hl.trans hlh
  have hs := P.surplus_qstar_pos
  set Z := σ * P.surplus P.qstar / ih + 1 with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set K : Set (ℝ × ℝ) := (Set.Icc 0 Z ×ˢ Set.Icc 0 (P.cinv (γh⁻¹ * Z))) ∩
    {p | P.c (max p.2 0) ≤ γh⁻¹ * p.1} with hKdef
  have hcont : Continuous (fun p : ℝ × ℝ => P.c (max p.2 0)) :=
    P.c_continuousOn.comp_continuous (continuous_snd.max continuous_const)
      (fun p => Set.mem_Ici.mpr (le_max_right _ _))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le hcont (continuous_const.mul continuous_fst))
  have hKdom : K ⊆ dom760 P γh := by
    rintro p ⟨⟨⟨h1, _⟩, ⟨h3, _⟩⟩, h5⟩
    simp only [Set.mem_ofPred_eq] at h5
    rw [max_eq_left h3] at h5
    exact (mem_dom760_iff hh).mpr ⟨h1, h3, h5⟩
  have hdomK : ∀ p ∈ dom760 P γh, p.1 ≤ Z → p ∈ K := by
    intro p hp hpZ
    obtain ⟨h1, h2, h3⟩ := (mem_dom760_iff hh).mp hp
    refine ⟨⟨⟨h1, hpZ⟩, (mem_Icc_Qmax_iff (inv_pos.mpr hh).le hZ0).mpr
      ⟨h2, h3.trans (mul_le_mul_of_nonneg_left hpZ (inv_pos.mpr hh).le)⟩⟩, ?_⟩
    change P.c (max p.2 0) ≤ γh⁻¹ * p.1
    rw [max_eq_left h2]
    exact h3
  have h0dom : ((0 : ℝ), (0 : ℝ)) ∈ dom760 P γh :=
    (mem_dom760_iff hh).mpr ⟨le_rfl, le_rfl, by rw [P.c_zero, mul_zero]⟩
  have h0K : ((0 : ℝ), (0 : ℝ)) ∈ K := hdomK _ h0dom hZ0
  have hmapsK : Set.MapsTo (fun p : ℝ × ℝ => p.2) K (Set.Ici 0) :=
    fun p hp => Set.mem_Ici.mpr ((mem_dom760_iff hh).mp (hKdom hp)).2.1
  have hc : ContinuousOn (fun p : ℝ × ℝ => P.c p.2) K :=
    P.c_continuousOn.comp continuous_snd.continuousOn hmapsK
  have hu : ContinuousOn (fun p : ℝ × ℝ => P.u p.2) K :=
    P.u_continuousOn.comp continuous_snd.continuousOn hmapsK
  have hB : ContinuousOn (fun p : ℝ × ℝ => γl⁻¹ * p.1 - (γl⁻¹ - γh⁻¹) * (P.c p.2 / γh⁻¹)) K :=
    (continuous_const.mul continuous_fst).continuousOn.sub
      (continuousOn_const.mul (hc.div_const _))
  have hBmaps : Set.MapsTo (fun p : ℝ × ℝ => γl⁻¹ * p.1 - (γl⁻¹ - γh⁻¹) * (P.c p.2 / γh⁻¹)) K
      (Set.Ici 0) := by
    intro p hp
    obtain ⟨h1, _⟩ := hKdom hp
    exact Set.mem_Ici.mpr (le_trans (mul_nonneg (inv_pos.mpr hh).le h1)
      (budgetH_ge (phi_lt hl hlh).le (c_div_mem (inv_pos.mpr hh) h1 (hKdom hp).2).2))
  have hT := (tS_demandShape (P := P)).continuousOn_Ici.comp hB hBmaps
  have hcontK : ContinuousOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) K :=
    (continuous_const.mul continuous_fst).continuousOn.add (continuousOn_const.mul
      ((continuousOn_const.mul (hT.sub (continuousOn_const.mul (hc.div_const _)))).add
        (continuousOn_const.mul (hu.sub hc))))
  obtain ⟨p0, hp0K, hp0⟩ := hK.exists_isMaxOn ⟨_, h0K⟩ hcontK
  refine ⟨p0, hKdom hp0K, fun p hp => ?_⟩
  by_cases hpZ : p.1 ≤ Z
  · exact hp0 (hdomK p hp hpZ)
  · have h00 := hp0 h0K
    simp only [Set.mem_ofPred_eq] at h00 ⊢
    have hz : obj760 P α σ γl γh ih 0 0 = 0 := by
      unfold obj760; rw [Fobj_zero]; ring
    rw [hz] at h00
    unfold obj760 at h00
    have hF := mul_le_mul_of_nonneg_left (Fobj_le_sstar hα0 hα1 hl hlh hp) hσ
    have hlt : ih * Z < ih * p.1 := mul_lt_mul_of_pos_left (not_le.mp hpZ) hih
    have hiZ : ih * Z = σ * P.surplus P.qstar + ih := by rw [hZ]; field_simp
    unfold obj760
    linarith

/-- Nosal and Rocheteau (2011), p. 193: along the line where `d_L ≤ m` binds,
`q_L = c⁻¹(z/γ̄)`, the bracket of (7.60) is `(1 − α)[S(z/γ̄) − ((γ̄ − γ̲)/γ̲)(z/γ̄)] +
α [u(c⁻¹(z/γ̄)) − z/γ̄]`, with `S` the take-it-or-leave-it surplus. -/
theorem Fobj_diag (hl : 0 < γl) (hh : 0 < γh) {t : ℝ} (ht : 0 ≤ t) :
    Fobj P α γh⁻¹ γl⁻¹ t (P.cinv (γh⁻¹ * t)) =
      (1 - α) * (tS P (γh⁻¹ * t) - (γh - γl) / γl * (γh⁻¹ * t)) + α * g P (γh⁻¹ * t) := by
  have hy : 0 ≤ γh⁻¹ * t := mul_nonneg (inv_pos.mpr hh).le ht
  unfold Fobj SHb
  rw [P.c_cinv hy]
  have e1 : γh⁻¹ * t / γh⁻¹ = t := by field_simp
  have e2 : budgetH γh⁻¹ γl⁻¹ t t = γh⁻¹ * t := by unfold budgetH; ring
  have e3 : (γl⁻¹ - γh⁻¹) * t = (γh - γl) / γl * (γh⁻¹ * t) := by field_simp
  rw [e1, e2, e3]
  unfold DMPrefs.surplus g
  rw [P.c_cinv hy]

/-- Nosal and Rocheteau (2011), p. 193 (money is valued): every solution of (7.60) has `z > 0`
(the Inada condition makes a little money worth holding). -/
theorem pos_z_of_isMaxOn (hl : 0 < γl) (hlh : γl < γh) (hσ : 0 < σ) {ih : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) p) :
    0 < p.1 := by
  have hh : 0 < γh := hl.trans hlh
  obtain ⟨hz0, hq0, hcq⟩ := (mem_dom760_iff hh).mp hp
  rcases hz0.lt_or_eq with h | h
  · exact h
  exfalso
  have hq : p.2 = 0 := by
    rw [← h, mul_zero] at hcq
    by_contra hne
    have := P.c_pos (lt_of_le_of_ne hq0 (Ne.symm hne))
    linarith
  have hval : obj760 P α σ γl γh ih p.1 p.2 = 0 := by
    rw [← h, hq]; unfold obj760; rw [Fobj_zero]; ring
  set K0 := (ih * γh + σ * (1 - α) * ((γh - γl) / γl)) / σ with hK0
  have hev := (tS_demandShape (P := P)).inada.eventually_gt_atTop K0
  obtain ⟨y, hy1, hy2⟩ := (hev.and (Ioo_mem_nhdsGT (zbar_pos P))).exists
  have hy0 : 0 < y := hy2.1
  have ht : 0 ≤ γh * y := by positivity
  have hyy : γh⁻¹ * (γh * y) = y := by field_simp
  have hdom : (γh * y, P.cinv (γh⁻¹ * (γh * y))) ∈ dom760 P γh :=
    (mem_dom760_iff hh).mpr ⟨ht, P.cinv_nonneg _, by
      dsimp only; rw [P.c_cinv (by rw [hyy]; exact hy0.le)]⟩
  have h1 := hmax hdom
  simp only [Set.mem_ofPred_eq] at h1
  rw [hval] at h1
  unfold obj760 at h1
  rw [Fobj_diag hl hh ht, hyy, ← tS_eq_g hy0.le hy2.2.le] at h1
  have h2 : K0 * y < tS P y := by
    have := (lt_div_iff₀ hy0).mp hy1
    linarith
  have h3 : σ * (K0 * y) = ih * γh * y + σ * (1 - α) * ((γh - γl) / γl) * y := by
    rw [hK0]; field_simp
  have h4 := mul_lt_mul_of_pos_left h2 hσ
  nlinarith

/-- Nosal and Rocheteau (2011), p. 193: a solution of (7.60) gives a `q_L` that maximises the
reduced screening objective `F` at money holdings `z`. -/
theorem isMaxOn_Fobj_of_isMaxOn (hσ : 0 < σ) {ih z qL : ℝ}
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL))
    (hz : 0 ≤ z) :
    IsMaxOn (Fobj P α γh⁻¹ γl⁻¹ z) (Set.Icc 0 (Qmax P γh⁻¹ z)) qL := by
  intro q hq
  have h := hmax (show (z, q) ∈ dom760 P γh from ⟨hz, hq⟩)
  simp only [Set.mem_ofPred_eq] at h ⊢
  unfold obj760 at h
  exact le_of_mul_le_mul_left (by linarith) hσ

/-- Nosal and Rocheteau (2011), p. 193: every solution of (7.60) has `q_L > 0`. -/
theorem pos_qL_of_isMaxOn (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) (hσ : 0 < σ) {ih z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL)) :
    0 < qL := by
  have hh : 0 < γh := hl.trans hlh
  have hz := pos_z_of_isMaxOn hl hlh hσ hp hmax
  exact pos_of_isMaxOn hS hα0 hα1 (inv_pos.mpr hh) (phi_lt hl hlh) hz hp.2
    (isMaxOn_Fobj_of_isMaxOn hσ hmax hz.le)

/-- Nosal and Rocheteau (2011), p. 193 ("Since it is costly to hold money, it is immediate that the
constraint `d_H ≤ m` must be binding"): for `ı̂ > 0`, at a solution of (7.60) the `H`-budget
`z/γ̲ − ((γ̄ − γ̲)/γ̲) c(q_L)` is at most `c(q*)`. -/
theorem budget_le_of_isMaxOn (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    (hσ : 0 ≤ σ) {ih : ℝ} (hih : 0 < ih) {z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL)) :
    z / γl - (γh - γl) / γl * P.c qL ≤ P.c P.qstar := by
  have hh : 0 < γh := hl.trans hlh
  obtain ⟨hz0, hq0, hcq⟩ := (mem_dom760_iff hh).mp hp
  dsimp only at hz0 hq0 hcq
  by_contra hgt
  push Not at hgt
  have hgt' : γl * P.c P.qstar + (γh - γl) * P.c qL < z := by
    rw [show z / γl - (γh - γl) / γl * P.c qL = (z - (γh - γl) * P.c qL) / γl by ring,
      lt_div_iff₀ hl] at hgt
    linarith
  have hqHz : qH760 P γl γh z qL = P.qstar := by
    rw [qH760_eq hl hh]; simp only [hgt'.le, ↓reduceIte]
  have hcq0 := P.c_nonneg hq0
  rcases hcq.lt_or_eq with hlt | heq
  · set z' := max (γl * P.c P.qstar + (γh - γl) * P.c qL) (γh * P.c qL) with hz'
    have hz'lt : z' < z := by
      refine max_lt hgt' ?_
      have := mul_lt_mul_of_pos_left hlt hh
      rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
    have hz'0 : 0 ≤ z' := le_trans (mul_nonneg hh.le hcq0) (le_max_right _ _)
    have hdom : (z', qL) ∈ dom760 P γh := (mem_dom760_iff hh).mpr ⟨hz'0, hq0, by
      dsimp only
      have := mul_le_mul_of_nonneg_left (le_max_right (γl * P.c P.qstar + (γh - γl) * P.c qL)
        (γh * P.c qL)) (inv_pos.mpr hh).le
      rwa [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at this⟩
    have hqHz' : qH760 P γl γh z' qL = P.qstar := by
      have hle : γl * P.c P.qstar + (γh - γl) * P.c qL ≤ z' := le_max_left _ _
      rw [qH760_eq hl hh]; simp only [hle, ↓reduceIte]
    have h1 := hmax hdom
    simp only [Set.mem_ofPred_eq] at h1
    unfold obj760 at h1
    rw [Fobj760_eq hl hh, Fobj760_eq hl hh, hqHz, hqHz'] at h1
    have := mul_lt_mul_of_pos_left hz'lt hih
    linarith
  · have hzq : z = γh * P.c qL := by rw [heq]; field_simp
    have hcs : P.c P.qstar < P.c qL := by
      have : z / γl - (γh - γl) / γl * P.c qL = P.c qL := by rw [hzq]; field_simp; ring
      linarith
    have hqs : P.qstar < qL := (P.c_strictMonoOn.lt_iff_lt (Set.mem_Ici.mpr P.qstar_pos.le)
      (Set.mem_Ici.mpr hq0)).mp hcs
    have hdom : (γh * P.c P.qstar, P.qstar) ∈ dom760 P γh := (mem_dom760_iff hh).mpr
      ⟨mul_nonneg hh.le (P.c_nonneg P.qstar_pos.le), P.qstar_pos.le, by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]⟩
    have hqH' : qH760 P γl γh (γh * P.c P.qstar) P.qstar = P.qstar := by
      rw [qH760_eq hl hh]
      simp only [show γl * P.c P.qstar + (γh - γl) * P.c P.qstar ≤ γh * P.c P.qstar by
        linarith, ↓reduceIte]
    have h1 := hmax hdom
    simp only [Set.mem_ofPred_eq] at h1
    unfold obj760 at h1
    rw [Fobj760_eq hl hh, Fobj760_eq hl hh, hqHz, hqH', obj740_eq, obj740_eq] at h1
    have hsL := P.surplus_lt_qstar hq0 hqs.ne'
    have hobj : objL P α γl γh qL < objL P α γl γh P.qstar := by
      unfold objL
      have h5 := mul_lt_mul_of_pos_left hsL hα0
      have h6 : (1 - α) * ((γh - γl) / γl) * P.c P.qstar ≤
          (1 - α) * ((γh - γl) / γl) * P.c qL :=
        mul_le_mul_of_nonneg_left hcs.le (mul_nonneg (by linarith)
          (div_nonneg (by linarith) hl.le))
      linarith
    have h7 := mul_le_mul_of_nonneg_left hobj.le hσ
    have h8 : ih * (γh * P.c P.qstar) < ih * z := by
      rw [hzq]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hcs hh) hih
    nlinarith

/-- Nosal and Rocheteau (2011), p. 191: if the `H`-budget `B` satisfies `0 ≤ B ≤ c(q*)`, then
`c(q(B)) = B` (the take-it-or-leave-it buyer spends all his balances). -/
theorem c_tq_eq {B : ℝ} (hB : 0 ≤ B) (hBs : B ≤ P.c P.qstar) : P.c (tq P B) = B := by
  rcases hBs.lt_or_eq with h | h
  · rw [tq_of_lt h, P.c_cinv hB]
  · rw [tq_of_le h.ge, h]

/-- Nosal and Rocheteau (2011), p. 193 ("the constraint `d_H ≤ m` must be binding"): for `ı̂ > 0`,
at a solution of (7.60) the `H`-state payment is all the buyer's money, `d_H = m` (in real
balances, `φ_t d_H = z`). -/
theorem dH_binds (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh) (hσ : 0 ≤ σ)
    {ih : ℝ} (hih : 0 < ih) {z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL)) :
    dHof P γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹) = z := by
  have hh : 0 < γh := hl.trans hlh
  have hb := budget_le_of_isMaxOn hα0 hα1 hl hlh hσ hih hp hmax
  rw [← budget760 hl hh] at hb
  have hB : 0 ≤ budgetH γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹) :=
    le_trans (mul_nonneg (inv_pos.mpr hh).le hp.1)
      (budgetH_ge (phi_lt hl hlh).le (c_div_mem (inv_pos.mpr hh) hp.1 hp.2).2)
  unfold dHof qHof
  rw [c_tq_eq hB hb]
  unfold budgetH
  field_simp
  ring

/-! ## The first-order condition (7.61) -/

/-- Nosal and Rocheteau (2011), p. 193 ("If the constraint `d_L ≤ m` does not bind, then the
second term on the right side is 0"): at a solution of (7.60) with `c(q_L) < z/γ̄`,
`ı̂/σ = ((1 − α)/γ̲)(u'(q_H)/c'(q_H) − 1)` and the second term of (7.61) vanishes (this is (7.59),
so `q_L = q̂_L`). -/
theorem foc_761_interior (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) (hσ : 0 < σ) {ih z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL))
    (hqQ : qL < Qmax P γh⁻¹ z) :
    ih / σ = (1 - α) / γl * (ratio P (qH760 P γl γh z qL) - 1) ∧
      α / γh * (ratio P qL - 1) -
        (1 - α) / γh * ratio P (qH760 P γl γh z qL) * ((γh - γl) / γl) = 0 := by
  have hh : 0 < γh := hl.trans hlh
  have hz := pos_z_of_isMaxOn hl hlh hσ hp hmax
  have hq0 := pos_qL_of_isMaxOn hS hα0 hα1 hl hlh hσ hp hmax
  have hB := budgetH_pos_of_mem (P := P) (inv_pos.mpr hh) (phi_lt hl hlh) hz hp.2
  have hqH : qH760 P γl γh z qL = qHof P γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹) := rfl
  have hmaxF := isMaxOn_Fobj_of_isMaxOn hσ hmax hz.le
  have hF := (hmaxF.isLocalMax (Icc_mem_nhds hq0 hqQ)).hasDerivAt_eq_zero
    (hasDerivAt_Fobj (α := α) hS hq0 hB)
  rw [Fderiv_eq hS hq0, kappa_eq hl hh] at hF
  have hbr := (mul_eq_zero.mp hF).resolve_left (hS.deriv_c_pos hq0).ne'
  have hb : HasDerivAt (fun t => budgetH γh⁻¹ γl⁻¹ t (P.c qL / γh⁻¹)) γl⁻¹ z := by
    have h := ((hasDerivAt_id z).const_mul γl⁻¹).sub_const ((γl⁻¹ - γh⁻¹) * (P.c qL / γh⁻¹))
    rw [mul_one] at h
    exact h
  have hT := (hasDerivAt_tS_ratio hS hB).comp z hb
  have hf : HasDerivAt (fun t => obj760 P α σ γl γh ih t qL)
      (-ih + σ * ((1 - α) * ((ratio P (qH760 P γl γh z qL) - 1) * γl⁻¹))) z := by
    have h := ((hasDerivAt_id z).const_mul (-ih)).add ((((hT.sub_const
      ((γl⁻¹ - γh⁻¹) * (P.c qL / γh⁻¹))).const_mul (1 - α)).add_const
        (α * P.surplus qL)).const_mul σ)
    convert h using 1
    · rfl
    · rw [mul_one]
      rfl
  have hcl : P.c qL < γh⁻¹ * z :=
    (P.lt_cinv_iff (mul_nonneg (inv_pos.mpr hh).le hz.le) hq0.le).mp hqQ
  have hzz : γh * P.c qL < z := by
    have := mul_lt_mul_of_pos_left hcl hh
    rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
  have hloc : IsLocalMax (fun t => obj760 P α σ γl γh ih t qL) z := by
    filter_upwards [Ioi_mem_nhds hzz] with t ht
    have hdom : (t, qL) ∈ dom760 P γh := (mem_dom760_iff hh).mpr
      ⟨by linarith [mul_nonneg hh.le (P.c_nonneg hq0.le), show γh * P.c qL < t from ht],
        hq0.le, by
        dsimp only
        have := mul_lt_mul_of_pos_left (show γh * P.c qL < t from ht) (inv_pos.mpr hh)
        rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at this
        exact this.le⟩
    exact hmax hdom
  have h0 := hloc.hasDerivAt_eq_zero hf
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff hσ.ne', div_eq_mul_inv]
    linear_combination -h0
  · rw [hqH]
    linear_combination (1 / γh) * hbr

/-- Nosal and Rocheteau (2011), p. 193, eq. (7.61): at every solution of (7.60) with `ı̂ > 0`,
`ı̂/σ = ((1 − α)/γ̲)(u'(q_H)/c'(q_H) − 1) + (α/γ̄)(u'(q_L)/c'(q_L) − 1)
− ((1 − α)/γ̄)(u'(q_H)/c'(q_H))(γ̄ − γ̲)/γ̲`, whether or not `d_L ≤ m` binds. -/
theorem foc_761 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    (hσ : 0 < σ) {ih z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL)) :
    ih / σ = (1 - α) / γl * (ratio P (qH760 P γl γh z qL) - 1) + α / γh * (ratio P qL - 1) -
      (1 - α) / γh * ratio P (qH760 P γl γh z qL) * ((γh - γl) / γl) := by
  have hh : 0 < γh := hl.trans hlh
  rcases hp.2.2.lt_or_eq with hqQ | hqQ
  · obtain ⟨h1, h2⟩ := foc_761_interior hS hα0 hα1 hl hlh hσ hp hmax hqQ
    linarith
  have hz := pos_z_of_isMaxOn hl hlh hσ hp hmax
  have hy : 0 < γh⁻¹ * z := mul_pos (inv_pos.mpr hh) hz
  have hqL : qL = P.cinv (γh⁻¹ * z) := hqQ
  have hEq : ∀ t, 0 ≤ t → obj760 P α σ γl γh ih t (P.cinv (γh⁻¹ * t)) =
      -ih * t + σ * ((1 - α) * (tS P (γh⁻¹ * t) - (γh - γl) / γl * (γh⁻¹ * t)) +
        α * g P (γh⁻¹ * t)) := fun t ht => by
    unfold obj760
    rw [Fobj_diag hl hh ht]
  have hlin : HasDerivAt (fun t => γh⁻¹ * t) γh⁻¹ z := by
    have h := (hasDerivAt_id z).const_mul γh⁻¹
    rw [mul_one] at h
    exact h
  have hT := (hasDerivAt_tS_ratio hS hy).comp z hlin
  have hG := ((hS.hasDerivAt_u_cinv hy).sub (hasDerivAt_id (γh⁻¹ * z))).comp z hlin
  have hHd : HasDerivAt (fun t => -ih * t + σ * ((1 - α) * (tS P (γh⁻¹ * t) -
      (γh - γl) / γl * (γh⁻¹ * t)) + α * g P (γh⁻¹ * t)))
      (-ih + σ * ((1 - α) * ((ratio P (tq P (γh⁻¹ * z)) - 1) * γh⁻¹ - (γh - γl) / γl * γh⁻¹) +
        α * ((deriv P.u (P.cinv (γh⁻¹ * z)) / deriv P.c (P.cinv (γh⁻¹ * z)) - 1) * γh⁻¹))) z := by
    have h := ((hasDerivAt_id z).const_mul (-ih)).add ((((hT.sub
      (hlin.const_mul ((γh - γl) / γl))).const_mul (1 - α)).add (hG.const_mul α)).const_mul σ)
    convert h using 1
    · rfl
    · ring
  have hloc : IsLocalMax (fun t => -ih * t + σ * ((1 - α) * (tS P (γh⁻¹ * t) -
      (γh - γl) / γl * (γh⁻¹ * t)) + α * g P (γh⁻¹ * t))) z := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    have hdom : (t, P.cinv (γh⁻¹ * t)) ∈ dom760 P γh := (mem_dom760_iff hh).mpr
      ⟨le_of_lt ht, P.cinv_nonneg _, by
        dsimp only; rw [P.c_cinv (mul_nonneg (inv_pos.mpr hh).le (le_of_lt ht))]⟩
    have h1 : obj760 P α σ γl γh ih t (P.cinv (γh⁻¹ * t)) ≤ obj760 P α σ γl γh ih z qL :=
      hmax hdom
    rw [hEq t (le_of_lt ht), hqL, hEq z hz.le] at h1
    exact h1
  have h0 := hloc.hasDerivAt_eq_zero hHd
  have hqH : qH760 P γl γh z qL = tq P (γh⁻¹ * z) := by
    unfold qH760 qHof
    rw [hqL, P.c_cinv hy.le, mul_div_cancel_left₀ z (inv_ne_zero hh.ne')]
    unfold budgetH
    congr 1
    ring
  have hrL : ratio P qL = deriv P.u (P.cinv (γh⁻¹ * z)) / deriv P.c (P.cinv (γh⁻¹ * z)) := by
    rw [hqL]; rfl
  have key : ∀ rH rL : ℝ, (1 - α) / γl * (rH - 1) + α / γh * (rL - 1) -
      (1 - α) / γh * rH * ((γh - γl) / γl) =
      (1 - α) * ((rH - 1) * γh⁻¹ - (γh - γl) / γl * γh⁻¹) + α * ((rL - 1) * γh⁻¹) := by
    intro rH rL
    field_simp
    ring
  rw [hqH, hrL, key, div_eq_iff hσ.ne']
  linear_combination -h0

/-! ## Limits as `ı̂ → 0` -/

/-- Nosal and Rocheteau (2011), p. 193 ("As `ı̂` tends to 0, then `q_H` approaches `q*` and `q_L`
approaches `q̃_L < q*`"): for any choice of solutions of (7.60) at each `ı̂ > 0`, `q_L → q̃_L` (the
(7.41) quantity, `< q*`) and `q_H → q*` as `ı̂ → 0⁺`. -/
theorem tendsto_ihat_zero (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) (hσ : 0 < σ) (sel : ℝ → ℝ × ℝ)
    (hsel : ∀ ih, 0 < ih → sel ih ∈ dom760 P γh ∧
      IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (sel ih)) :
    Tendsto (fun ih => (sel ih).2) (𝓝[>] 0) (𝓝 (qL740 P α γl γh)) ∧
      Tendsto (fun ih => qH760 P γl γh (sel ih).1 (sel ih).2) (𝓝[>] 0) (𝓝 P.qstar) := by
  have hh : 0 < γh := hl.trans hlh
  set z1 := γl * P.c P.qstar + (γh - γl) * P.c (qL740 P α γl γh) with hz1
  obtain ⟨hd1, _, hv1⟩ := Fobj_at_case1 hS hα0 hα1 hl hlh (le_refl z1)
  have hz10 : 0 ≤ z1 := hd1.1
  have key : ∀ ih, 0 < ih → (1 - α) * P.surplus P.qstar + objL P α γl γh (qL740 P α γl γh) -
      ((1 - α) * P.surplus (qH760 P γl γh (sel ih).1 (sel ih).2) + objL P α γl γh (sel ih).2) ≤
        ih * z1 / σ := by
    intro ih hih
    obtain ⟨hd, hmax⟩ := hsel ih hih
    have h1 : obj760 P α σ γl γh ih z1 (qL740 P α γl γh) ≤
        obj760 P α σ γl γh ih (sel ih).1 (sel ih).2 := hmax hd1
    unfold obj760 at h1
    rw [hv1, Fobj760_eq hl hh, obj740_eq] at h1
    have h2 := mul_nonneg hih.le hd.1
    rw [le_div_iff₀ hσ]
    nlinarith
  have hsmall : ∀ ε, 0 < ε → ∀ᶠ ih in 𝓝[>] (0 : ℝ), 0 < ih ∧ ih * z1 / σ < ε := by
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε * σ / (z1 + 1) by positivity)] with ih hih
    refine ⟨hih.1, ?_⟩
    rw [div_lt_iff₀ hσ]
    have h2 : ih * (z1 + 1) < ε * σ := (lt_div_iff₀ (by linarith)).mp hih.2
    nlinarith [mul_nonneg hih.1.le hz10]
  have hq0 := (ratio_qL740 hS hα0 hα1 hl hlh).2.1
  have hmaxL := isMaxOn_objL hS hα0 hα1 hl hlh
  constructor
  · refine tendsto_of_value (objL_strictConcaveOn (P := P) hα0 hα1.le hl hlh.le) hq0.le hmaxL ?_
      (fun ε hε => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ih (hih : 0 < ih)
      exact (hsel ih hih).1.2.1
    · filter_upwards [hsmall ε hε] with ih hih
      have h1 := key ih hih.1
      have h2 := P.qstar_isMaxOn (Set.mem_Ici.mpr (tq_nonneg (P := P)
        (budgetH γh⁻¹ γl⁻¹ (sel ih).1 (P.c (sel ih).2 / γh⁻¹))))
      simp only [Set.mem_ofPred_eq] at h2
      have h3 : (1 - α) * P.surplus (qH760 P γl γh (sel ih).1 (sel ih).2) ≤
          (1 - α) * P.surplus P.qstar := mul_le_mul_of_nonneg_left h2 (by linarith)
      linarith [hih.2]
  · refine tendsto_of_value P.surplus_strictConcaveOn P.qstar_pos.le P.qstar_isMaxOn
      (Eventually.of_forall (fun ih => tq_nonneg (P := P) _)) (fun ε hε => ?_)
    filter_upwards [hsmall ((1 - α) * ε) (mul_pos (by linarith) hε)] with ih hih
    have h1 := key ih hih.1
    have h2 := hmaxL (Set.mem_Ici.mpr (hsel ih hih.1).1.2.1)
    simp only [Set.mem_ofPred_eq] at h2
    have h3 : (1 - α) * (P.surplus P.qstar - P.surplus (qH760 P γl γh (sel ih).1 (sel ih).2)) <
        (1 - α) * ε := by linarith [hih.2]
    have := lt_of_mul_lt_mul_left h3 (by linarith)
    linarith

/-- Nosal and Rocheteau (2011), p. 193 (omitted in the book): a choice of solutions of (7.60) for
every `ı̂ > 0` exists, so `tendsto_ihat_zero` is not vacuous. -/
theorem exists_selection (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    (hσ : 0 ≤ σ) : ∃ sel : ℝ → ℝ × ℝ, ∀ ih, 0 < ih → sel ih ∈ dom760 P γh ∧
      IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (sel ih) := by
  have h : ∀ ih : ℝ, ∃ p : ℝ × ℝ, 0 < ih → p ∈ dom760 P γh ∧
      IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) p := by
    intro ih
    by_cases hih : 0 < ih
    · obtain ⟨p, hp, hmax⟩ := exists_isMaxOn_760 hα0 hα1 hl hlh hσ hih
      exact ⟨p, fun _ => ⟨hp, hmax⟩⟩
    · exact ⟨0, fun h => absurd h hih⟩
  choose sel hsel using h
  exact ⟨sel, hsel⟩

/-! ## The sign of the inflation–output correlation -/

/-- Nosal and Rocheteau (2011), pp. 186–187: with informed sellers, at every solution of (7.60)
(`ı̂ > 0`) output and payment are lower in the high-inflation state: `q_L ≤ q_H` and
`d_L ≤ d_H = m`. This is the opposite sign to Section 7.2 (informed buyers), where `q_H < q_L`. -/
theorem output_velocity_order (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    (hσ : 0 < σ) {ih : ℝ} (hih : 0 < ih) {z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL)) :
    qL ≤ qH760 P γl γh z qL ∧ P.c qL / γh⁻¹ ≤ dHof P γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹) := by
  have hh : 0 < γh := hl.trans hlh
  have hmaxF := isMaxOn_Fobj_of_isMaxOn hσ hmax hp.1
  have hqs := le_qstar_of_isMaxOn hα0 hα1 (inv_pos.mpr hh) (phi_lt hl hlh) hp.1 hp.2 hmaxF
  refine ⟨le_qHof (inv_pos.mpr hh) (phi_lt hl hlh) hp.1 hp.2 hqs, ?_⟩
  rw [dH_binds hα0 hα1 hl hlh hσ.le hih hp hmax]
  exact (c_div_mem (inv_pos.mpr hh) hp.1 hp.2).2

/-- Nosal and Rocheteau (2011), p. 187 and p. 193: in the limit `ı̂ → 0` the high-inflation
quantity is strictly below the low-inflation one, `q̃_L < q*`, so the negative correlation between
inflation and output is strict (when `γ̲ < γ̄`). -/
theorem limit_qL_lt_qH (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) : qL740 P α γl γh < P.qstar :=
  (ratio_qL740 hS hα0 hα1 hl hlh).2.2

/-! ## Instances: `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), p. 187, (7.41) with `u = 2√q`, `c = q`, `α = 1/2`, `γ̲ = 1`,
`γ̄ = 2`: `q_L = 1/4` (and `q_H = q* = 1`). -/
theorem sqrtLinear_qL740 : qL740 Examples.sqrtLinear (1 / 2) 1 2 = 1 / 4 := by
  unfold qL740
  rw [sqrtLinear_qtilde (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 187 and p. 193, at `ı̂ = 0` with `u = 2√q`, `c = q`, `α = 1/2`,
`γ̲ = 1`, `γ̄ = 2`, `σ = 1`: `(z, q_L)` solves (7.60) iff `q_L = 1/4` and `z ≥ 5/4`. -/
theorem sqrtLinear_ihat_zero {z qL : ℝ} (hp : (z, qL) ∈ dom760 Examples.sqrtLinear 2) :
    IsMaxOn (fun p : ℝ × ℝ => obj760 Examples.sqrtLinear (1 / 2) 1 1 2 0 p.1 p.2)
      (dom760 Examples.sqrtLinear 2) (z, qL) ↔ qL = 1 / 4 ∧ 5 / 4 ≤ z := by
  rw [isMaxOn_ihat_zero_iff Examples.sqrtLinear_smooth (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hp, sqrtLinear_qL740, Examples.sqrtLinear_qstar]
  change qL = 1 / 4 ∧ 1 * 1 + (2 - 1) * (1 / 4 : ℝ) ≤ z ↔ qL = 1 / 4 ∧ 5 / 4 ≤ z
  norm_num

/-- Nosal and Rocheteau (2011), p. 193, the limits with `u = 2√q`, `c = q`, `α = 1/2`, `γ̲ = 1`,
`γ̄ = 2`, `σ = 1`: solutions of (7.60) exist for every `ı̂ > 0`, and along any choice of them
`q_L → 1/4` and `q_H → 1` as `ı̂ → 0⁺`. -/
theorem sqrtLinear_tendsto : ∃ sel : ℝ → ℝ × ℝ,
    (∀ ih, 0 < ih → sel ih ∈ dom760 Examples.sqrtLinear 2 ∧
      IsMaxOn (fun p : ℝ × ℝ => obj760 Examples.sqrtLinear (1 / 2) 1 1 2 ih p.1 p.2)
        (dom760 Examples.sqrtLinear 2) (sel ih)) ∧
      Tendsto (fun ih => (sel ih).2) (𝓝[>] 0) (𝓝 (1 / 4)) ∧
      Tendsto (fun ih => qH760 Examples.sqrtLinear 1 2 (sel ih).1 (sel ih).2) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨sel, hsel⟩ := exists_selection (P := Examples.sqrtLinear) (α := 1 / 2) (σ := 1)
    (γl := 1) (γh := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := tendsto_ihat_zero Examples.sqrtLinear_smooth (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) sel hsel
  rw [sqrtLinear_qL740, Examples.sqrtLinear_qstar] at h
  exact ⟨sel, hsel, h⟩

end NosalRocheteau.InformationInflation.ScreeningEquilibrium

set_option linter.style.longLine false
#print axioms NosalRocheteau.InformationInflation.Uninformed.Rbar
#print axioms NosalRocheteau.InformationInflation.Uninformed.ihat
#print axioms NosalRocheteau.InformationInflation.Uninformed.iU
#print axioms NosalRocheteau.InformationInflation.Uninformed.Rbar_pos
#print axioms NosalRocheteau.InformationInflation.Uninformed.Rbar_mem_Ioo
#print axioms NosalRocheteau.InformationInflation.Uninformed.iU_mul_Rbar
#print axioms NosalRocheteau.InformationInflation.Uninformed.iU_pos_iff
#print axioms NosalRocheteau.InformationInflation.Uninformed.iU_eq_zero_iff
#print axioms NosalRocheteau.InformationInflation.Uninformed.ihat_eq_zero_iff
#print axioms NosalRocheteau.InformationInflation.Uninformed.friedman_rule_existsUnique
#print axioms NosalRocheteau.InformationInflation.Uninformed.obj73
#print axioms NosalRocheteau.InformationInflation.Uninformed.obj73_eq
#print axioms NosalRocheteau.InformationInflation.Uninformed.obj73_isMaxOn_iff
#print axioms NosalRocheteau.InformationInflation.Uninformed.demandObj_c_eq
#print axioms NosalRocheteau.InformationInflation.Uninformed.uninformed_existsUnique
#print axioms NosalRocheteau.InformationInflation.Uninformed.uninformed_q_eq
#print axioms NosalRocheteau.InformationInflation.Uninformed.uninformed_foc
#print axioms NosalRocheteau.InformationInflation.Uninformed.uninformed_q_eq_qstar_iff
#print axioms NosalRocheteau.InformationInflation.Uninformed.sqrtLinear_uninformed_q
#print axioms NosalRocheteau.InformationInflation.Uninformed.qHm
#print axioms NosalRocheteau.InformationInflation.Uninformed.qLm
#print axioms NosalRocheteau.InformationInflation.Uninformed.qL_le_qH
#print axioms NosalRocheteau.InformationInflation.Uninformed.Sinf
#print axioms NosalRocheteau.InformationInflation.Uninformed.obj75
#print axioms NosalRocheteau.InformationInflation.Uninformed.obj75_eq
#print axioms NosalRocheteau.InformationInflation.Uninformed.obj75_isMaxOn_iff
#print axioms NosalRocheteau.InformationInflation.Uninformed.ratio_qstar
#print axioms NosalRocheteau.InformationInflation.Uninformed.hasDerivAt_tS_of_pos
#print axioms NosalRocheteau.InformationInflation.Uninformed.strictConcaveOn_comp_div
#print axioms NosalRocheteau.InformationInflation.Uninformed.concaveOn_comp_div
#print axioms NosalRocheteau.InformationInflation.Uninformed.Sinf_demandShape
#print axioms NosalRocheteau.InformationInflation.Uninformed.foc76
#print axioms NosalRocheteau.InformationInflation.Uninformed.hasDerivAt_Sinf
#print axioms NosalRocheteau.InformationInflation.Uninformed.Sinf_demandSmooth
#print axioms NosalRocheteau.InformationInflation.Uninformed.informed_existsUnique
#print axioms NosalRocheteau.InformationInflation.Uninformed.informed_isMaxOn_iff_foc
#print axioms NosalRocheteau.InformationInflation.Uninformed.foc76_unique
#print axioms NosalRocheteau.InformationInflation.Uninformed.foc76_existsUnique
#print axioms NosalRocheteau.InformationInflation.Uninformed.informed_friedman_rule
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.lhs717
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.lhs717_zero
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.lhs717_eq
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.lhs717_strictMonoOn
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.lhs717_continuousOn
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.surplus_le_lhs717
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.hinv
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.hinv_spec
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.hinv_lhs717
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.eq_hinv
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qHof
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.surplus_mem_range
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qHof_spec
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.lhs717_qHof
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qHof_nonneg
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qHof_le
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qHof_mem_Ioo
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qHof_unique
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qHof_le_of_root
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qHof_one
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qL
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.dL
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.UL
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.Accept
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qL_eq_min
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qL_mem
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qL_pos
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.dL_eq_min
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.dL_le_m
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.offerL_isMaxOn
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.offerL_unique
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.UL_eq
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.UL_nonneg
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.UL_pos
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qH
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.dH
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.HSet
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.ratio_le_one
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qH_717
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.dH_eq
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.ic_binds
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.pc_binds
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qH_mem
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.dH_le_dL
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.offerH_mem
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.UH_eq_of_ic_binds
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.payoff_strictAnti_of_ic_binds
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.UH_eq_719
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.offerH_isMaxOn
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.offerH_unique
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.offerH_binds
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.completeInfo_violates_ic
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.relaxed_violates_pc
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qH_mem_Ioo
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qH_unique_root
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qH_le_of_root
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.c_qH_lt
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.dH_lt_dL
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qH720
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.sqrtLinear_qL
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.sqrtLinear_qHof
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.sqrtLinear_qH
#print axioms NosalRocheteau.InformationInflation.SeparatingOffer.qH720_one
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.mk
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.P
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.φL
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.φH
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.m
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.prior
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.φL_pos
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.φL_lt_φH
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.m_nonneg
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.prior_pos
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.prior_lt_one
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.val
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.val_false
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.val_true
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.φH_pos
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.offers
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.zero_mem_offers
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.postVal
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.postVal_eq
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.postVal_zero
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.postVal_one
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.φL_le_postVal
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.postVal_le_φH
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.postVal_lt_φH
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.sellerGain
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.acceptSet
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.SellerRational
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.acceptSet_sellerRational
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.subset_acceptSet
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.sellerGain_pos_of_c_lt
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.sellerGain_le
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.buyerPayoff
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.buyerPayoff_of_mem
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.buyerPayoff_of_notMem
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.buyerPayoff_zero
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.Profile
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.Profile.mk
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.Profile.offerL
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.Profile.offerH
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.Profile.acc
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.Profile.bel
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.mk
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.offerL_mem
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.offerH_mem
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.bel_nonneg
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.bel_le_one
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.seller
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.optL
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.optH
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.bayes_pool
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.bayes_sepL
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.bayes_sepH
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.UL
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.UH
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.BreaksIC
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.SatisfiesIC
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.ic_gap
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.satisfiesIC_of_UL_le_UH
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.UL_nonneg
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.UH_nonneg
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.mem_acc_of_c_lt
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.c_le_of_mem_acc
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.exists_offer_strict
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.UL_pos
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.UH_pos
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.offerL_mem_acc
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.IsPBE.offerH_mem_acc
#print axioms NosalRocheteau.InformationInflation.SignallingGame.SigGame.sqrtGame
#print axioms NosalRocheteau.InformationInflation.NoPooling.exists_u_close_below
#print axioms NosalRocheteau.InformationInflation.NoPooling.pooling_pos
#print axioms NosalRocheteau.InformationInflation.NoPooling.pooling_c_lt
#print axioms NosalRocheteau.InformationInflation.NoPooling.pooling_breaksIC
#print axioms NosalRocheteau.InformationInflation.NoPooling.not_isPBE_of_offerL_zero
#print axioms NosalRocheteau.InformationInflation.NoPooling.no_pooling_of_m_pos
#print axioms NosalRocheteau.InformationInflation.NoPooling.eq_zero_of_mem_acc
#print axioms NosalRocheteau.InformationInflation.NoPooling.zeroMoney_payoffs
#print axioms NosalRocheteau.InformationInflation.NoPooling.zeroMoney_satisfiesIC
#print axioms NosalRocheteau.InformationInflation.NoPooling.zeroPooling
#print axioms NosalRocheteau.InformationInflation.NoPooling.zeroMoney_pooling_isPBE
#print axioms NosalRocheteau.InformationInflation.NoPooling.pooling_survives_of_m_zero
#print axioms NosalRocheteau.InformationInflation.NoPooling.sqrtGameNoMoney
#print axioms NosalRocheteau.InformationInflation.NoPooling.sqrtGameNoMoney_pooling
#print axioms NosalRocheteau.InformationInflation.NoPooling.ciL
#print axioms NosalRocheteau.InformationInflation.NoPooling.le_ciL
#print axioms NosalRocheteau.InformationInflation.NoPooling.ciL_nonneg
#print axioms NosalRocheteau.InformationInflation.NoPooling.ciL_le_UL
#print axioms NosalRocheteau.InformationInflation.NoPooling.UL_le_ciL_of_separating
#print axioms NosalRocheteau.InformationInflation.NoPooling.UL_eq_ciL_of_separating
#print axioms NosalRocheteau.InformationInflation.NoPooling.offerL_eq_of_separating
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.offerLci
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.c_offerLci
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.offerLci_mem
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.payoffL_offerLci
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.hFeasible
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.hPayoff
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.IsHSolution
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.offerLci_mem_hFeasible
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.zero_mem_hFeasible
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.mem_hFeasible_of_c_le
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.hPayoff_nonneg
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.hPayoff_pos
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.sepBel
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.sepProfile
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.sepBel_zero_or_one
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.mem_hFeasible_of_accepted
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.sepProfile_isPBE
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.sepProfile_payoffs
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.sepProfile_satisfiesIC
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.separating_UH_le
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.outcome_of_satisfiesIC
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.offers_unique_of_satisfiesIC
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.offerHsep
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.hFeasible_eq
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.offerHsep_isHSolution
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.offerHsep_unique
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.offerHsep_ne
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.separating_isPBE_satisfiesIC
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.unique_IC_offers
#print axioms NosalRocheteau.InformationInflation.SeparatingPBE.sqrtGame_separating
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.deriv_sub_eq
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.one_le_ratio
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.deriv_sub_nonneg
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.deriv_sub_pos
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.deriv_sub_qstar
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.tendsto_ratio
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.hasDerivAt_SL
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.hasDerivAt_lhs717
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.deriv_lhs717_pos
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.hinv_monotoneOn
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.hinv_image
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.hinv_continuousAt
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.hasDerivAt_hinv
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.surplus_lt_lhs717
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.surplus_mem_Ioo
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.hasDerivAt_qHof
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.dqH_nonneg
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.qHof_zero
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.qHof_strictMonoOn
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.qHof_continuousOn
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.Rfun
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.Rfun_eq_ratio
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.Rfun_nonneg
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.Rfun_pos
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.Rfun_lt_one
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.Rfun_antitoneOn
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.SL_strictMonoOn
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.SH_strictMonoOn
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.hasDerivAt_SH
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.printed_725_false
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.sqrtLinear_printed_725_false
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.SH_deriv_le
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.SH_deriv_lt_iff
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.SH_concaveOn
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj727
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.dobj727
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.rhs728
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.k_lt_one
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.hasDerivAt_obj727
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.bracket_eq
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.rhs728_eq
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.dobj727_eq
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.dobj727_eq_zero_iff
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.rhs728_ge
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.tendsto_rhs728
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.rhs728_qstar
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.rhs728_pos
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.rhs728_strictAntiOn
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj727_strictConcaveOn
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj727_isMaxOn_of_root
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.exists_root728
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.rhs728_existsUnique
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj727_isMaxOn_iff
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj727_existsUnique
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj727_isMaxOn_zero_iff
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.qLeq
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.qLeq_spec
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.qLeq_of_nonpos
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.qLeq_isMaxOn
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj723
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj721
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj721_eq
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj721_isMaxOn_iff
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj174
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj721_eq_obj174_add
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.printed_174_ne
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.sqrtLinear_printed_174_ne
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.tq_c
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj723_eq_obj727
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj723_lt_of_gt
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.obj723_isMaxOn_iff
#print axioms NosalRocheteau.InformationInflation.SignallingEquilibrium.phi_eq
#print axioms NosalRocheteau.InformationInflation.TradeOff.phillips_velocity
#print axioms NosalRocheteau.InformationInflation.TradeOff.linear_prices
#print axioms NosalRocheteau.InformationInflation.TradeOff.sqrtLinear_prices
#print axioms NosalRocheteau.InformationInflation.TradeOff.Gam
#print axioms NosalRocheteau.InformationInflation.TradeOff.GammaA
#print axioms NosalRocheteau.InformationInflation.TradeOff.Gam_affine
#print axioms NosalRocheteau.InformationInflation.TradeOff.hasDerivAt_Gam_alpha
#print axioms NosalRocheteau.InformationInflation.TradeOff.Gam_strictMonoOn
#print axioms NosalRocheteau.InformationInflation.TradeOff.GammaA_eq
#print axioms NosalRocheteau.InformationInflation.TradeOff.GammaA_bound
#print axioms NosalRocheteau.InformationInflation.TradeOff.GammaA_pos
#print axioms NosalRocheteau.InformationInflation.TradeOff.tendsto_GammaA
#print axioms NosalRocheteau.InformationInflation.TradeOff.qL_lt_of_GammaA_pos
#print axioms NosalRocheteau.InformationInflation.TradeOff.ihat_strictMono
#print axioms NosalRocheteau.InformationInflation.TradeOff.qL_strictAnti_alpha
#print axioms NosalRocheteau.InformationInflation.TradeOff.tendsto_qstar_of_ratio
#print axioms NosalRocheteau.InformationInflation.TradeOff.ratio_sub_one_le
#print axioms NosalRocheteau.InformationInflation.TradeOff.tendsto_qLeq
#print axioms NosalRocheteau.InformationInflation.TradeOff.friedman_rule_gamma
#print axioms NosalRocheteau.InformationInflation.TradeOff.qLeq_friedman
#print axioms NosalRocheteau.InformationInflation.TradeOff.qH_730
#print axioms NosalRocheteau.InformationInflation.TradeOff.qH_730_smallest
#print axioms NosalRocheteau.InformationInflation.TradeOff.efficient_iff_731
#print axioms NosalRocheteau.InformationInflation.TradeOff.hasDerivWithinAt_update
#print axioms NosalRocheteau.InformationInflation.TradeOff.ihat_beta
#print axioms NosalRocheteau.InformationInflation.TradeOff.qLa
#print axioms NosalRocheteau.InformationInflation.TradeOff.qHa
#print axioms NosalRocheteau.InformationInflation.TradeOff.qHt
#print axioms NosalRocheteau.InformationInflation.TradeOff.Ya
#print axioms NosalRocheteau.InformationInflation.TradeOff.Wa
#print axioms NosalRocheteau.InformationInflation.TradeOff.qLa_spec
#print axioms NosalRocheteau.InformationInflation.TradeOff.qHt_lt_qstar
#print axioms NosalRocheteau.InformationInflation.TradeOff.ratio_qLa_le
#print axioms NosalRocheteau.InformationInflation.TradeOff.tendsto_qLa
#print axioms NosalRocheteau.InformationInflation.TradeOff.tendsto_qHa
#print axioms NosalRocheteau.InformationInflation.TradeOff.surplus_gap_le
#print axioms NosalRocheteau.InformationInflation.TradeOff.tendsto_slope_SL
#print axioms NosalRocheteau.InformationInflation.TradeOff.surplus_qLa_isLittleO
#print axioms NosalRocheteau.InformationInflation.TradeOff.tendsto_slope_qHa
#print axioms NosalRocheteau.InformationInflation.TradeOff.tendsto_slope_SH
#print axioms NosalRocheteau.InformationInflation.TradeOff.tendsto_slope_Y
#print axioms NosalRocheteau.InformationInflation.TradeOff.tendsto_slope_W
#print axioms NosalRocheteau.InformationInflation.TradeOff.hasDerivWithinAt_Y_W
#print axioms NosalRocheteau.InformationInflation.TradeOff.alpha_zero_q_eq_qstar
#print axioms NosalRocheteau.InformationInflation.TradeOff.discontinuity_at_zero
#print axioms NosalRocheteau.InformationInflation.TradeOff.sqrtLinear_slope_Y_pos
#print axioms NosalRocheteau.InformationInflation.Screening.Menu
#print axioms NosalRocheteau.InformationInflation.Screening.Menu.mk
#print axioms NosalRocheteau.InformationInflation.Screening.Menu.qL
#print axioms NosalRocheteau.InformationInflation.Screening.Menu.dL
#print axioms NosalRocheteau.InformationInflation.Screening.Menu.qH
#print axioms NosalRocheteau.InformationInflation.Screening.Menu.dH
#print axioms NosalRocheteau.InformationInflation.Screening.buyerObj
#print axioms NosalRocheteau.InformationInflation.Screening.Feasible
#print axioms NosalRocheteau.InformationInflation.Screening.Feasible.mk
#print axioms NosalRocheteau.InformationInflation.Screening.Feasible.qL_nonneg
#print axioms NosalRocheteau.InformationInflation.Screening.Feasible.qH_nonneg
#print axioms NosalRocheteau.InformationInflation.Screening.Feasible.dL_nonneg
#print axioms NosalRocheteau.InformationInflation.Screening.Feasible.dL_le
#print axioms NosalRocheteau.InformationInflation.Screening.Feasible.dH_nonneg
#print axioms NosalRocheteau.InformationInflation.Screening.Feasible.dH_le
#print axioms NosalRocheteau.InformationInflation.Screening.Feasible.ir_L
#print axioms NosalRocheteau.InformationInflation.Screening.Feasible.ir_H
#print axioms NosalRocheteau.InformationInflation.Screening.Feasible.ic_L
#print axioms NosalRocheteau.InformationInflation.Screening.Feasible.ic_H
#print axioms NosalRocheteau.InformationInflation.Screening.IsOptimal
#print axioms NosalRocheteau.InformationInflation.Screening.buyerObj_eq_732
#print axioms NosalRocheteau.InformationInflation.Screening.exists_gt_c_lt
#print axioms NosalRocheteau.InformationInflation.Screening.not_ir_H_lt_and_ic_H_lt
#print axioms NosalRocheteau.InformationInflation.Screening.not_ir_L_lt_and_ic_L_lt
#print axioms NosalRocheteau.InformationInflation.Screening.ic_H_eq
#print axioms NosalRocheteau.InformationInflation.Screening.pooled_cut_payment
#print axioms NosalRocheteau.InformationInflation.Screening.ir_L_eq
#print axioms NosalRocheteau.InformationInflation.Screening.binding_747_748
#print axioms NosalRocheteau.InformationInflation.Screening.rent_739
#print axioms NosalRocheteau.InformationInflation.Screening.rent_pos_iff
#print axioms NosalRocheteau.InformationInflation.Screening.ineq_749
#print axioms NosalRocheteau.InformationInflation.Screening.dL_le_dH
#print axioms NosalRocheteau.InformationInflation.Screening.qL_le_qH
#print axioms NosalRocheteau.InformationInflation.Screening.pooling_or_separating
#print axioms NosalRocheteau.InformationInflation.Screening.feasible_of_binding
#print axioms NosalRocheteau.InformationInflation.Screening.ic_L_iff_of_binding
#print axioms NosalRocheteau.InformationInflation.Screening.substitute_750
#print axioms NosalRocheteau.InformationInflation.Screening.lower_q_lowers_buyerObj
#print axioms NosalRocheteau.InformationInflation.Screening.lower_q_raises_seller
#print axioms NosalRocheteau.InformationInflation.Screening.printed_deviation_fails
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.concave_le_tangent
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.exists_left_gt_of_deriv_neg
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.exists_right_gt_of_deriv_pos
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.tendsto_ratio
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.ratio_qstar
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.deriv_u_eq_ratio_mul
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.tS_monotoneOn
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.hasDerivAt_tS_ratio
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.budgetH
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.qHof
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.dHof
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.SHb
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.budgetH_ge
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.budgetH_c_div
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.SHb_attained
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.le_SHb
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.SHb_unique
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.SHb_eq_752
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.SHb_eq_753
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.qHof_antitoneOn
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.SHb_strictAntiOn
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.SHb_concaveOn
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.hasDerivAt_SHb
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.hasDerivAt_SHb_752
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.hasDerivAt_SHb_753
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.Fobj
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.Qmax
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.menuOf
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.Fderiv
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.mem_Icc_Qmax_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.c_div_mem
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.Qmax_pos
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.c_Qmax_div
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.tq_c_of_le
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.Fobj_continuousOn
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.exists_isMaxOn_Fobj
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.Fobj_strictConcaveOn
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.Fobj_lt_qstar
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.menuOf_feasible
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.buyerObj_le_Fobj
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.isOptimal_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.exists_isOptimal
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.hasDerivAt_Fobj
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.Fderiv_eq
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.budgetH_pos_of_mem
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.ratio_pos
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.pos_of_isMaxOn
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.foc_757
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.isMaxOn_of_foc
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.isMaxOn_unique
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.Fderiv_Qmax
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.isMaxOn_Qmax_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.not_case3_of_qstar_le
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.case3_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.qtilde
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.qbar3
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.qtilde_mem
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.ratio_qtilde
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.eq_qtilde_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.case1_condition_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.case1
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.case1_converse
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.case2_759
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.root_759_unique
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.root_759_lt_qstar
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.case2_dL_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.ratio_quotient_759
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.never_case3
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.threshold_rate_pos
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.threshold_eq
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.case3_iff_threshold
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.threshold_exists_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.le_qHof
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.le_qstar_of_isMaxOn
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.qL_mono_m
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.qH_mono_m
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.rent_pos_of_isOptimal
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.sqrtLinear_qtilde
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.sqrtLinear_qtilde_num
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.sqrtLinear_qbar3_num
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.sqrtLinear_case1
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.sqrtLinear_case3_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningReduction.sqrtLinear_never_case3
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.tendsto_of_value
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.ihat
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.obj740
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.objL
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.qL740
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.obj760
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.dom760
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.qH760
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.ihat_eq_zero_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.kappa_eq
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.phi_lt
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.budget760
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.qH760_eq
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.obj760_eq
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.obj740_eq
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.obj732_eq_740
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.objL_strictConcaveOn
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.hasDerivAt_objL
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.ratio_qL740
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.eq_qL740_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.isMaxOn_objL
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.isMaxOn_740_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.isMaxOn_740_iff_eq
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.qL_lt_qstar_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.efficient_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.Fobj760_eq
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.mem_dom760_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.Fobj_le_Wstar
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.Fobj_at_case1
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.isMaxOn_ihat_zero_iff
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.not_isMaxOn_of_ihat_neg
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.Fobj_le_sstar
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.Fobj_zero
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.exists_isMaxOn_760
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.Fobj_diag
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.pos_z_of_isMaxOn
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.isMaxOn_Fobj_of_isMaxOn
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.pos_qL_of_isMaxOn
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.budget_le_of_isMaxOn
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.c_tq_eq
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.dH_binds
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.foc_761_interior
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.foc_761
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.tendsto_ihat_zero
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.exists_selection
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.output_velocity_order
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.limit_qL_lt_qH
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.sqrtLinear_qL740
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.sqrtLinear_ihat_zero
#print axioms NosalRocheteau.InformationInflation.ScreeningEquilibrium.sqrtLinear_tendsto
