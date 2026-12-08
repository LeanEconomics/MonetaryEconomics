/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.MoneyDemand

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
