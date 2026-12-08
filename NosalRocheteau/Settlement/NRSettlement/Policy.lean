/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRSettlement.Frictions

/-!
# Settlement and monetary policy

Nosal and Rocheteau (2011), Chapter 9 "Money, Negotiable Debt, and Settlement", Section 9.5
"Settlement and Monetary Policy", pp. 246–247 (no default risk, `ϱ = 1`).

The central bank buys `c_b ≤ δ(1 − α)b/2` of IOUs from early-leaving creditors with newly
created money and is repaid by the late-arriving debtors. The resale price becomes `rhoCB`
((9.20) with the central bank's funds added to the supply; `rhoCB_zero` recovers (9.20)). The
equilibrium is `PolicyEqm`. Results:
* inside the window `(δ − α)M ≤ c_b ≤ δ(1 − α)M` the efficient list (`ρ = 1`, `Δ = 0`, `b = 2M`,
  `q^m = q^b = q*`) is an equilibrium (`policy_efficient_isEqm`), every equilibrium has `ρ = 1`
  (`policy_rho_eq_one`), and under (H) the efficient list is the only one
  (`policyEqm_iff_of_window`); the money stock at the end of the period is again `M`
  (`endStock_eq_iff`);
* below the window, under (H), every equilibrium has `ρ < 1` and `q^b < q* < q^m`
  (`policy_rho_lt_one_of_lt`, `policy_inefficient_of_lt`); above it there is no equilibrium at all
  (`policy_no_eqm_above`), since the bank cannot buy more IOUs than early-leaving creditors hold.

The clearinghouse alternative (p. 247) is narrative (it enforces repayment of its own IOUs in the
next period, outside the model) and is not formalised.
-/

namespace NosalRocheteau.Settlement.Policy

open NosalRocheteau.Environment.Prefs
open NosalRocheteau.Settlement.Frictionless NosalRocheteau.Settlement.Frictions

/-- Nosal and Rocheteau (2011), pp. 246–247: the resale price with central-bank purchases c_b:
`ρ = 1` if `(1 − δ)αb/2 + Δ/2 + c_b ≥ δ(1 − α)b/2`, and otherwise the funds clear the market,
`ρ = ((1 − δ)αb + Δ + 2c_b)/(δ(1 − α)b)`. -/
noncomputable def rhoCB (α δ b Δ cb : ℝ) : ℝ :=
  if δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 + cb then 1
  else ((1 - δ) * α * b + Δ + 2 * cb) / (δ * (1 - α) * b)

/-- Nosal and Rocheteau (2011), p. 246: without intervention (`c_b = 0`) the price is (9.20). -/
theorem rhoCB_zero (α δ b Δ : ℝ) : rhoCB α δ b Δ 0 = rho920 α δ b Δ := by
  simp only [rhoCB, rho920, add_zero, mul_zero]

/-- Nosal and Rocheteau (2011), p. 246: the central bank's funds enter like the sellers' funds:
`rhoCB α δ b Δ c_b = rho920 α δ b (Δ + 2c_b)`. -/
theorem rhoCB_eq (α δ b Δ cb : ℝ) : rhoCB α δ b Δ cb = rho920 α δ b (Δ + 2 * cb) := by
  simp only [rhoCB, rho920]
  have e1 : (1 - δ) * α * b / 2 + Δ / 2 + cb = (1 - δ) * α * b / 2 + (Δ + 2 * cb) / 2 := by ring
  have e2 : (1 - δ) * α * b + Δ + 2 * cb = (1 - δ) * α * b + (Δ + 2 * cb) := by ring
  rw [e1, e2]

/-- Nosal and Rocheteau (2011), p. 246: with central-bank purchases, `ρ < 1` iff
`(1 − δ)αb + Δ + 2c_b < δ(1 − α)b`. -/
theorem rhoCB_lt_one_iff {α δ b Δ cb : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hb : 0 < b) :
    rhoCB α δ b Δ cb < 1 ↔ (1 - δ) * α * b + Δ + 2 * cb < δ * (1 - α) * b := by
  rw [rhoCB_eq, rho920_lt_one_iff hα1 hδ0 hb, ← add_assoc]

/-- Nosal and Rocheteau (2011), p. 246: with central-bank purchases, `ρ ≤ 1`. -/
theorem rhoCB_le_one {α δ b Δ cb : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hb : 0 < b) :
    rhoCB α δ b Δ cb ≤ 1 := by
  rw [rhoCB_eq]
  exact rho920_le_one hα1 hδ0 hb

/-- Nosal and Rocheteau (2011), p. 247: the money stock at the end of the period when the bank
pays c_b dollars for `c_b/ρ` dollars of IOUs and withdraws the `c_b/ρ` dollars it is repaid. -/
noncomputable def endStock (M cb ρ : ℝ) : ℝ := M + cb - cb / ρ

/-- Nosal and Rocheteau (2011), p. 246: "Provided that the IOUs are sold at the price `ρ = 1`,
this operation is neutral for the stock of fiat money", and only then (for `c_b > 0`). -/
theorem endStock_eq_iff {M cb ρ : ℝ} (hcb : 0 < cb) (hρ : 0 < ρ) : endStock M cb ρ = M ↔ ρ = 1 := by
  rw [endStock]
  constructor
  · intro h
    have h1 : cb / ρ = cb := by linarith
    rw [div_eq_iff hρ.ne'] at h1
    nlinarith
  · rintro rfl
    rw [div_one]
    ring

variable (R c : ℝ → ℝ) (α δ M cb φ1 φ2 ρ qm qb b Δ ϖ : ℝ)

/-- Nosal and Rocheteau (2011), pp. 246–247: an equilibrium of the economy with central-bank
purchases c_b: (9.5)–(9.7), (9.15)–(9.19), the resale price `rhoCB`, and
`0 ≤ c_b ≤ δ(1 − α)b/2` (the bank buys only IOUs of early-leaving creditors). -/
structure PolicyEqm : Prop where
  phi1_pos : 0 < φ1
  phi2_pos : 0 < φ2
  rho_pos : 0 < ρ
  qm_pos : 0 < qm
  qb_pos : 0 < qb
  eq_95 : R qm = φ1 / φ2
  eq_97 : c qm = 2 * M * φ2
  eq_915 : ϖ = varpi α δ ρ
  eq_916 : R qb = φ2 / (ϖ * φ1)
  eq_917 : b = c qb / (ϖ * φ1)
  eq_918 : b / 2 + Δ / 2 = M
  eq_919 : (φ1 / ρ < φ2 ∧ Δ = 0) ∨ (φ2 = φ1 / ρ ∧ 0 ≤ Δ)
  eq_920cb : ρ = rhoCB α δ b Δ cb
  cb_nonneg : 0 ≤ cb
  cb_le : cb ≤ δ * (1 - α) * b / 2

variable {R c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ}

/-- Nosal and Rocheteau (2011), p. 246: without intervention the policy economy is the economy
of §9.3. -/
theorem policyEqm_zero_iff (hα1 : α < 1) (hδ0 : 0 < δ) (hb : 0 ≤ b) :
    PolicyEqm R c α δ M 0 φ1 φ2 ρ qm qb b Δ ϖ ↔ FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ := by
  have hD : 0 ≤ δ * (1 - α) * b / 2 := by
    have := mul_nonneg (mul_pos hδ0 (sub_pos.2 hα1)).le hb
    linarith
  constructor
  · intro h
    exact ⟨h.phi1_pos, h.phi2_pos, h.rho_pos, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97, h.eq_915,
      h.eq_916, h.eq_917, h.eq_918, h.eq_919, by rw [h.eq_920cb, rhoCB_zero]⟩
  · intro h
    exact ⟨h.phi1_pos, h.phi2_pos, h.rho_pos, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97, h.eq_915,
      h.eq_916, h.eq_917, h.eq_918, h.eq_919, by rw [rhoCB_zero]; exact h.eq_920, le_rfl, hD⟩

/-- Nosal and Rocheteau (2011), eq. (9.19): in a policy equilibrium `Δ ≥ 0`, hence `b ≤ 2M`. -/
theorem PolicyEqm.delta_nonneg (h : PolicyEqm R c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ) : 0 ≤ Δ := by
  rcases h.eq_919 with ⟨_, h0⟩ | ⟨_, h0⟩
  · exact h0.ge
  · exact h0

/-- Nosal and Rocheteau (2011), pp. 246–247: in the window `(δ − α)M ≤ c_b ≤ δ(1 − α)M`, the
efficient list `ρ = 1`, `Δ = 0`, `ϖ = 1`, `q^m = q^b = q*`, `φ₁ = φ₂ = c(q*)/2M`, `b = 2M` is an
equilibrium of the policy economy. -/
theorem policy_efficient_isEqm {P : DMPrefs} (hS : P.Smooth) (hM : 0 < M)
    (hcb0 : 0 ≤ cb) (hlo : (δ - α) * M ≤ cb) (hhi : cb ≤ δ * (1 - α) * M) :
    PolicyEqm (mrs P) P.c α δ M cb (P.c P.qstar / (2 * M)) (P.c P.qstar / (2 * M)) 1 P.qstar
      P.qstar (2 * M) 0 1 := by
  have hE := efficient_isEqm hS hM
  refine ⟨hE.phi1_pos, hE.phi2_pos, one_pos, hE.qm_pos, hE.qb_pos, hE.eq_95, hE.eq_97,
    (varpi_one α δ).symm, by rw [one_mul]; exact hE.eq_910, by rw [one_mul]; exact hE.eq_911,
    by ring, Or.inr ⟨by rw [div_one], le_rfl⟩, ?_, hcb0, by linarith⟩
  have : δ * (1 - α) * (2 * M) / 2 ≤ (1 - δ) * α * (2 * M) / 2 + 0 / 2 + cb := by nlinarith
  simp only [rhoCB, this, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 246: if `c_b ≥ (δ − α)M`, every equilibrium of the policy
economy has `ρ = 1`: "the liquidity problem is solved". -/
theorem policy_rho_eq_one (h : PolicyEqm R c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hb : 0 < b) (hlo : (δ - α) * M ≤ cb) : ρ = 1 := by
  rcases (show ρ ≤ 1 by rw [h.eq_920cb]; exact rhoCB_le_one hα1 hδ0 hb).lt_or_eq with h1 | h1
  · exfalso
    rw [h.eq_920cb, rhoCB_lt_one_iff hα1 hδ0 hb] at h1
    have hΔ := h.delta_nonneg
    have h18 := h.eq_918
    have hM : M = (b + Δ) / 2 := by linarith
    rw [hM] at hlo
    nlinarith
  · exact h1

/-- Nosal and Rocheteau (2011), p. 246: a policy equilibrium with `ρ = 1` is a frictionless
equilibrium with `ϖ = 1`. -/
theorem policy_frictionless_of_rho_eq_one (h : PolicyEqm R c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ)
    (hρ : ρ = 1) : ϖ = 1 ∧ FrictionlessEqm R c M qm qb φ1 φ2 b := by
  have hϖ : ϖ = 1 := by rw [h.eq_915, hρ, varpi_one]
  refine ⟨hϖ, h.phi1_pos, h.phi2_pos, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97, ?_, ?_, ?_⟩
  · rw [h.eq_916, hϖ, one_mul]
  · rw [h.eq_917, hϖ, one_mul]
  · have h18 := h.eq_918
    rcases h.eq_919 with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [hρ, div_one] at h1
      exact Or.inl ⟨h1, by linarith⟩
    · rw [hρ, div_one] at h1
      exact Or.inr ⟨h1, by linarith⟩

/-- Nosal and Rocheteau (2011), pp. 246–247: under (H), in the window
`(δ − α)M ≤ c_b ≤ δ(1 − α)M` the equilibria of the policy economy are exactly the efficient list:
"in order to implement an efficient outcome as an equilibrium ... the supply of liquidity by the
central bank must satisfy `(δ − α)M ≤ c_b ≤ δ(1 − α)M`". -/
theorem policyEqm_iff_of_window {P : DMPrefs} (hS : P.Smooth)
    (hU : FrictionlessUnique (mrs P) P.c M) (hM : 0 < M) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hcb0 : 0 ≤ cb) (hlo : (δ - α) * M ≤ cb)
    (hhi : cb ≤ δ * (1 - α) * M) :
    PolicyEqm (mrs P) P.c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ ↔
      φ1 = P.c P.qstar / (2 * M) ∧ φ2 = P.c P.qstar / (2 * M) ∧ ρ = 1 ∧ qm = P.qstar ∧
        qb = P.qstar ∧ b = 2 * M ∧ Δ = 0 ∧ ϖ = 1 := by
  constructor
  · intro h
    have hϖpos : 0 < ϖ := by rw [h.eq_915]; exact varpi_pos hα0 hα1 hδ0 hδ1 h.rho_pos
    have hb : 0 < b := by
      rw [h.eq_917]
      exact div_pos (P.c_pos h.qb_pos) (mul_pos hϖpos h.phi1_pos)
    have hρ := policy_rho_eq_one h hα1 hδ0 hb hlo
    obtain ⟨hϖ, hF⟩ := policy_frictionless_of_rho_eq_one h hρ
    obtain ⟨h1, h2, h3, h4, h5⟩ := eqm_unique_of hS hU hF
    have h18 := h.eq_918
    exact ⟨h3, h4, hρ, h1, h2, h5, by linarith, hϖ⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact policy_efficient_isEqm hS hM hcb0 hlo hhi

/-- Nosal and Rocheteau (2011), p. 247: "the stock of money remains constant across periods":
in the window, the end-of-period money stock is `M`. -/
theorem policy_endStock {P : DMPrefs}
    (h : PolicyEqm (mrs P) P.c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlo : (δ - α) * M ≤ cb) : endStock M cb ρ = M := by
  have hϖpos : 0 < ϖ := by rw [h.eq_915]; exact varpi_pos hα0 hα1 hδ0 hδ1 h.rho_pos
  have hb : 0 < b := by
    rw [h.eq_917]
    exact div_pos (P.c_pos h.qb_pos) (mul_pos hϖpos h.phi1_pos)
  rw [policy_rho_eq_one h hα1 hδ0 hb hlo, endStock, div_one]
  ring

/-- Nosal and Rocheteau (2011), p. 246, outside the window from below: under (H), if
`c_b < (δ − α)M` then every equilibrium of the policy economy has `ρ < 1`. -/
theorem policy_rho_lt_one_of_lt {P : DMPrefs} (hS : P.Smooth)
    (hU : FrictionlessUnique (mrs P) P.c M) (h : PolicyEqm (mrs P) P.c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hcb : cb < (δ - α) * M) : ρ < 1 := by
  have hϖpos : 0 < ϖ := by rw [h.eq_915]; exact varpi_pos hα0 hα1 hδ0 hδ1 h.rho_pos
  have hb : 0 < b := by
    rw [h.eq_917]
    exact div_pos (P.c_pos h.qb_pos) (mul_pos hϖpos h.phi1_pos)
  rcases (show ρ ≤ 1 by rw [h.eq_920cb]; exact rhoCB_le_one hα1 hδ0 hb).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    obtain ⟨-, hF⟩ := policy_frictionless_of_rho_eq_one h h1
    obtain ⟨-, -, -, -, hb2⟩ := eqm_unique_of hS hU hF
    have h18 := h.eq_918
    have hΔ : Δ = 0 := by linarith
    have hnot : ¬ rhoCB α δ b Δ cb < 1 := by rw [← h.eq_920cb, h1]; exact lt_irrefl 1
    rw [rhoCB_lt_one_iff hα1 hδ0 hb, not_lt, hΔ, hb2] at hnot
    nlinarith

/-- Nosal and Rocheteau (2011), p. 246, outside the window from below: under (H), if
`c_b < (δ − α)M` the allocation is inefficient, `q^b < q* < q^m`. -/
theorem policy_inefficient_of_lt {P : DMPrefs} (hS : P.Smooth)
    (hU : FrictionlessUnique (mrs P) P.c M) (h : PolicyEqm (mrs P) P.c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hcb : cb < (δ - α) * M) :
    qb < P.qstar ∧ P.qstar < qm := by
  have hρ := policy_rho_lt_one_of_lt hS hU h hα0 hα1 hδ0 hδ1 hcb
  have h1 := h.phi1_pos
  have h2 := h.phi2_pos
  have hρ0 := h.rho_pos
  have hle : φ1 / ρ ≤ φ2 := by
    rcases h.eq_919 with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact h0.le
    · exact h0.ge
  have hϖ : 0 < ϖ := by rw [h.eq_915]; exact varpi_pos hα0 hα1 hδ0 hδ1 hρ0
  have hlt : φ1 < φ1 / ρ := by rw [lt_div_iff₀ hρ0]; nlinarith
  have hv : ϖ < 1 / ρ := by rw [h.eq_915]; exact varpi_lt_inv hα1 hδ0 hδ1 hρ0 hρ
  have hv' : ϖ * φ1 < φ1 / ρ := by
    rw [lt_div_iff₀ hρ0]
    rw [lt_div_iff₀ hρ0] at hv
    nlinarith
  refine ⟨(one_lt_mrs_iff hS h.qb_pos).mp ?_, (mrs_lt_one_iff hS h.qm_pos).mp ?_⟩
  · rw [h.eq_916, one_lt_div (mul_pos hϖ h1)]
    linarith
  · rw [h.eq_95, div_lt_one h2]
    linarith

/-- Nosal and Rocheteau (2011), p. 247, outside the window from above: if `c_b > δ(1 − α)M` there
is no equilibrium, since `c_b ≤ δ(1 − α)b/2` and `b ≤ 2M`. -/
theorem policy_no_eqm_above (hα1 : α < 1) (hδ0 : 0 < δ) (hcb : δ * (1 - α) * M < cb) :
    ¬ PolicyEqm R c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ := by
  intro h
  have hΔ := h.delta_nonneg
  have h18 := h.eq_918
  have hle := h.cb_le
  have hd : 0 < δ * (1 - α) := mul_pos hδ0 (sub_pos.2 hα1)
  nlinarith

end NosalRocheteau.Settlement.Policy
