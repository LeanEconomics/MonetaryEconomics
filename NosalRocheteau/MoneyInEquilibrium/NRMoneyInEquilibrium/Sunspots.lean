/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.Cycles
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Stationary sunspot equilibria

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.3, pp. 74–76, eqs. (4.23)–(4.24) (T4.13).

**Definition.** A sunspot `e ∈ {ℓ, h}` follows a Markov chain with `λ_ℓh = p` and `λ_hℓ = q`
(so `λ_ℓℓ = 1 − p`, `λ_hh = 1 − q`). The expected next-CM price of money is
`φ̄_ℓ = (1 − p) φ_ℓ + p φ_h` and `φ̄_h = q φ_ℓ + (1 − q) φ_h`. A stationary sunspot equilibrium is
a pair `(φ_ℓ, φ_h) ≥ 0` with `φ_e = Γ(φ̄_e)` for `e = ℓ, h`, (4.24) (`IsSunspotEq`).
For take-it-or-leave-it offers, (4.24) is exactly market clearing at the buyer's money choice
(4.23), whose objective is `Equilibrium.buyerObj` with next-period price `φ̄_e`
(`isSunspotEq_iff_marketClears`; `Γ = Equilibrium.Gamma`).

**Results.**
* Ignoring sunspots, `φ_ℓ = φ_h = x` with `x = Γ(x)`, is a sunspot equilibrium for every
  `(p, q)` (`isSunspotEq_const`).
* With `λ_ℓh = λ_hℓ = 1`, sunspot equilibria are exactly the two-period cycles
  (`isSunspotEq_one_one_iff`).
* **Persistence (corrected statement).** Let `(L, H)` be a two-cycle with `0 < L ≠ H > 0`, `Γ`
  strictly differentiable at `H` and `L` with `Γ'(H) = A`, `Γ'(L) = B`, and the regularity
  condition `A B ≠ 1` (the Jacobian of (4.24) in `(φ_ℓ, φ_h)` at `p = q = 1` is
  `[[1, −A], [−B, 1]]`, determinant `1 − A B`). Then by the implicit function theorem
  (`HasStrictFDerivAt.implicitFunctionOfProdDomain`) there is `ψ` with `ψ(1, 1) = (L, H)`,
  continuous at `(1, 1)`, such that for all `(p, q)` near `(1, 1)`, `ψ(p, q)` is a proper
  (`φ_ℓ ≠ φ_h`) sunspot equilibrium, and it is the only solution of (4.24) near `(L, H)`
  (`sunspot_persistence`).
* **Printed error (p. 76).** "By continuity" is not enough: for `Γ(x) = 3 − x`, `(1, 2)` is a
  two-cycle with `Γ'(1) Γ'(2) = 1`, and for every `(p, q)` with `p + q ≠ 2` every sunspot
  equilibrium has `φ_ℓ = φ_h`; so proper sunspot equilibria do not exist for transition
  probabilities arbitrarily close to `(1, 1)` (`persistence_fails_without_regularity`).
* **Example (4.20).** If the two-cycle of `Cycles.eq420_twoCycle` is interior
  (`φ_H M > 1 − b > φ_L M`, `φ_L > 0`), then `Γ'(φ_H) = β`,
  `Γ'(φ_L) = β⁻¹ (1 − a φ_L M/β^(2/a))` (`hasStrictDerivAt_phiH`, `hasStrictDerivAt_phiL`), so
  `Γ'(φ_H) Γ'(φ_L) = 1 − a φ_L M/β^(2/a) ≠ 1`: the regularity condition HOLDS, and proper sunspot
  equilibria exist for all `λ_ℓh, λ_hℓ` near `1` (`eq420_sunspot_persistence`), in particular in
  the book's instance `b = r = 0.1`, `a = 4`, `M = 1` (`fig47_sunspot_persistence`).
* Printed error (p. 75): "the buyer's choice of money holdings in state `s`" should read
  "state `e`" (the definition here is indexed by `e`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.Sunspots

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Equilibrium NosalRocheteau.MoneyInEquilibrium.PhaseLine
open NosalRocheteau.MoneyInEquilibrium.Example420 NosalRocheteau.MoneyInEquilibrium.Cycles

/-- Nosal and Rocheteau (2011), Ch 4, (4.24), p. 76: `(φ_ℓ, φ_h)` is a stationary sunspot
equilibrium of `φ_e = Γ(φ̄_e)` with transition probabilities `λ_ℓh = p`, `λ_hℓ = q`:
`φ_ℓ, φ_h ≥ 0`, `φ_ℓ = Γ((1 − p) φ_ℓ + p φ_h)` and `φ_h = Γ(q φ_ℓ + (1 − q) φ_h)`. -/
def IsSunspotEq (Γ : ℝ → ℝ) (p q φl φh : ℝ) : Prop :=
  0 ≤ φl ∧ 0 ≤ φh ∧ φl = Γ ((1 - p) * φl + p * φh) ∧ φh = Γ (q * φl + (1 - q) * φh)

/-- Nosal and Rocheteau (2011), Ch 4, (4.23)–(4.24), pp. 75–76: with take-it-or-leave-it
offers, `σ, β, M > 0` and `p, q ∈ [0, 1]`, a pair `(φ_ℓ, φ_h) ≥ 0` solves (4.24) iff in each
sunspot state `e` the money market clears at the buyer's choice (4.23) given the expected price
`φ̄_e` (`Equilibrium.MarketClears`). -/
theorem isSunspotEq_iff_marketClears {P : DMPrefs} (hS : P.Smooth) {β σ M p q φl φh : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hM : 0 < M) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    IsSunspotEq (Gamma P β σ M) p q φl φh ↔ 0 ≤ φl ∧ 0 ≤ φh ∧
      MarketClears P β σ M φl ((1 - p) * φl + p * φh) ∧
      MarketClears P β σ M φh (q * φl + (1 - q) * φh) := by
  constructor
  · rintro ⟨hl, hh, e1, e2⟩
    have h1 : 0 ≤ (1 - p) * φl + p * φh := by
      have := mul_nonneg (sub_nonneg.mpr hp.2) hl; have := mul_nonneg hp.1 hh; linarith
    have h2 : 0 ≤ q * φl + (1 - q) * φh := by
      have := mul_nonneg hq.1 hl; have := mul_nonneg (sub_nonneg.mpr hq.2) hh; linarith
    exact ⟨hl, hh, (marketClears_iff hS hβ hσ hM hl h1).mpr e1,
      (marketClears_iff hS hβ hσ hM hh h2).mpr e2⟩
  · rintro ⟨hl, hh, m1, m2⟩
    have h1 : 0 ≤ (1 - p) * φl + p * φh := by
      have := mul_nonneg (sub_nonneg.mpr hp.2) hl; have := mul_nonneg hp.1 hh; linarith
    have h2 : 0 ≤ q * φl + (1 - q) * φh := by
      have := mul_nonneg hq.1 hl; have := mul_nonneg (sub_nonneg.mpr hq.2) hh; linarith
    exact ⟨hl, hh, (marketClears_iff hS hβ hσ hM hl h1).mp m1,
      (marketClears_iff hS hβ hσ hM hh h2).mp m2⟩

variable {Γ : ℝ → ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 76: agents may ignore sunspots: a steady state
`x = Γ(x) ≥ 0` gives the sunspot equilibrium `φ_ℓ = φ_h = x` for every `p, q`. -/
theorem isSunspotEq_const {x p q : ℝ} (hx : 0 ≤ x) (hss : x = Γ x) : IsSunspotEq Γ p q x x := by
  refine ⟨hx, hx, ?_, ?_⟩
  · rw [show (1 - p) * x + p * x = x by ring]; exact hss
  · rw [show q * x + (1 - q) * x = x by ring]; exact hss

/-- Nosal and Rocheteau (2011), Ch 4, p. 76 (T4.13): with `λ_ℓh = λ_hℓ = 1` the sunspot
equilibria are exactly the nonnegative two-period cycles. -/
theorem isSunspotEq_one_one_iff {φl φh : ℝ} :
    IsSunspotEq Γ 1 1 φl φh ↔ 0 ≤ φl ∧ 0 ≤ φh ∧ IsTwoCycle Γ φl φh := by
  unfold IsSunspotEq IsTwoCycle
  have e1 : (1 - 1) * φl + 1 * φh = φh := by ring
  have e2 : 1 * φl + (1 - 1) * φh = φl := by ring
  rw [e1, e2]
  constructor
  · rintro ⟨hl, hh, h1, h2⟩; exact ⟨hl, hh, h1.symm, h2.symm⟩
  · rintro ⟨hl, hh, h1, h2⟩; exact ⟨hl, hh, h1.symm, h2.symm⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.24), p. 76: the residual of (4.24) as a map of
`((p, q), (φ_ℓ, φ_h))`: `(φ_ℓ − Γ(φ̄_ℓ), φ_h − Γ(φ̄_h))`. -/
noncomputable def residual (Γ : ℝ → ℝ) (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  (v.2.1 - Γ ((1 - v.1.1) * v.2.1 + v.1.1 * v.2.2),
    v.2.2 - Γ (v.1.2 * v.2.1 + (1 - v.1.2) * v.2.2))

/-- Nosal and Rocheteau (2011), Ch 4, (4.24), p. 76: the residual vanishes iff the two equations
of (4.24) hold. -/
theorem residual_eq_zero_iff {v : (ℝ × ℝ) × (ℝ × ℝ)} :
    residual Γ v = 0 ↔ v.2.1 = Γ ((1 - v.1.1) * v.2.1 + v.1.1 * v.2.2) ∧
      v.2.2 = Γ (v.1.2 * v.2.1 + (1 - v.1.2) * v.2.2) := by
  rw [residual, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_eq_zero]

/-- Nosal and Rocheteau (2011), Ch 4, p. 76 (T4.13, regularity): if `Γ'(H) = A`, `Γ'(L) = B`
(strict derivatives) and `A B ≠ 1`, the residual of (4.24) is strictly differentiable at
`((1, 1), (L, H))` and its partial derivative in `(φ_ℓ, φ_h)`, the matrix
`[[1, −A], [−B, 1]]`, is invertible. -/
theorem residual_hasStrictFDerivAt {A B L H : ℝ} (hA : HasStrictDerivAt Γ A H)
    (hB : HasStrictDerivAt Γ B L) (hreg : A * B ≠ 1) :
    ∃ F' : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ × ℝ, HasStrictFDerivAt (residual Γ) F' ((1, 1), (L, H)) ∧
      (F' ∘L .inr ℝ (ℝ × ℝ) (ℝ × ℝ)).IsInvertible := by
  set u : (ℝ × ℝ) × (ℝ × ℝ) := ((1, 1), (L, H)) with hu
  let P11 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let P12 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let P21 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let P22 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  have h11 := P11.hasStrictFDerivAt (x := u)
  have h12 := P12.hasStrictFDerivAt (x := u)
  have h21 := P21.hasStrictFDerivAt (x := u)
  have h22 := P22.hasStrictFDerivAt (x := u)
  have hm1 := (((hasStrictFDerivAt_const (1 : ℝ) u).sub h11).fun_mul h21).add (h11.fun_mul h22)
  have hm2 := (h12.fun_mul h21).add (((hasStrictFDerivAt_const (1 : ℝ) u).sub h12).fun_mul h22)
  have hv1 : (fun v : (ℝ × ℝ) × (ℝ × ℝ) => (1 - P11 v) * P21 v + P11 v * P22 v) u = H := by
    simp [P11, P21, P22, u]
  have hv2 : (fun v : (ℝ × ℝ) × (ℝ × ℝ) => P12 v * P21 v + (1 - P12 v) * P22 v) u = L := by
    simp [P12, P21, P22, u]
  have hc1 := hA.comp_hasStrictFDerivAt_of_eq u hm1 hv1.symm
  have hc2 := hB.comp_hasStrictFDerivAt_of_eq u hm2 hv2.symm
  have hF := (h21.sub hc1).prodMk (h22.sub hc2)
  refine ⟨_, hF, ?_⟩
  let K : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - A • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - B • ContinuousLinearMap.fst ℝ ℝ ℝ)
  let Kinv : ℝ × ℝ →L[ℝ] ℝ × ℝ := (1 - A * B)⁻¹ •
    (ContinuousLinearMap.fst ℝ ℝ ℝ + A • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (B • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hne : (1 : ℝ) - A * B ≠ 0 := sub_ne_zero.mpr (Ne.symm hreg)
  have hKinv : K.IsInvertible := by
    refine ⟨ContinuousLinearEquiv.equivOfInverse K Kinv ?_ ?_, rfl⟩
    · rintro ⟨x, y⟩
      simp only [K, Kinv]
      ext <;> simp <;> field_simp <;> ring
    · rintro ⟨x, y⟩
      simp only [K, Kinv]
      ext <;> simp <;> field_simp <;> ring
  convert hKinv using 1
  ext <;> simp [K, P11, P12, P21, P22, u]

/-- Nosal and Rocheteau (2011), Ch 4, p. 76 (T4.13, corrected persistence claim): let `(L, H)`
be a two-cycle of `Γ` with `L, H > 0`, `L ≠ H`, strict derivatives `Γ'(H) = A`, `Γ'(L) = B` and
the regularity condition `A B ≠ 1`. Then there is `ψ` with `ψ(1, 1) = (L, H)`, `ψ → (L, H)` as
`(p, q) → (1, 1)`, such that for `(λ_ℓh, λ_hℓ) = (p, q)` near `(1, 1)`, `ψ(p, q)` is a proper
stationary sunspot equilibrium; near `((1, 1), (L, H))` it is the only solution of (4.24). -/
theorem sunspot_persistence {A B L H : ℝ} (hA : HasStrictDerivAt Γ A H)
    (hB : HasStrictDerivAt Γ B L) (hcyc : IsTwoCycle Γ L H) (hL : 0 < L) (hH : 0 < H)
    (hLH : L ≠ H) (hreg : A * B ≠ 1) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ψ (1, 1) = (L, H) ∧ Tendsto ψ (𝓝 (1, 1)) (𝓝 (L, H)) ∧
      (∀ᶠ pq in 𝓝 ((1 : ℝ), (1 : ℝ)),
        IsSunspotEq Γ pq.1 pq.2 (ψ pq).1 (ψ pq).2 ∧ (ψ pq).1 ≠ (ψ pq).2) ∧
      (∀ᶠ v in 𝓝 (((1 : ℝ), (1 : ℝ)), (L, H)),
        v.2.1 = Γ ((1 - v.1.1) * v.2.1 + v.1.1 * v.2.2) →
          v.2.2 = Γ (v.1.2 * v.2.1 + (1 - v.1.2) * v.2.2) → v.2 = ψ v.1) := by
  obtain ⟨F', hF, hinv⟩ := residual_hasStrictFDerivAt hA hB hreg
  have hFu : residual Γ ((1, 1), (L, H)) = 0 := by
    rw [residual_eq_zero_iff]
    simp only [sub_self, zero_mul, one_mul, zero_add, add_zero]
    exact ⟨hcyc.1.symm, hcyc.2.symm⟩
  set ψ := hF.implicitFunctionOfProdDomain hinv with hψdef
  have hiff := hF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have htend := hF.tendsto_implicitFunctionOfProdDomain hinv
  have hsol := hF.eventually_apply_implicitFunctionOfProdDomain hinv
  rw [← hψdef] at hiff htend hsol
  have hψ1 : ψ (1, 1) = (L, H) := (hiff.self_of_nhds.mp rfl)
  refine ⟨ψ, hψ1, htend, ?_, ?_⟩
  · have hfst : Tendsto (fun pq => (ψ pq).1) (𝓝 ((1 : ℝ), (1 : ℝ))) (𝓝 L) :=
      (continuous_fst.tendsto _).comp htend
    have hsnd : Tendsto (fun pq => (ψ pq).2) (𝓝 ((1 : ℝ), (1 : ℝ))) (𝓝 H) :=
      (continuous_snd.tendsto _).comp htend
    filter_upwards [hsol, hfst.eventually (lt_mem_nhds hL), hsnd.eventually (lt_mem_nhds hH),
      (hfst.sub hsnd).eventually_ne (sub_ne_zero.mpr hLH)] with pq h0 h1 h2 h3
    rw [hFu, residual_eq_zero_iff] at h0
    exact ⟨⟨h1.le, h2.le, h0.1, h0.2⟩, sub_ne_zero.mp h3⟩
  · filter_upwards [hiff] with v hv e1 e2
    exact (hv.mp (by rw [hFu, residual_eq_zero_iff]; exact ⟨e1, e2⟩)).symm

/-- Nosal and Rocheteau (2011), Ch 4, p. 76 (printed error 6: persistence needs regularity):
for `Γ(x) = 3 − x`, `(1, 2)` is a two-cycle with `Γ'(1) Γ'(2) = 1`, and for every `(p, q)`
with `p + q ≠ 2` every sunspot equilibrium has `φ_ℓ = φ_h`. -/
theorem improper_of_sum_ne {p q φl φh : ℝ} (hpq : p + q ≠ 2)
    (h : IsSunspotEq (fun x => 3 - x) p q φl φh) : φl = φh := by
  obtain ⟨-, -, e1, e2⟩ := h
  have : (2 - p - q) * (φl - φh) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (by linarith) hpq
  · linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 76 (printed error 6, counterexample to persistence "by
continuity"): for `Γ(x) = 3 − x`, `(1, 2)` is a proper two-cycle (a proper sunspot equilibrium
for `λ_ℓh = λ_hℓ = 1`), `Γ` is smooth with `Γ'(2) Γ'(1) = 1`, but proper sunspot equilibria do
NOT exist for all transition probabilities `(p, q) ∈ [0, 1]²` near `(1, 1)`. -/
theorem persistence_fails_without_regularity :
    IsSunspotEq (fun x : ℝ => 3 - x) 1 1 1 2 ∧ HasStrictDerivAt (fun x : ℝ => 3 - x) (-1) 1 ∧
      HasStrictDerivAt (fun x : ℝ => 3 - x) (-1) 2 ∧ (-1 : ℝ) * (-1) = 1 ∧
      ¬ ∀ᶠ pq in 𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] ((1 : ℝ), (1 : ℝ)),
        ∃ φl φh, IsSunspotEq (fun x : ℝ => 3 - x) pq.1 pq.2 φl φh ∧ φl ≠ φh := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by simpa using (hasStrictDerivAt_id (1 : ℝ)).const_sub 3,
    by simpa using (hasStrictDerivAt_id (2 : ℝ)).const_sub 3, by norm_num, fun h => ?_⟩
  set s : ℕ → ℝ × ℝ := fun n => (1 - 1 / ((n : ℝ) + 1), 1) with hs
  have hc : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hs1 : Tendsto s atTop (𝓝 ((1 : ℝ), (1 : ℝ))) := by
    have := (hc.const_sub 1).prodMk_nhds (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [hs] using this
  have hsS : Tendsto s atTop (𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] ((1 : ℝ), (1 : ℝ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs1, Eventually.of_forall (fun n => ?_)⟩
    have h0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact ⟨⟨by linarith, by linarith⟩, ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨n, φl, φh, hsun, hne⟩ := (hsS.eventually h).exists
  have h0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  exact hne (improper_of_sum_ne (by simp only [hs]; linarith) hsun)

variable {a b β M : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, (4.20), p. 72: at a point `x₀` in the nonlinear region
(`x₀ M < 1 − b`, `x₀ M + b > 0`), (4.20) is strictly differentiable with derivative
`β (x₀ M + b)^(−a) − a β x₀ M (x₀ M + b)^(−a−1)`. -/
theorem hasStrictDerivAt_nonlinear {x0 : ℝ} (hpos : 0 < x0 * M + b) (hlt : x0 * M < 1 - b) :
    HasStrictDerivAt (eq420 a β M b)
      (β * (x0 * M + b) ^ (-a) - a * β * x0 * M * (x0 * M + b) ^ (-a - 1)) x0 := by
  have haff : HasStrictDerivAt (fun x : ℝ => x * M + b) M x0 :=
    ((hasStrictDerivAt_id x0).mul_const M).add_const b |>.congr_deriv (one_mul M)
  have hpow : HasStrictDerivAt (fun x : ℝ => (x * M + b) ^ (-a))
      (-a * (x0 * M + b) ^ (-a - 1) * M) x0 :=
    HasStrictDerivAt.comp (h₂ := fun z : ℝ => z ^ (-a)) x0
      (Real.hasStrictDerivAt_rpow_const_of_ne hpos.ne' (-a)) haff
  have hF : HasStrictDerivAt (fun x : ℝ => β * x * (x * M + b) ^ (-a))
      (β * 1 * (x0 * M + b) ^ (-a) + β * x0 * (-a * (x0 * M + b) ^ (-a - 1) * M)) x0 :=
    ((hasStrictDerivAt_id x0).const_mul β).mul hpow
  have hev : eq420 a β M b =ᶠ[𝓝 x0] fun x : ℝ => β * x * (x * M + b) ^ (-a) := by
    have hc : ContinuousAt (fun x : ℝ => x * M + b) x0 := haff.hasStrictFDerivAt.continuousAt
    have hmem : Set.Ioo 0 1 ∈ 𝓝 (x0 * M + b) := Ioo_mem_nhds hpos (by linarith)
    filter_upwards [hc.preimage_mem_nhds hmem] with x hx
    have hx' : x * M < 1 - b := by have := hx.2; simp only at this; linarith
    unfold eq420
    simp only [hx', ↓reduceIte]
    rw [Real.rpow_neg hx.1.le, div_eq_mul_inv]
  exact (hF.congr_of_eventuallyEq hev.symm).congr_deriv (by ring)

/-- Nosal and Rocheteau (2011), Ch 4, (4.20), p. 72: at a point `x₀` with `x₀ M > 1 − b`,
(4.20) is linear near `x₀`, with strict derivative `β`. -/
theorem hasStrictDerivAt_linear {x0 : ℝ} (hgt : 1 - b < x0 * M) :
    HasStrictDerivAt (eq420 a β M b) β x0 := by
  have hF : HasStrictDerivAt (fun x : ℝ => β * x) β x0 := by
    simpa using (hasStrictDerivAt_id x0).const_mul β
  have hev : eq420 a β M b =ᶠ[𝓝 x0] fun x : ℝ => β * x := by
    have hc : ContinuousAt (fun x : ℝ => x * M) x0 :=
      (continuous_id.mul continuous_const).continuousAt
    filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds hgt)] with x hx
    have : ¬ x * M < 1 - b := not_lt.mpr (le_of_lt hx)
    unfold eq420
    simp only [this, ↓reduceIte]
  exact hF.congr_of_eventuallyEq hev.symm

/-- Nosal and Rocheteau (2011), Ch 4, p. 76 (T4.13 for (4.20)): at the high value `φ_H` of an
interior two-cycle (`φ_H M > 1 − b`), `Γ'(φ_H) = β`. -/
theorem hasStrictDerivAt_phiH (hHM : 1 - b < phiH a β M b * M) :
    HasStrictDerivAt (eq420 a β M b) β (phiH a β M b) :=
  hasStrictDerivAt_linear hHM

/-- Nosal and Rocheteau (2011), Ch 4, p. 76 (T4.13 for (4.20)): at the low value `φ_L` of a
two-cycle (`φ_L M < 1 − b`), `Γ'(φ_L) = β⁻¹ (1 − a φ_L M/β^(2/a))`. -/
theorem hasStrictDerivAt_phiL (ha : 0 < a) (hβ : 0 < β) (hM : 0 < M)
    (hLM : phiL a β M b * M < 1 - b) :
    HasStrictDerivAt (eq420 a β M b) (β⁻¹ * (1 - a * (phiL a β M b * M) / β ^ (2 / a)))
      (phiL a β M b) := by
  have hy := phiL_mul_add (a := a) (β := β) (b := b) hM
  have hy0 : 0 < β ^ (2 / a) := Real.rpow_pos_of_pos hβ _
  have hpos : 0 < phiL a β M b * M + b := by rw [hy]; exact hy0
  refine (hasStrictDerivAt_nonlinear hpos hLM).congr_deriv ?_
  have h1 : (β ^ (2 / a)) ^ (-a) = (β ^ 2)⁻¹ := by
    rw [Real.rpow_neg hy0.le, ← Real.rpow_mul hβ.le, div_mul_cancel₀ _ ha.ne']
    norm_cast
  have h2 : (β ^ (2 / a)) ^ (-a - 1) = (β ^ 2)⁻¹ * (β ^ (2 / a))⁻¹ := by
    rw [Real.rpow_sub hy0, Real.rpow_one, h1, div_eq_mul_inv]
  rw [hy, h1, h2]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 76 (T4.13 for (4.20)): the regularity condition holds
at an interior two-cycle: `Γ'(φ_H) Γ'(φ_L) = 1 − a φ_L M/β^(2/a) ≠ 1`. -/
theorem eq420_regular (ha : 0 < a) (hβ : 0 < β) (hM : 0 < M) (hL : 0 < phiL a β M b) :
    β * (β⁻¹ * (1 - a * (phiL a β M b * M) / β ^ (2 / a))) ≠ 1 := by
  have hy0 : 0 < β ^ (2 / a) := Real.rpow_pos_of_pos hβ _
  have hk : 0 < a * (phiL a β M b * M) / β ^ (2 / a) := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 76 (T4.13 for (4.20)): if `a > 0`,
`0 < β < 1`, `M > 0`, `φ_L > 0` and `φ_H M > 1 − b > φ_L M`, there are proper stationary
sunspot equilibria for all transition probabilities near `λ_ℓh = λ_hℓ = 1`, converging to the
two-cycle `(φ_L, φ_H)`, and locally unique. -/
theorem eq420_sunspot_persistence (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : 0 < M) (hL : 0 < phiL a β M b) (hHM : 1 - b < phiH a β M b * M)
    (hLM : phiL a β M b * M < 1 - b) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ψ (1, 1) = (phiL a β M b, phiH a β M b) ∧
      Tendsto ψ (𝓝 (1, 1)) (𝓝 (phiL a β M b, phiH a β M b)) ∧
      (∀ᶠ pq in 𝓝 ((1 : ℝ), (1 : ℝ)),
        IsSunspotEq (eq420 a β M b) pq.1 pq.2 (ψ pq).1 (ψ pq).2 ∧ (ψ pq).1 ≠ (ψ pq).2) ∧
      (∀ᶠ v in 𝓝 (((1 : ℝ), (1 : ℝ)), (phiL a β M b, phiH a β M b)),
        v.2.1 = eq420 a β M b ((1 - v.1.1) * v.2.1 + v.1.1 * v.2.2) →
          v.2.2 = eq420 a β M b (v.1.2 * v.2.1 + (1 - v.1.2) * v.2.2) → v.2 = ψ v.1) := by
  have hH : 0 < phiH a β M b := div_pos hL hβ0
  have hLH : phiL a β M b ≠ phiH a β M b := by
    rw [phiH]
    intro h
    rw [eq_div_iff hβ0.ne'] at h
    nlinarith
  exact sunspot_persistence (hasStrictDerivAt_phiH hHM)
    (hasStrictDerivAt_phiL ha hβ0 hM hLM) (eq420_twoCycle ha hβ0 hM hL hHM.le hLM) hL hH
    hLH (eq420_regular ha hβ0 hM hL)

/-- Nosal and Rocheteau (2011), Ch 4, pp. 74–76, Fig. 4.7 (T4.13 instance): for `b = r = 0.1`,
`a = 4`, `σ = M = 1`, proper stationary sunspot equilibria exist for all `λ_ℓh, λ_hℓ` near `1`,
converging to the two-cycle `(φ_L, φ_H) ≈ (0.853, 0.939)`. -/
theorem fig47_sunspot_persistence :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ψ (1, 1) = (phiL 4 (10 / 11) 1 0.1, phiH 4 (10 / 11) 1 0.1) ∧
      Tendsto ψ (𝓝 (1, 1)) (𝓝 (phiL 4 (10 / 11) 1 0.1, phiH 4 (10 / 11) 1 0.1)) ∧
      ∀ᶠ pq in 𝓝 ((1 : ℝ), (1 : ℝ)),
        IsSunspotEq (eq420 4 (10 / 11) 1 0.1) pq.1 pq.2 (ψ pq).1 (ψ pq).2 ∧
          (ψ pq).1 ≠ (ψ pq).2 := by
  obtain ⟨hcyc, hHM, hLM, -⟩ := fig47_twoCycle
  obtain ⟨hL1, -⟩ := fig47_phiL_bounds
  obtain ⟨ψ, h1, h2, h3, -⟩ := eq420_sunspot_persistence (a := 4) (b := 0.1) (β := 10 / 11)
    (M := 1) (by norm_num) (by norm_num) (by norm_num) one_pos (by linarith)
    hHM hLM
  exact ⟨ψ, h1, h2, h3⟩

end NosalRocheteau.MoneyInEquilibrium.Sunspots
