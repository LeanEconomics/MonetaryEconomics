/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRInformationInflation.SignallingGame
import NRMoneyInEquilibrium.TakeItOrLeaveIt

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
