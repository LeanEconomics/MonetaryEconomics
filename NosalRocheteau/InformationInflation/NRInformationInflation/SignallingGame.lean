/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Examples
import Mathlib.Algebra.Order.Group.Indicator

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
