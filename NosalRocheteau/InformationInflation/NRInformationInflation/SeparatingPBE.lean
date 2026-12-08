/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRInformationInflation.NoPooling
import NRInformationInflation.SeparatingOffer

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
