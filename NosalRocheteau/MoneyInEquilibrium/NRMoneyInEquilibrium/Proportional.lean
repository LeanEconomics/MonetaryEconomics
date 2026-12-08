/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.MoneyDemand
import NRMoneyInEquilibrium.PortfolioSurplus
import NREnvironment.Bargaining

/-!
# Proportional bargaining with a liquidity constraint

Nosal and Rocheteau (2011), Chapter 4, Section 4.2.3 "The Proportional Solution", pp. 82–84,
eqs. (4.34)–(4.43).

**Inverse of a payment schedule.** For `f` continuous and strictly increasing on `[0, a]` with
`f(0) = 0`, `invQ f a` is the clamped inverse: `0` below `0`, `a` above `f(a)`, `f⁻¹` in between.
It is monotone and continuous on all of `ℝ` (`invQ_monotone`, `invQ_continuous`); the Nash
module reuses it.

**The bargaining problem.** With buyer share `θ ∈ (0, 1]` the split constraint (4.36) forces the
real payment `y = z_θ(q) = θ c(q) + (1 − θ) u(q)` ((4.40), `zP`), the buyer's surplus is
`θ (u(q) − c(q))` ((4.34), (4.38)), and the problem (4.35)–(4.37) is `max θ (u − c)` subject to
`z_θ(q) ≤ z` ((4.38)–(4.39), `prop_problem_iff`). Its unique solution is `q = q*` if
`z ≥ z_θ(q*)`, else `q = z_θ⁻¹(z)` with (4.39) binding (`prop_isMaxOn`, `prop_unique`): the
`TradingProtocol` `prop`, satiated at `z_θ(q*)`, whose buyer surplus is `θ (u − c)(q(z))`
(`propSb`).

**Shape of the surplus.** `propSb` is strictly increasing on `[0, z_θ(q*)]` (the buyer's surplus
increases with real balances until `q*` is reached, p. 84) and strictly concave there (a
derivative-free argument from strict concavity of `u` and convexity of `c`): a
`PortfolioSurplus.SurplusShape` (`propSb_surplusShape`). It is a `Protocol.DemandShape` only for
`θ = 1`: for `θ < 1`, `S(z) ≤ θ z/(1 − θ)`, so the Inada condition `S(z)/z → ∞` of `DemandShape`
fails (`propSb_le`, `not_demandShape`); for `θ = 1` proportional bargaining is
take-it-or-leave-it (`propSb_one`, `propSb_one_demandShape`).

**Money demand (4.41)–(4.43).** In terms of `q` the buyer's problem (4.31) is (4.41)
`max −r z_θ(q) + σ θ (u − c)(q)`, identical to (4.42)
`max [σθ − r(1−θ)] u(q) − (r + σ) θ c(q)` (`propObj_eq_431`, `propObj_eq_442`).
* If `σθ − r(1−θ) ≤ 0` (`θ/(1 − θ) ≤ r/σ`, `wedge_pos_iff`), `q = 0` is the unique solution
  (`propObj_isMaxOn_zero`): buyers need enough bargaining power for money to be valued.
* Otherwise, for `r > 0`, the unique solution `qProp θ σ r` lies in `(0, q*)`, solves
  `u'/c' = θ(σ + r)/(σθ − r(1 − θ))` (`ratio_qProp`), the first-order conditions (4.32)
  `u'/z_θ' = 1 + r/σ` and (4.43) `(u' − c')/z_θ' = r/(θσ)` (`prop_foc_432`, `prop_foc_443`), is
  strictly increasing in `θ` (`qProp_strictMonoOn_theta`) and tends to `q*` as `r → 0`
  (`tendsto_qProp`), in contrast with Nash.
* In real balances (4.30), with `r > 0` the unique solution is `z = z_θ(qProp)` resp. `0`
  (`prop_isMaxOn_demand_iff`, `prop_isMaxOn_demand_zero_iff`), and the liquidity constraint
  (4.39) binds at every solution iff `r > 0` (`prop_binds_iff_pos`).
Example: with `u = 2√q`, `c = q`, `qProp = ((σθ − r(1 − θ))/(θ(σ + r)))²`
(`qProp_sqrtLinear`); `θ = 1/2`, `σ = 1`, `r = 1/2` gives `q = 1/9`.
-/

namespace NosalRocheteau.MoneyInEquilibrium.Proportional

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.Environment.Bargaining NosalRocheteau.MoneyInEquilibrium.Protocol
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus

/-! ### The clamped inverse of a payment schedule -/

namespace Inverse

open Classical in
/-- Nosal and Rocheteau (2011), Ch 4, (4.28) and (4.40), pp. 80 and 83: the quantity bought with
real balances `z` when the payment schedule is `f` on `[0, a]`: `0` for `z ≤ 0`, `a` for
`z ≥ f(a)`, and `f⁻¹(z)` in between. -/
noncomputable def invQ (f : ℝ → ℝ) (a z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if f a ≤ z then a else Function.invFunOn f (Set.Icc 0 a) z

variable {f : ℝ → ℝ} {a : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, pp. 80 and 83: a continuous payment schedule with
`f(0) = 0` attains every payment in `[0, f(a)]` (intermediate value theorem). -/
theorem invQ_exists_eq (ha : 0 ≤ a) (hc : ContinuousOn f (Set.Icc 0 a)) (h0 : f 0 = 0) {z : ℝ}
    (hz : z ∈ Set.Icc 0 (f a)) : ∃ x ∈ Set.Icc 0 a, f x = z := by
  have := intermediate_value_Icc ha hc (by rw [h0]; exact hz)
  exact this

/-- Nosal and Rocheteau (2011), Ch 4, pp. 80 and 83: `f(a) > 0`. -/
theorem invQ_fa_pos (ha : 0 < a) (hm : StrictMonoOn f (Set.Icc 0 a)) (h0 : f 0 = 0) : 0 < f a := by
  have := hm ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha
  rwa [h0] at this

/-- Nosal and Rocheteau (2011), Ch 4, pp. 80 and 83: the quantity lies in `[0, a]`. -/
theorem invQ_mem (ha : 0 < a) (hc : ContinuousOn f (Set.Icc 0 a)) (h0 : f 0 = 0) (z : ℝ) :
    invQ f a z ∈ Set.Icc 0 a := by
  unfold invQ
  split_ifs with h1 h2
  · exact ⟨le_rfl, ha.le⟩
  · exact ⟨ha.le, le_rfl⟩
  · exact Function.invFunOn_mem
      (invQ_exists_eq ha.le hc h0 ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩)

/-- Nosal and Rocheteau (2011), Ch 4, pp. 80 and 83: the payment at the chosen quantity is the
clamped real balance `max 0 (min z f(a))`. -/
theorem f_invQ (ha : 0 < a) (hm : StrictMonoOn f (Set.Icc 0 a)) (hc : ContinuousOn f (Set.Icc 0 a))
    (h0 : f 0 = 0) (z : ℝ) : f (invQ f a z) = max 0 (min z (f a)) := by
  have hfa := invQ_fa_pos ha hm h0
  unfold invQ
  split_ifs with h1 h2
  · rw [h0, max_eq_left (min_le_of_left_le h1)]
  · rw [min_eq_right h2, max_eq_right hfa.le]
  · rw [Function.invFunOn_eq
      (invQ_exists_eq ha.le hc h0 ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩),
      min_eq_left (not_le.mp h2).le, max_eq_right (not_le.mp h1).le]

/-- Nosal and Rocheteau (2011), Ch 4, pp. 80 and 83: `f(f⁻¹(z)) = z` for `z ∈ [0, f(a)]`. -/
theorem f_invQ_of_mem (ha : 0 < a) (hm : StrictMonoOn f (Set.Icc 0 a))
    (hc : ContinuousOn f (Set.Icc 0 a)) (h0 : f 0 = 0) {z : ℝ} (hz : z ∈ Set.Icc 0 (f a)) :
    f (invQ f a z) = z := by
  rw [f_invQ ha hm hc h0, min_eq_left hz.2, max_eq_right hz.1]

/-- Nosal and Rocheteau (2011), Ch 4, pp. 80 and 83: `f⁻¹(f(x)) = x` for `x ∈ [0, a]`. -/
theorem invQ_f (ha : 0 < a) (hm : StrictMonoOn f (Set.Icc 0 a)) (hc : ContinuousOn f (Set.Icc 0 a))
    (h0 : f 0 = 0) {x : ℝ} (hx : x ∈ Set.Icc 0 a) : invQ f a (f x) = x := by
  have hfx : f x ∈ Set.Icc 0 (f a) := by
    refine ⟨?_, hm.monotoneOn hx ⟨ha.le, le_rfl⟩ hx.2⟩
    rw [← h0]
    exact hm.monotoneOn ⟨le_rfl, ha.le⟩ hx hx.1
  exact hm.injOn (invQ_mem ha hc h0 _) hx (f_invQ_of_mem ha hm hc h0 hfx)

/-- Nosal and Rocheteau (2011), Ch 4, pp. 80 and 83: `invQ f a z = a` for `z ≥ f(a)`. -/
theorem invQ_of_le (ha : 0 < a) (hm : StrictMonoOn f (Set.Icc 0 a)) (h0 : f 0 = 0) {z : ℝ}
    (hz : f a ≤ z) : invQ f a z = a := by
  have hfa := invQ_fa_pos ha hm h0
  have hz0 : ¬ z ≤ 0 := not_le.mpr (hfa.trans_le hz)
  simp only [invQ, hz0, hz, ↓reduceIte]

/-- Nosal and Rocheteau (2011), Ch 4, pp. 80 and 83: the quantity is nondecreasing in real
balances. -/
theorem invQ_monotone (ha : 0 < a) (hm : StrictMonoOn f (Set.Icc 0 a))
    (hc : ContinuousOn f (Set.Icc 0 a)) (h0 : f 0 = 0) : Monotone (invQ f a) := by
  intro z₁ z₂ h
  by_contra hlt
  have hl := hm (invQ_mem ha hc h0 z₂) (invQ_mem ha hc h0 z₁) (not_le.mp hlt)
  rw [f_invQ ha hm hc h0, f_invQ ha hm hc h0] at hl
  have : max 0 (min z₁ (f a)) ≤ max 0 (min z₂ (f a)) := max_le_max le_rfl (min_le_min h le_rfl)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, pp. 80 and 83: the quantity is strictly increasing in real
balances on `[0, f(a)]`. -/
theorem invQ_strictMonoOn (ha : 0 < a) (hm : StrictMonoOn f (Set.Icc 0 a))
    (hc : ContinuousOn f (Set.Icc 0 a)) (h0 : f 0 = 0) :
    StrictMonoOn (invQ f a) (Set.Icc 0 (f a)) := by
  intro z₁ h₁ z₂ h₂ h
  refine lt_of_le_of_ne (invQ_monotone ha hm hc h0 h.le) fun he => ?_
  have := congrArg f he
  rw [f_invQ_of_mem ha hm hc h0 h₁, f_invQ_of_mem ha hm hc h0 h₂] at this
  exact h.ne this

/-- Nosal and Rocheteau (2011), Ch 4, pp. 80 and 83: the quantity is a continuous function of
real balances (a monotone function `invQ z + (z − clamp z)` is onto `ℝ`, hence continuous). -/
theorem invQ_continuous (ha : 0 < a) (hm : StrictMonoOn f (Set.Icc 0 a))
    (hc : ContinuousOn f (Set.Icc 0 a)) (h0 : f 0 = 0) : Continuous (invQ f a) := by
  have hfa := invQ_fa_pos ha hm h0
  set k : ℝ → ℝ := fun z => min z 0 + max (z - f a) 0 with hk
  have hkeq : ∀ z, z - max 0 (min z (f a)) = k z := by
    intro z
    simp only [hk]
    rcases le_total z 0 with h1 | h1
    · rw [min_eq_left (h1.trans hfa.le), max_eq_left h1, min_eq_left h1,
        max_eq_right (by linarith)]
      ring
    · rcases le_total z (f a) with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1, min_eq_right h1, max_eq_right (by linarith)]
        ring
      · rw [min_eq_right h2, max_eq_right hfa.le, min_eq_right h1, max_eq_left (by linarith)]
        ring
  have hkm : Monotone k := fun x y h =>
    add_le_add (min_le_min h le_rfl) (max_le_max (by linarith) le_rfl)
  have hkc : Continuous k := (continuous_id.min continuous_const).add
    ((continuous_id.sub continuous_const).max continuous_const)
  have hgm : Monotone (fun z => invQ f a z + k z) := (invQ_monotone ha hm hc h0).add hkm
  have hgs : Function.Surjective (fun z => invQ f a z + k z) := by
    intro y
    rcases le_total y 0 with h1 | h1
    · refine ⟨y, ?_⟩
      have h1' : invQ f a y = 0 := by simp only [invQ, h1, ↓reduceIte]
      simp only [h1', hk, min_eq_left h1, max_eq_right (by linarith : y - f a ≤ 0)]
      ring
    · rcases le_total y a with h2 | h2
      · refine ⟨f y, ?_⟩
        have hy : y ∈ Set.Icc 0 a := ⟨h1, h2⟩
        have hfy : f y ∈ Set.Icc 0 (f a) := by
          refine ⟨?_, hm.monotoneOn hy ⟨ha.le, le_rfl⟩ h2⟩
          rw [← h0]
          exact hm.monotoneOn ⟨le_rfl, ha.le⟩ hy h1
        simp only [invQ_f ha hm hc h0 hy, ← hkeq, min_eq_left hfy.2, max_eq_right hfy.1]
        ring
      · refine ⟨f a + (y - a), ?_⟩
        change invQ f a (f a + (y - a)) + k (f a + (y - a)) = y
        rw [invQ_of_le ha hm h0 (by linarith : f a ≤ f a + (y - a))]
        simp only [hk, min_eq_right (by linarith : (0 : ℝ) ≤ f a + (y - a)),
          max_eq_left (by linarith : (0 : ℝ) ≤ f a + (y - a) - f a)]
        ring
  have hg := hgm.continuous_of_surjective hgs
  refine (hg.sub hkc).congr fun z => ?_
  simp only [Pi.sub_apply]
  ring

end Inverse

open Inverse

/-! ### The proportional bargaining problem (4.34)–(4.40) -/

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 4, (4.40), p. 83: the real payment of the proportional
solution, `z_θ(q) = θ c(q) + (1 − θ) u(q)`. -/
def zP (θ q : ℝ) : ℝ := θ * P.c q + (1 - θ) * P.u q

/-- Nosal and Rocheteau (2011), Ch 4, (4.38)–(4.40), p. 83: the proportional quantity bought
with real balances `z`: `q*` if `z ≥ z_θ(q*)`, `z_θ⁻¹(z)` otherwise. -/
noncomputable def qP (θ z : ℝ) : ℝ := invQ (zP P θ) P.qstar z

/-- Nosal and Rocheteau (2011), Ch 4, (4.34), p. 82: the buyer's surplus under proportional
bargaining, `θ (u(q(z)) − c(q(z)))`. -/
noncomputable def propSb (θ z : ℝ) : ℝ := θ * P.surplus (qP P θ z)

variable {P} {θ : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, (4.40), p. 83: `z_θ(0) = 0`. -/
theorem zP_zero (θ : ℝ) : zP P θ 0 = 0 := by simp [zP, P.u_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), Ch 4, (4.40), p. 83, and Ch 2, p. 26: `z_θ(q*)` is the
unconstrained Nash payment `(1 − θ) u(q*) + θ c(q*)`. -/
theorem zP_qstar (θ : ℝ) : zP P θ P.qstar = nashPayment P θ := by
  unfold zP nashPayment
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.34), p. 82: the buyer's surplus at payment `z_θ(q)`
is `θ (u(q) − c(q))`. -/
theorem u_sub_zP (θ q : ℝ) : P.u q - zP P θ q = θ * P.surplus q := by
  unfold zP DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.40), p. 83: for `θ ∈ [0, 1]`, `z_θ` is strictly
increasing on `[0, ∞)`. -/
theorem zP_strictMonoOn (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : StrictMonoOn (zP P θ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hc := P.c_strictMonoOn hx hy hxy
  have hu := P.u_strictMonoOn hx hy hxy
  unfold zP
  rcases h0.lt_or_eq with hθ | hθ
  · nlinarith
  · subst hθ
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.40), p. 83: `z_θ` is continuous on `[0, ∞)`. -/
theorem zP_continuousOn (θ : ℝ) : ContinuousOn (zP P θ) (Set.Ici 0) :=
  (continuousOn_const.mul P.c_continuousOn).add (continuousOn_const.mul P.u_continuousOn)

/-- Nosal and Rocheteau (2011), Ch 4, (4.36), p. 83: on `[0, q*]` (where `c ≤ u`), the payment
lies between the seller's cost and the buyer's utility. -/
theorem c_le_zP_le_u (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 ≤ q) (hqs : q ≤ P.qstar) :
    P.c q ≤ zP P θ q ∧ zP P θ q ≤ P.u q := by
  have := c_le_u_of_le_qstar hq hqs
  unfold zP
  constructor <;> nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.40), p. 83: `z_θ(q*) > 0`. -/
theorem zP_qstar_pos (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : 0 < zP P θ P.qstar := by
  have := zP_strictMonoOn (P := P) h0 h1 (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr P.qstar_pos.le) P.qstar_pos
  rwa [zP_zero] at this

/-- Nosal and Rocheteau (2011), Ch 4, (4.40), p. 83: `z_θ` restricted to `[0, q*]`. -/
theorem zP_strictMonoOn_Icc (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    StrictMonoOn (zP P θ) (Set.Icc 0 P.qstar) :=
  (zP_strictMonoOn h0 h1).mono Set.Icc_subset_Ici_self

/-- Nosal and Rocheteau (2011), Ch 4, (4.40), p. 83: continuity of `z_θ` on `[0, q*]`. -/
theorem zP_continuousOn_Icc (θ : ℝ) : ContinuousOn (zP P θ) (Set.Icc 0 P.qstar) :=
  (zP_continuousOn θ).mono Set.Icc_subset_Ici_self

/-- Nosal and Rocheteau (2011), Ch 4, (4.38)–(4.39), p. 83: `0 ≤ q(z) ≤ q*`. -/
theorem qP_mem (θ z : ℝ) : qP P θ z ∈ Set.Icc 0 P.qstar :=
  invQ_mem P.qstar_pos (zP_continuousOn_Icc θ) (zP_zero θ) z

/-- Nosal and Rocheteau (2011), Ch 4, (4.40), p. 83: the payment `z_θ(q(z))` equals
`min(z, z_θ(q*))` for `z ≥ 0`. -/
theorem zP_qP (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    zP P θ (qP P θ z) = min z (zP P θ P.qstar) := by
  rw [qP, f_invQ P.qstar_pos (zP_strictMonoOn_Icc h0 h1) (zP_continuousOn_Icc θ) (zP_zero θ),
    max_eq_right (le_min hz (zP_qstar_pos h0 h1).le)]

/-- Nosal and Rocheteau (2011), Ch 4, (4.40), p. 83: when (4.39) binds, `z = z_θ(q(z))`. -/
theorem zP_qP_of_le (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z) (hzb : z ≤ zP P θ P.qstar) :
    zP P θ (qP P θ z) = z := by
  rw [zP_qP h0 h1 hz, min_eq_left hzb]

/-- Nosal and Rocheteau (2011), Ch 4, (4.38)–(4.39), p. 83: `q(z) = q*` for `z ≥ z_θ(q*)`. -/
theorem qP_of_le (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {z : ℝ} (hz : zP P θ P.qstar ≤ z) :
    qP P θ z = P.qstar :=
  invQ_of_le P.qstar_pos (zP_strictMonoOn_Icc h0 h1) (zP_zero θ) hz

/-- Nosal and Rocheteau (2011), Ch 4, (4.40), p. 83: `q(z_θ(q)) = q` for `q ∈ [0, q*]`. -/
theorem qP_zP (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) :
    qP P θ (zP P θ q) = q :=
  invQ_f P.qstar_pos (zP_strictMonoOn_Icc h0 h1) (zP_continuousOn_Icc θ) (zP_zero θ) hq

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: `q(z)` is nondecreasing in real balances. -/
theorem qP_monotone (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Monotone (qP P θ) :=
  invQ_monotone P.qstar_pos (zP_strictMonoOn_Icc h0 h1) (zP_continuousOn_Icc θ) (zP_zero θ)

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: `q(z)` is continuous in real balances. -/
theorem qP_continuous (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Continuous (qP P θ) :=
  invQ_continuous P.qstar_pos (zP_strictMonoOn_Icc h0 h1) (zP_continuousOn_Icc θ) (zP_zero θ)

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: `q(z)` is strictly increasing on `[0, z_θ(q*)]`. -/
theorem qP_strictMonoOn (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    StrictMonoOn (qP P θ) (Set.Icc 0 (zP P θ P.qstar)) :=
  invQ_strictMonoOn P.qstar_pos (zP_strictMonoOn_Icc h0 h1) (zP_continuousOn_Icc θ) (zP_zero θ)

/-- Nosal and Rocheteau (2011), Ch 4, (4.35)–(4.37), p. 83: the constraints of the proportional
problem with real balances `z`: `q ≥ 0`, the split constraint (4.36) and `y ≤ z` (4.37). -/
def PropFeasible (P : DMPrefs) (θ z q y : ℝ) : Prop := 0 ≤ q ∧ propConstraint P θ q y ∧ y ≤ z

/-- Nosal and Rocheteau (2011), Ch 4, (4.38)–(4.39), p. 83: substituting (4.36), a feasible pair
has `y = z_θ(q)`, buyer surplus `θ (u(q) − c(q))` and satisfies `z_θ(q) ≤ z`; conversely
every `q ≥ 0` with `z_θ(q) ≤ z` gives the feasible pair `(q, z_θ(q))`. -/
theorem prop_problem_iff (P : DMPrefs) (θ z q y : ℝ) :
    PropFeasible P θ z q y ↔ 0 ≤ q ∧ y = zP P θ q ∧ zP P θ q ≤ z := by
  unfold PropFeasible
  rw [propConstraint_iff]
  have he : (1 - θ) * P.u q + θ * P.c q = zP P θ q := by unfold zP; ring
  rw [he]
  constructor
  · rintro ⟨hq, rfl, hy⟩
    exact ⟨hq, rfl, hy⟩
  · rintro ⟨hq, rfl, hy⟩
    exact ⟨hq, rfl, hy⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.35)–(4.40), pp. 82–83: for `θ ∈ (0, 1]` and `z ≥ 0`,
`(q(z), z_θ(q(z)))` solves the proportional problem. -/
theorem prop_isMaxOn (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    PropFeasible P θ z (qP P θ z) (zP P θ (qP P θ z)) ∧
      ∀ q y, PropFeasible P θ z q y → P.u q - y ≤ P.u (qP P θ z) - zP P θ (qP P θ z) := by
  have hm := qP_mem (P := P) θ z
  refine ⟨(prop_problem_iff P θ z _ _).mpr ⟨hm.1, rfl, by
    rw [zP_qP h0.le h1 hz]; exact min_le_left _ _⟩, fun q y hf => ?_⟩
  obtain ⟨hq, rfl, hqz⟩ := (prop_problem_iff P θ z q y).mp hf
  rw [u_sub_zP, u_sub_zP]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  rcases le_or_gt (zP P θ P.qstar) z with hzb | hzb
  · rw [qP_of_le h0.le h1 hzb]
    exact P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
  · have hqs : q < P.qstar := by
      by_contra hle
      have := (zP_strictMonoOn (P := P) h0.le h1).monotoneOn (Set.mem_Ici.mpr P.qstar_pos.le)
        (Set.mem_Ici.mpr hq) (not_lt.mp hle)
      linarith
    have hqle : q ≤ qP P θ z := by
      rw [← qP_zP h0.le h1 ⟨hq, hqs.le⟩]
      exact qP_monotone h0.le h1 hqz
    exact P.surplus_strictMonoOn.monotoneOn ⟨hq, hqs.le⟩ hm hqle

/-- Nosal and Rocheteau (2011), Ch 4, (4.35)–(4.40), pp. 82–83: the proportional solution is
unique. -/
theorem prop_unique (h0 : 0 < θ) (h1 : θ ≤ 1) {z q y : ℝ}
    (hf : PropFeasible P θ z q y)
    (hmax : P.u (qP P θ z) - zP P θ (qP P θ z) ≤ P.u q - y) :
    q = qP P θ z ∧ y = zP P θ (qP P θ z) := by
  have hm := qP_mem (P := P) θ z
  obtain ⟨hq, rfl, hqz⟩ := (prop_problem_iff P θ z q y).mp hf
  rw [u_sub_zP, u_sub_zP] at hmax
  have hS : P.surplus (qP P θ z) ≤ P.surplus q := le_of_mul_le_mul_left hmax h0
  have hqq : q = qP P θ z := by
    rcases le_or_gt (zP P θ P.qstar) z with hzb | hzb
    · rw [qP_of_le h0.le h1 hzb] at hS ⊢
      by_contra hne
      exact absurd hS (not_le.mpr (P.surplus_lt_qstar hq hne))
    · have hqs : q < P.qstar := by
        by_contra hle
        have := (zP_strictMonoOn (P := P) h0.le h1).monotoneOn (Set.mem_Ici.mpr P.qstar_pos.le)
          (Set.mem_Ici.mpr hq) (not_lt.mp hle)
        linarith
      have hqle : q ≤ qP P θ z := by
        rw [← qP_zP h0.le h1 ⟨hq, hqs.le⟩]
        exact qP_monotone h0.le h1 hqz
      rcases hqle.lt_or_eq with hlt | heq
      · exact absurd hS (not_le.mpr (P.surplus_strictMonoOn ⟨hq, hqs.le⟩ hm hlt))
      · exact heq
  exact ⟨hqq, by rw [hqq]⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.39)–(4.40), p. 83: if `z ≤ z_θ(q*)` the liquidity
constraint (4.39) binds, `z_θ(q(z)) = z`; if `z > z_θ(q*)` it is slack and `q(z) = q*`. -/
theorem prop_binds_iff (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    zP P θ (qP P θ z) = z ↔ z ≤ zP P θ P.qstar := by
  rw [zP_qP h0.le h1 hz]
  exact min_eq_left_iff

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.3, pp. 82–83: proportional bargaining as a
`TradingProtocol`, for `θ ∈ [0, 1]`: `q(z)` and real payment `z_θ(q(z))`. -/
noncomputable def prop (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : TradingProtocol P where
  q := qP P θ
  d z := zP P θ (qP P θ z)
  q_nonneg z _ := (qP_mem θ z).1
  d_le _ hz := by rw [zP_qP h0 h1 hz]; exact min_le_left _ _
  seller_ir z _ := (c_le_zP_le_u h0 h1 (qP_mem θ z).1 (qP_mem θ z).2).1
  buyer_ir z _ := (c_le_zP_le_u h0 h1 (qP_mem θ z).1 (qP_mem θ z).2).2

/-- Nosal and Rocheteau (2011), Ch 4, (4.34), p. 82: the buyer's surplus of the protocol `prop`
is `θ (u − c)(q(z))`. -/
theorem prop_Sb (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (z : ℝ) : (prop (P := P) h0 h1).Sb z = propSb P θ z :=
  u_sub_zP θ _

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: proportional bargaining is satiated at
`z_θ(q*)`. -/
theorem prop_satiates (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (prop (P := P) h0 h1).SatiatesAt (zP P θ P.qstar) := fun z hz => by
  change qP P θ z = P.qstar ∧ zP P θ (qP P θ z) = zP P θ (qP P θ (zP P θ P.qstar))
  rw [qP_of_le h0 h1 hz, qP_of_le h0 h1 le_rfl]
  exact ⟨rfl, rfl⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: the proportional terms of trade are monotone and
continuous in real balances. -/
theorem prop_qMonotone_termsContinuous (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (prop (P := P) h0 h1).QMonotone ∧ (prop (P := P) h0 h1).TermsContinuous := by
  refine ⟨(qP_monotone h0 h1).monotoneOn _, (qP_continuous h0 h1).continuousOn, ?_⟩
  exact (zP_continuousOn θ).comp (qP_continuous h0 h1).continuousOn
    (fun z _ => Set.mem_Ici.mpr (qP_mem θ z).1)

/-! ### Shape of the proportional surplus -/

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: on `[0, z_θ(q*)]` the buyer's surplus is
`u(q(z)) − z`. -/
theorem propSb_eq (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z) (hzb : z ≤ zP P θ P.qstar) :
    propSb P θ z = P.u (qP P θ z) - z := by
  rw [propSb, ← u_sub_zP, zP_qP_of_le h0 h1 hz hzb]

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: "with proportional bargaining, the buyer's surplus is
strictly increasing in his real balances, until the match output `q*` is achieved". -/
theorem propSb_strictMonoOn (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictMonoOn (propSb P θ) (Set.Icc 0 (zP P θ P.qstar)) := by
  intro x hx y hy hxy
  have hq := qP_strictMonoOn (P := P) h0.le h1 hx hy hxy
  have := P.surplus_strictMonoOn (qP_mem θ x) (qP_mem θ y) hq
  unfold propSb
  exact mul_lt_mul_of_pos_left this h0

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: the proportional surplus is constant, `θ Δ*`,
beyond `z_θ(q*)`. -/
theorem propSb_of_le (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {z : ℝ} (hz : zP P θ P.qstar ≤ z) :
    propSb P θ z = θ * P.surplus P.qstar := by
  rw [propSb, qP_of_le h0 h1 hz]

/-- Nosal and Rocheteau (2011), Ch 4, pp. 83–84: for `θ ∈ (0, 1]` the proportional surplus is
strictly concave on `[0, z_θ(q*)]` (derivative-free: from strict concavity of `u` and convexity
of `c`). -/
theorem propSb_strictConcaveOn (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictConcaveOn ℝ (Set.Icc 0 (zP P θ P.qstar)) (propSb P θ) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hmem := (convex_Icc (0 : ℝ) (zP P θ P.qstar)) hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hmem ⊢
  rw [propSb_eq h0.le h1 hx.1 hx.2, propSb_eq h0.le h1 hy.1 hy.2,
    propSb_eq h0.le h1 hmem.1 hmem.2]
  set q₁ := qP P θ x
  set q₂ := qP P θ y
  set qm := qP P θ (a * x + b * y)
  have hq₁ := qP_mem (P := P) θ x
  have hq₂ := qP_mem (P := P) θ y
  have hqm := qP_mem (P := P) θ (a * x + b * y)
  have hz₁ : zP P θ q₁ = x := zP_qP_of_le h0.le h1 hx.1 hx.2
  have hz₂ : zP P θ q₂ = y := zP_qP_of_le h0.le h1 hy.1 hy.2
  have hzm : zP P θ qm = a * x + b * y := zP_qP_of_le h0.le h1 hmem.1 hmem.2
  have hne : q₁ ≠ q₂ := fun h => hxy (by rw [← hz₁, ← hz₂, h])
  -- the convex combination of the quantities and of the utilities
  set w := a * P.u q₁ + b * P.u q₂
  have hq' : a * q₁ + b * q₂ ∈ Set.Ici (0 : ℝ) := by
    have := hq₁.1; have := hq₂.1; exact Set.mem_Ici.mpr (by positivity)
  have hu' : w < P.u (a * q₁ + b * q₂) := by
    have := P.u_strictConcaveOn.2 (Set.mem_Ici.mpr hq₁.1) (Set.mem_Ici.mpr hq₂.1) hne ha hb hab
    simpa only [smul_eq_mul] using this
  have hc' : P.c (a * q₁ + b * q₂) ≤ a * P.c q₁ + b * P.c q₂ := by
    have := P.c_convexOn.2 (Set.mem_Ici.mpr hq₁.1) (Set.mem_Ici.mpr hq₂.1) ha.le hb.le hab
    simpa only [smul_eq_mul] using this
  -- a quantity `q̃` with `u(q̃) = w` (intermediate value theorem)
  set m := min q₁ q₂
  have hm0 : 0 ≤ m := le_min hq₁.1 hq₂.1
  have hmle : m ≤ a * q₁ + b * q₂ := by
    have := min_le_left q₁ q₂; have := min_le_right q₁ q₂
    have : a * m + b * m = m := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hum : P.u m ≤ w := by
    have h1' := P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hm0) (Set.mem_Ici.mpr hq₁.1)
      (min_le_left q₁ q₂)
    have h2' := P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hm0) (Set.mem_Ici.mpr hq₂.1)
      (min_le_right q₁ q₂)
    have : a * P.u m + b * P.u m = P.u m := by rw [← add_mul, hab, one_mul]
    nlinarith
  obtain ⟨qt, hqt, hut⟩ := intermediate_value_Icc hmle
    (P.u_continuousOn.mono fun t ht => Set.mem_Ici.mpr (hm0.trans ht.1)) ⟨hum, hu'.le⟩
  have hqt0 : 0 ≤ qt := hm0.trans hqt.1
  have hqtlt : qt < a * q₁ + b * q₂ := by
    rcases hqt.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hut; linarith
  have hct : P.c qt < P.c (a * q₁ + b * q₂) :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hqt0) hq' hqtlt
  have hzt : zP P θ qt < a * x + b * y := by
    rw [← hz₁, ← hz₂]
    unfold zP
    rw [hut]
    have : θ * P.c qt < θ * (a * P.c q₁ + b * P.c q₂) :=
      mul_lt_mul_of_pos_left (hct.trans_le hc') h0
    nlinarith
  have hqtm : qt < qm := by
    by_contra hle
    have := (zP_strictMonoOn (P := P) h0.le h1).monotoneOn (Set.mem_Ici.mpr hqm.1)
      (Set.mem_Ici.mpr hqt0) (not_lt.mp hle)
    linarith
  have hfin : w < P.u qm := by
    rw [← hut]
    exact P.u_strictMonoOn (Set.mem_Ici.mpr hqt0) (Set.mem_Ici.mpr hqm.1) hqtm
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, pp. 83–84: the proportional surplus has the
`SurplusShape` of the portfolio problem (`PortfolioSurplus.reduced`), with satiation at
`z_θ(q*)`. -/
theorem propSb_surplusShape (h0 : 0 < θ) (h1 : θ ≤ 1) :
    SurplusShape (propSb P θ) (zP P θ P.qstar) where
  sat_pos := zP_qstar_pos h0.le h1
  strictConcaveOn := propSb_strictConcaveOn h0 h1
  monotoneOn := (propSb_strictMonoOn h0 h1).monotoneOn
  continuousOn := (continuous_const.mul (P.surplus_continuousOn.comp_continuous
    (qP_continuous h0.le h1) fun z => Set.mem_Ici.mpr (qP_mem θ z).1)).continuousOn
  const z hz := by rw [propSb_of_le h0.le h1 hz, propSb_of_le h0.le h1 le_rfl]

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: `S(0) = 0`. -/
theorem propSb_zero (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : propSb P θ 0 = 0 := by
  have := (prop (P := P) h0 h1).Sb_zero
  rwa [prop_Sb] at this

/-- Nosal and Rocheteau (2011), Ch 4, p. 84 (the necessary condition `θ/(1 − θ) > r/σ`): for
`θ ∈ [0, 1)` the proportional surplus is at most `θ z/(1 − θ)`. -/
theorem propSb_le (h0 : 0 ≤ θ) (h1 : θ < 1) {z : ℝ} (hz : 0 ≤ z) :
    propSb P θ z ≤ θ / (1 - θ) * z := by
  have hm := qP_mem (P := P) θ z
  have hzq : zP P θ (qP P θ z) ≤ z := by rw [zP_qP h0 h1.le hz]; exact min_le_left _ _
  have hc := P.c_nonneg hm.1
  have hu := P.u_nonneg hm.1
  have h1' : 0 < 1 - θ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1']
  unfold propSb DMPrefs.surplus
  unfold zP at hzq
  have key : (P.u (qP P θ z) - P.c (qP P θ z)) * (1 - θ) ≤ z := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key h0]

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: for `θ ∈ [0, 1)` the proportional surplus is not a
`DemandShape` (its Inada condition `S(z)/z → ∞` fails since `S(z)/z ≤ θ/(1 − θ)`): the generic
money-demand results (`MoneyDemand.existsUnique_isMaxOn`) for `DemandShape` surpluses do not
apply, and money may not be valued. -/
theorem not_demandShape (h0 : 0 ≤ θ) (h1 : θ < 1) (zbar : ℝ) :
    ¬ DemandShape (propSb P θ) zbar := by
  intro h
  obtain ⟨z, hz1, hz2⟩ :=
    ((h.inada.eventually_gt_atTop (θ / (1 - θ))).and self_mem_nhdsWithin).exists
  have hz : (0 : ℝ) < z := hz2
  have := propSb_le (P := P) h0 h1 hz.le
  rw [lt_div_iff₀ hz] at hz1
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 84, and Ch 2, p. 36: for `θ = 1` the proportional
quantity is the take-it-or-leave-it quantity, `q(z) = min(q*, c⁻¹(z))`. -/
theorem qP_one {z : ℝ} (hz : 0 ≤ z) : qP P 1 z = tq P z := by
  have hzP : ∀ q, zP P 1 q = P.c q := fun q => by unfold zP; ring
  rcases le_or_gt (P.c P.qstar) z with h | h
  · rw [qP_of_le zero_le_one le_rfl (by rw [hzP]; exact h), tq_of_le h]
  · rw [tq_of_lt h]
    have hm : P.cinv z ∈ Set.Icc 0 P.qstar :=
      ⟨P.cinv_nonneg z, ((P.cinv_lt_iff hz P.qstar_pos.le).mpr h).le⟩
    have := qP_zP (P := P) zero_le_one le_rfl hm
    rwa [hzP, P.c_cinv hz] at this

/-- Nosal and Rocheteau (2011), Ch 4, p. 84, and Ch 2, p. 36: for `θ = 1` the proportional
surplus is the take-it-or-leave-it surplus on `[0, ∞)`. -/
theorem propSb_one {z : ℝ} (hz : 0 ≤ z) : propSb P 1 z = tS P z := by
  rw [propSb, one_mul, qP_one hz, tS_eq_surplus]

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: for `θ = 1` the proportional surplus is a
`DemandShape` (it is the take-it-or-leave-it surplus). -/
theorem propSb_one_demandShape : DemandShape (propSb P 1) (P.c P.qstar) where
  zbar_pos := zbar_pos P
  map_zero := by rw [propSb_one le_rfl]; exact tS_demandShape.map_zero
  continuousOn := tS_demandShape.continuousOn.congr fun z hz => propSb_one hz.1
  strictConcaveOn := tS_demandShape.strictConcaveOn.congr fun z hz => (propSb_one hz.1).symm
  eq_of_le z hz := by
    rw [propSb_one ((zbar_pos P).le.trans hz), propSb_one (zbar_pos P).le]
    exact tS_demandShape.eq_of_le z hz
  inada := by
    refine (tS_demandShape (P := P)).inada.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    rw [propSb_one hz.le]

/-! ### Money demand (4.41)–(4.43) -/

/-- Nosal and Rocheteau (2011), Ch 4, (4.41), p. 84: the buyer's objective in terms of `q`,
`−r z_θ(q) + σ θ (u(q) − c(q))`. -/
def propObj (P : DMPrefs) (θ σ r q : ℝ) : ℝ := -r * zP P θ q + σ * (θ * P.surplus q)

/-- Nosal and Rocheteau (2011), Ch 4, (4.31) and (4.41), pp. 81 and 84: (4.31) with the
proportional payment is (4.41). -/
theorem propObj_eq_431 (θ σ r q : ℝ) :
    -r * zP P θ q + σ * (P.u q - zP P θ q) = propObj P θ σ r q := by
  rw [u_sub_zP, propObj]

/-- Nosal and Rocheteau (2011), Ch 4, (4.41)–(4.42), p. 84: the identity
`−r z_θ(q) + σθ(u − c) = [σθ − r(1 − θ)] u(q) − (r + σ) θ c(q)`. -/
theorem propObj_eq_442 (θ σ r q : ℝ) :
    propObj P θ σ r q = (σ * θ - r * (1 - θ)) * P.u q - (r + σ) * θ * P.c q := by
  unfold propObj zP DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: for `σ > 0`, `r ≥ 0` and `θ ∈ [0, 1)`,
`σθ − r(1 − θ) > 0 ↔ θ/(1 − θ) > r/σ ↔ θ > r/(σ + r)`. -/
theorem wedge_pos_iff {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) (h1 : θ < 1) :
    (0 < σ * θ - r * (1 - θ) ↔ r / σ < θ / (1 - θ)) ∧
      (0 < σ * θ - r * (1 - θ) ↔ r / (σ + r) < θ) := by
  have h1' : 0 < 1 - θ := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hσ h1']
    constructor <;> intro h <;> linarith
  · rw [div_lt_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: if `σθ − r(1 − θ) ≤ 0` (`θ/(1 − θ) ≤ r/σ`), with
`θ, σ > 0` and `r ≥ 0`, then `q = 0` is the unique solution of (4.41): money is not valued. -/
theorem propObj_isMaxOn_zero {σ r : ℝ} (h0 : 0 < θ) (hσ : 0 < σ) (hr : 0 ≤ r)
    (hA : σ * θ - r * (1 - θ) ≤ 0) :
    IsMaxOn (propObj P θ σ r) (Set.Ici 0) 0 ∧
      ∀ q, 0 ≤ q → IsMaxOn (propObj P θ σ r) (Set.Ici 0) q → q = 0 := by
  have hB : 0 < (r + σ) * θ := by positivity
  have hval : ∀ q, 0 < q → propObj P θ σ r q < 0 := by
    intro q hq
    rw [propObj_eq_442]
    have := P.u_pos hq
    have := P.c_pos hq
    nlinarith
  have h00 : propObj P θ σ r 0 = 0 := by rw [propObj_eq_442, P.u_zero, P.c_zero]; ring
  refine ⟨fun q (hq : 0 ≤ q) => ?_, fun q hq hmax => ?_⟩
  · change propObj P θ σ r q ≤ propObj P θ σ r 0
    rcases hq.lt_or_eq with h | h
    · rw [h00]; exact (hval q h).le
    · rw [← h]
  · by_contra hne
    have h1 := hmax (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    change propObj P θ σ r 0 ≤ propObj P θ σ r q at h1
    have := hval q (lt_of_le_of_ne hq (Ne.symm hne))
    linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.43), p. 84: the proportional money-demand quantity: the
take-it-or-leave-it quantity at `σ = 1` and nominal rate `r/(σθ − r(1 − θ))`. -/
noncomputable def qProp (P : DMPrefs) (θ σ r : ℝ) : ℝ := qD P 1 (r / (σ * θ - r * (1 - θ)))

variable {σ r : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, (4.43), p. 84: `0 < q < q*`. -/
theorem qProp_mem (hS : P.Smooth) (hr : 0 < r) (hA : 0 < σ * θ - r * (1 - θ)) :
    qProp P θ σ r ∈ Set.Ioo 0 P.qstar :=
  (qD_mem hS one_pos (div_pos hr hA)).1

/-- Nosal and Rocheteau (2011), Ch 4, (4.42)–(4.43), p. 84: at the solution,
`u'(q)/c'(q) = θ(σ + r)/(σθ − r(1 − θ))`. -/
theorem ratio_qProp (hS : P.Smooth) (hr : 0 < r) (hA : 0 < σ * θ - r * (1 - θ)) :
    ratio P (qProp P θ σ r) = (r + σ) * θ / (σ * θ - r * (1 - θ)) := by
  rw [qProp, ratio_qD hS one_pos (div_pos hr hA)]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.42), p. 84: for `σθ − r(1 − θ) > 0` and `θ > 0` the
objective (4.42) is strictly concave on `[0, ∞)`. -/
theorem propObj_strictConcaveOn (h0 : 0 < θ) (hσ : 0 < σ) (hr : 0 ≤ r)
    (hA : 0 < σ * θ - r * (1 - θ)) : StrictConcaveOn ℝ (Set.Ici 0) (propObj P θ σ r) := by
  have hB : 0 ≤ (r + σ) * θ := by positivity
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hu := P.u_strictConcaveOn.2 hx hy hxy ha hb hab
  have hc := P.c_convexOn.2 hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hu hc ⊢
  rw [propObj_eq_442, propObj_eq_442, propObj_eq_442]
  have h1 := mul_lt_mul_of_pos_left hu hA
  have h2 := mul_le_mul_of_nonneg_left hc hB
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.42), p. 84: the derivative of (4.42) at `q > 0`. -/
theorem hasDerivAt_propObj (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (propObj P θ σ r)
      ((σ * θ - r * (1 - θ)) * deriv P.u q - (r + σ) * θ * deriv P.c q) q := by
  have h := (((hS.u_differentiableAt q hq).hasDerivAt.const_mul (σ * θ - r * (1 - θ))).sub
    ((hS.c_differentiableAt q hq).hasDerivAt.const_mul ((r + σ) * θ)))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  rw [propObj_eq_442]
  rfl

/-- Nosal and Rocheteau (2011), Ch 4, (4.42)–(4.43), p. 84: for `r > 0`, `θ ∈ (0, 1]` and
`θ/(1 − θ) > r/σ`, `qProp` solves (4.41)–(4.42). -/
theorem propObj_isMaxOn (hS : P.Smooth) (h0 : 0 < θ) (hσ : 0 < σ) (hr : 0 < r)
    (hA : 0 < σ * θ - r * (1 - θ)) :
    IsMaxOn (propObj P θ σ r) (Set.Ici 0) (qProp P θ σ r) := by
  have hm := qProp_mem (θ := θ) (σ := σ) hS hr hA
  set q := qProp P θ σ r
  have hd := hasDerivAt_propObj (θ := θ) (σ := σ) (r := r) hS hm.1
  have hzero : (σ * θ - r * (1 - θ)) * deriv P.u q - (r + σ) * θ * deriv P.c q = 0 := by
    have hR := ratio_qProp (θ := θ) (σ := σ) hS hr hA
    have hc := hS.deriv_c_pos hm.1
    rw [ratio, div_eq_div_iff hc.ne' hA.ne'] at hR
    linarith
  rw [hzero] at hd
  have hconc := (propObj_strictConcaveOn (P := P) h0 hσ hr.le hA).concaveOn
  intro y (hy : 0 ≤ y)
  change propObj P θ σ r y ≤ propObj P θ σ r q
  have hqm : q ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hm.1.le
  rcases lt_trichotomy y q with h | h | h
  · have hs := hconc.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hy) hqm h hd
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith
  · rw [h]
  · have hs := hconc.slope_le_of_hasDerivAt hqm (Set.mem_Ici.mpr hy) h hd
    rw [slope_def_field] at hs
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: the solution of (4.41)–(4.42) is unique. -/
theorem propObj_isMaxOn_unique (hS : P.Smooth) (h0 : 0 < θ) (hσ : 0 < σ) (hr : 0 < r)
    (hA : 0 < σ * θ - r * (1 - θ)) {q : ℝ} (hq : 0 ≤ q)
    (hmax : IsMaxOn (propObj P θ σ r) (Set.Ici 0) q) : q = qProp P θ σ r :=
  (propObj_strictConcaveOn h0 hσ hr.le hA).eq_of_isMaxOn hmax
    (propObj_isMaxOn hS h0 hσ hr hA) (Set.mem_Ici.mpr hq)
    (Set.mem_Ici.mpr (qProp_mem hS hr hA).1.le)

/-- Nosal and Rocheteau (2011), Ch 4, (4.43), p. 84: the first-order condition
`(u'(q) − c'(q))/z_θ'(q) = r/(θσ)`, with `z_θ' = θ c' + (1 − θ) u'`. -/
theorem prop_foc_443 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ) (hr : 0 < r)
    (hA : 0 < σ * θ - r * (1 - θ)) :
    (deriv P.u (qProp P θ σ r) - deriv P.c (qProp P θ σ r)) /
      (θ * deriv P.c (qProp P θ σ r) + (1 - θ) * deriv P.u (qProp P θ σ r)) = r / (θ * σ) := by
  have hm := qProp_mem (θ := θ) (σ := σ) hS hr hA
  have hR := ratio_qProp (θ := θ) (σ := σ) hS hr hA
  have hc := hS.deriv_c_pos hm.1
  have hu := hS.deriv_u_pos hm.1
  rw [ratio, div_eq_div_iff hc.ne' hA.ne'] at hR
  have hden : 0 < θ * deriv P.c (qProp P θ σ r) + (1 - θ) * deriv P.u (qProp P θ σ r) := by
    have : 0 ≤ (1 - θ) * deriv P.u (qProp P θ σ r) := mul_nonneg (by linarith) hu.le
    have : 0 < θ * deriv P.c (qProp P θ σ r) := mul_pos h0 hc
    linarith
  rw [div_eq_div_iff hden.ne' (by positivity)]
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.32) and p. 84 ("the first-order condition to (4.42) is
given by (4.32)"): `u'(q)/z_θ'(q) = 1 + r/σ`. -/
theorem prop_foc_432 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ) (hr : 0 < r)
    (hA : 0 < σ * θ - r * (1 - θ)) :
    deriv P.u (qProp P θ σ r) /
      (θ * deriv P.c (qProp P θ σ r) + (1 - θ) * deriv P.u (qProp P θ σ r)) = 1 + r / σ := by
  have hm := qProp_mem (θ := θ) (σ := σ) hS hr hA
  have hR := ratio_qProp (θ := θ) (σ := σ) hS hr hA
  have hc := hS.deriv_c_pos hm.1
  have hu := hS.deriv_u_pos hm.1
  rw [ratio, div_eq_div_iff hc.ne' hA.ne'] at hR
  have hden : 0 < θ * deriv P.c (qProp P θ σ r) + (1 - θ) * deriv P.u (qProp P θ σ r) := by
    have : 0 ≤ (1 - θ) * deriv P.u (qProp P θ σ r) := mul_nonneg (by linarith) hu.le
    have : 0 < θ * deriv P.c (qProp P θ σ r) := mul_pos h0 hc
    linarith
  rw [div_eq_iff hden.ne']
  field_simp
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 84 ("it can be checked that `q` increases with `θ`"):
for `r, σ > 0`, `qProp` is strictly increasing in `θ` on `(r/(σ + r), 1]`, the range where money
is valued. -/
theorem qProp_strictMonoOn_theta (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) :
    StrictMonoOn (fun θ => qProp P θ σ r) (Set.Ioc (r / (σ + r)) 1) := by
  have hA : ∀ θ ∈ Set.Ioc (r / (σ + r)) 1, 0 < σ * θ - r * (1 - θ) := by
    intro θ hθ
    have h := hθ.1
    rw [div_lt_iff₀ (by linarith)] at h
    linarith
  intro θ₁ h₁ θ₂ h₂ h12
  have hA₁ := hA θ₁ h₁
  have hA₂ := hA θ₂ h₂
  have hi : r / (σ * θ₂ - r * (1 - θ₂)) < r / (σ * θ₁ - r * (1 - θ₁)) :=
    div_lt_div_of_pos_left hr hA₁ (by nlinarith)
  exact qD_strictAntiOn hS one_pos (div_pos hr hA₂) (div_pos hr hA₁) hi

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: "match output approaches `q*` as `r` approaches
zero", for every `θ > 0` and `σ > 0` (in contrast with Nash). -/
theorem tendsto_qProp (hS : P.Smooth) (h0 : 0 < θ) (hσ : 0 < σ) :
    Tendsto (fun r => qProp P θ σ r) (𝓝[>] 0) (𝓝 P.qstar) := by
  have hcont : ContinuousAt (fun r : ℝ => r / (σ * θ - r * (1 - θ))) 0 :=
    continuousAt_id.div (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
      (by simp only [zero_mul, sub_zero]; positivity)
  have hlim : Tendsto (fun r : ℝ => r / (σ * θ - r * (1 - θ))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := hcont.tendsto
      simp only [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have hc2 : ContinuousAt (fun r : ℝ => σ * θ - r * (1 - θ)) 0 :=
        continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
      have hev : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < σ * θ - r * (1 - θ) :=
        (continuousAt_const (y := (0 : ℝ))).eventually_lt hc2
          (by simp only [zero_mul, sub_zero]; positivity)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with r (hr : 0 < r) hA
      exact div_pos hr hA
  exact (tendsto_qD hS one_pos).comp hlim

/-- Nosal and Rocheteau (2011), Ch 4, p. 84, example `u = 2√q`, `c = q`: the proportional
money-demand quantity is `((σθ − r(1 − θ))/(θ(σ + r)))²`. -/
theorem qProp_sqrtLinear (h0 : 0 < θ) (hσ : 0 < σ) (hr : 0 < r)
    (hA : 0 < σ * θ - r * (1 - θ)) :
    qProp Examples.sqrtLinear θ σ r = ((σ * θ - r * (1 - θ)) / (θ * (σ + r))) ^ 2 := by
  rw [qProp, sqrtLinear_qD one_pos (div_pos hr hA)]
  congr 1
  have hθσ : θ * (σ + r) ≠ 0 := by positivity
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: with `u = 2√q`, `c = q`, `θ = 1/2`, `σ = 1`,
`r = 1/2`, the proportional money-demand quantity is `1/9` (`q* = 1`). -/
theorem qProp_sqrtLinear_half : qProp Examples.sqrtLinear (1 / 2) 1 (1 / 2) = 1 / 9 := by
  rw [qProp_sqrtLinear (by norm_num) one_pos (by norm_num) (by norm_num)]
  norm_num

/-! ### Money demand in real balances (4.30) -/

/-- Nosal and Rocheteau (2011), Ch 4, (4.30)–(4.31), p. 81: on `[0, z_θ(q*)]` the objective of
(4.30) in real balances is (4.41) at `q(z)`. -/
theorem demandObj_eq_propObj (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z)
    (hzb : z ≤ zP P θ P.qstar) :
    demandObj (propSb P θ) σ r z = propObj P θ σ r (qP P θ z) := by
  unfold demandObj propObj
  rw [zP_qP_of_le h0 h1 hz hzb]
  rfl

/-- Nosal and Rocheteau (2011), Ch 4, (4.30), p. 81: the money-demand objective is the
`PortfolioSurplus.reduced` objective. -/
theorem demandObj_eq_reduced (S : ℝ → ℝ) (σ r : ℝ) :
    demandObj S σ r = reduced r σ S := by
  funext z
  unfold demandObj reduced
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.30), pp. 81 and 84: for `r, σ > 0` and `θ ∈ (0, 1]`
the proportional money-demand problem has a unique solution. -/
theorem prop_existsUnique_demand (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ) (hr : 0 < r) :
    ∃! z, 0 ≤ z ∧ IsMaxOn (demandObj (propSb P θ) σ r) (Set.Ici 0) z := by
  rw [demandObj_eq_reduced]
  exact existsUnique_isMaxOn_reduced (propSb_surplusShape h0 h1) hr hσ

/-- Nosal and Rocheteau (2011), Ch 4, (4.30)–(4.43), pp. 81–84: for `r, σ > 0`, `θ ∈ (0, 1]`
and `θ/(1 − θ) > r/σ`, the real balances chosen are exactly `z = z_θ(qProp)`. -/
theorem prop_isMaxOn_demand_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ)
    (hr : 0 < r) (hA : 0 < σ * θ - r * (1 - θ)) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (propSb P θ) σ r) (Set.Ici 0) z ↔ z = zP P θ (qProp P θ σ r) := by
  have hm := qProp_mem (θ := θ) (σ := σ) hS hr hA
  have hzb0 : zP P θ (qProp P θ σ r) ∈ Set.Icc 0 (zP P θ P.qstar) := by
    refine ⟨?_, (zP_strictMonoOn (P := P) h0.le h1).monotoneOn (Set.mem_Ici.mpr hm.1.le)
      (Set.mem_Ici.mpr P.qstar_pos.le) hm.2.le⟩
    rw [← zP_zero (P := P) θ]
    exact (zP_strictMonoOn (P := P) h0.le h1).monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hm.1.le) hm.1.le
  have hmax : IsMaxOn (demandObj (propSb P θ) σ r) (Set.Ici 0) (zP P θ (qProp P θ σ r)) := by
    intro y (hy : 0 ≤ y)
    change demandObj (propSb P θ) σ r y ≤ demandObj (propSb P θ) σ r (zP P θ (qProp P θ σ r))
    rw [demandObj_eq_propObj h0.le h1 hzb0.1 hzb0.2, qP_zP h0.le h1 ⟨hm.1.le, hm.2.le⟩]
    have hmin : min y (zP P θ P.qstar) ∈ Set.Icc 0 (zP P θ P.qstar) :=
      ⟨le_min hy (zP_qstar_pos h0.le h1).le, min_le_right _ _⟩
    have h1' : demandObj (propSb P θ) σ r y ≤ demandObj (propSb P θ) σ r
        (min y (zP P θ P.qstar)) := by
      unfold demandObj
      rw [(propSb_surplusShape (P := P) h0 h1).eq_min (Ω := y)]
      have := min_le_left y (zP P θ P.qstar)
      nlinarith
    rw [demandObj_eq_propObj h0.le h1 hmin.1 hmin.2] at h1'
    exact h1'.trans (propObj_isMaxOn hS h0 hσ hr hA (Set.mem_Ici.mpr (qP_mem θ _).1))
  constructor
  · intro h
    obtain ⟨w, _, hw⟩ := prop_existsUnique_demand (P := P) h0 h1 hσ hr
    rw [hw z ⟨hz, h⟩, hw _ ⟨hzb0.1, hmax⟩]
  · rintro rfl
    exact hmax

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: for `r, σ > 0`, `θ ∈ (0, 1]` and
`θ/(1 − θ) ≤ r/σ`, the only solution of (4.30) is `z = 0`: money is not valued. -/
theorem prop_isMaxOn_demand_zero_iff (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ) (hr : 0 < r)
    (hA : σ * θ - r * (1 - θ) ≤ 0) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (propSb P θ) σ r) (Set.Ici 0) z ↔ z = 0 := by
  have hmax : IsMaxOn (demandObj (propSb P θ) σ r) (Set.Ici 0) 0 := by
    intro y (hy : 0 ≤ y)
    change demandObj (propSb P θ) σ r y ≤ demandObj (propSb P θ) σ r 0
    have hmin : min y (zP P θ P.qstar) ∈ Set.Icc 0 (zP P θ P.qstar) :=
      ⟨le_min hy (zP_qstar_pos h0.le h1).le, min_le_right _ _⟩
    have h1' : demandObj (propSb P θ) σ r y ≤ demandObj (propSb P θ) σ r
        (min y (zP P θ P.qstar)) := by
      unfold demandObj
      rw [(propSb_surplusShape (P := P) h0 h1).eq_min (Ω := y)]
      have := min_le_left y (zP P θ P.qstar)
      nlinarith
    rw [demandObj_eq_propObj h0.le h1 hmin.1 hmin.2] at h1'
    have hq0 : qP P θ 0 = 0 := by simp only [qP, invQ, le_refl, ↓reduceIte]
    rw [demandObj_eq_propObj h0.le h1 le_rfl (zP_qstar_pos h0.le h1).le, hq0]
    exact h1'.trans ((propObj_isMaxOn_zero h0 hσ hr.le hA).1
      (Set.mem_Ici.mpr (qP_mem θ _).1))
  constructor
  · intro h
    obtain ⟨w, _, hw⟩ := prop_existsUnique_demand (P := P) h0 h1 hσ hr
    rw [hw z ⟨hz, h⟩, hw 0 ⟨le_rfl, hmax⟩]
  · rintro rfl
    exact hmax

/-- Nosal and Rocheteau (2011), Ch 4, p. 84: "as long as `r > 0`, (4.39) will always bind": for
`σ > 0`, `θ ∈ (0, 1]` and `r ≥ 0`, the liquidity constraint binds (`z_θ(q(z)) = z`) at every
solution of (4.30) iff `r > 0`. -/
theorem prop_binds_iff_pos (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ) (hr : 0 ≤ r) :
    (∀ z, 0 ≤ z → IsMaxOn (demandObj (propSb P θ) σ r) (Set.Ici 0) z →
      zP P θ (qP P θ z) = z) ↔ 0 < r := by
  have hsh := propSb_surplusShape (P := P) h0 h1
  constructor
  · intro h
    rcases hr.lt_or_eq with hlt | heq
    · exact hlt
    exfalso
    subst heq
    set zb := zP P θ P.qstar
    have hmax : IsMaxOn (demandObj (propSb P θ) σ 0) (Set.Ici 0) (zb + 1) := by
      rw [demandObj_eq_reduced]
      exact (isMaxOn_reduced_zero_cost_iff hsh hσ (by linarith [hsh.sat_pos])).mpr (by linarith)
    have := h (zb + 1) (by linarith [hsh.sat_pos]) hmax
    rw [prop_binds_iff h0 h1 (by linarith [hsh.sat_pos])] at this
    linarith
  · intro hpos z hz hmax
    rw [prop_binds_iff h0 h1 hz]
    rw [demandObj_eq_reduced] at hmax
    exact le_sat_of_isMaxOn hsh hpos hmax

end NosalRocheteau.MoneyInEquilibrium.Proportional
