import NREnvironment.Prefs
import NREnvironment.DecentralMarket
import NREnvironment.Examples
import Mathlib.Topology.Order.Compact
import NREnvironment.CentralMarket
import Mathlib.Analysis.SpecificLimits.Basic
import NREnvironment.Env
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Order.OrderClosed
import NREnvironment.Bargaining
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Trading protocols with a liquidity constraint

Nosal and Rocheteau (2011), Chapter 4 "Money in Equilibrium", Section 4.1, pp. 63–66 (the
take-it-or-leave-it offer (4.5)–(4.10)) and Section 4.2, pp. 77–84 (generalised Nash and
proportional bargaining): the common interface of all trading protocols of Chapters 4–12.

A trading protocol maps the buyer's real balances `z ≥ 0` (`z = φ m`) to the terms of trade
`(q(z), d(z))`, where `d(z)` is the real payment. Every protocol of the book respects the
liquidity constraint `d(z) ≤ z` (4.7) and the two participation constraints
`c(q(z)) ≤ d(z) ≤ u(q(z))` ((4.6) and buyer rationality). The buyer's surplus is
`S_b(z) = u(q(z)) − d(z)`; the money-demand problem of the buyer is `max_z {−i z + σ S_b(z)}`
((4.13), (4.30), (6.6)).

The protocol-level properties used later are stated as separate predicates: satiation at a
threshold (`q(z) = q*` and `d` constant for `z ≥ z̄`), monotonicity and continuity of the terms
of trade. The shape of a surplus function `S` needed by the money-demand problem
(`DemandShape`: `S(0) = 0`, continuity, strict concavity on `[0, z̄]`, constancy beyond `z̄` and
the Inada condition `S(z)/z → ∞`) and its smoothness (`DemandSmooth`: differentiability on
`(0, z̄)` and a nonpositive left derivative at `z̄`) are structures on a bare function, so that
take-it-or-leave-it (this chapter) and the proportional solution (Section 4.2.3) can both be
plugged in. A shape with `S` strictly increasing on `[0, z̄]` is concave on all of `[0, ∞)`
(`DemandShape.concaveOn_Ici`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.Protocol

open Filter Topology NosalRocheteau.Environment.Prefs

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 4, (4.5)–(4.7), pp. 63–64, and Section 4.2, pp. 77–84: a
trading protocol for a buyer with real balances `z ≥ 0`: quantity `q(z) ≥ 0`, real payment
`d(z) ≤ z` (the liquidity constraint (4.7)), seller participation `c(q) ≤ d` (4.6) and buyer
participation `d ≤ u(q)`. -/
structure TradingProtocol where
  q : ℝ → ℝ
  d : ℝ → ℝ
  q_nonneg : ∀ z, 0 ≤ z → 0 ≤ q z
  d_le : ∀ z, 0 ≤ z → d z ≤ z
  seller_ir : ∀ z, 0 ≤ z → P.c (q z) ≤ d z
  buyer_ir : ∀ z, 0 ≤ z → d z ≤ P.u (q z)

namespace TradingProtocol

variable {P} (π : TradingProtocol P)

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66, and (4.30), p. 81: the buyer's surplus
`S_b(z) = u(q(z)) − d(z)` from a match with real balances `z`. -/
def Sb (z : ℝ) : ℝ := P.u (π.q z) - π.d z

/-- Nosal and Rocheteau (2011), Ch 4, (4.6), p. 63: the real payment is nonnegative. -/
theorem d_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ π.d z :=
  (P.c_nonneg (π.q_nonneg z hz)).trans (π.seller_ir z hz)

/-- Nosal and Rocheteau (2011), Ch 4, p. 64: buyer participation, `S_b(z) ≥ 0`. -/
theorem Sb_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ π.Sb z :=
  sub_nonneg.mpr (π.buyer_ir z hz)

/-- Nosal and Rocheteau (2011), Ch 4, (4.6), p. 63: the buyer's surplus is at most the match
surplus, `S_b(z) ≤ u(q(z)) − c(q(z))`. -/
theorem Sb_le_surplus {z : ℝ} (hz : 0 ≤ z) : π.Sb z ≤ P.surplus (π.q z) := by
  unfold Sb DMPrefs.surplus
  linarith [π.seller_ir z hz]

/-- Nosal and Rocheteau (2011), Ch 4, p. 69: the buyer's surplus is at most the maximal match
surplus, `S_b(z) ≤ u(q*) − c(q*)`. -/
theorem Sb_le_surplus_qstar {z : ℝ} (hz : 0 ≤ z) : π.Sb z ≤ P.surplus P.qstar :=
  (π.Sb_le_surplus hz).trans (P.qstar_isMaxOn (Set.mem_Ici.mpr (π.q_nonneg z hz)))

/-- Nosal and Rocheteau (2011), Ch 4, (4.7), p. 63: without money nothing is paid, `d(0) = 0`. -/
theorem d_zero : π.d 0 = 0 :=
  le_antisymm (π.d_le 0 le_rfl) (π.d_nonneg le_rfl)

/-- Nosal and Rocheteau (2011), Ch 4, (4.6)–(4.7), p. 63: without money nothing is produced,
`q(0) = 0`. -/
theorem q_zero : π.q 0 = 0 := by
  have h := π.seller_ir 0 le_rfl
  rw [π.d_zero] at h
  have h0 := π.q_nonneg 0 le_rfl
  rcases h0.lt_or_eq with hlt | heq
  · exact absurd h (not_le.mpr (P.c_pos hlt))
  · exact heq.symm

/-- Nosal and Rocheteau (2011), Ch 4, p. 66: the buyer's surplus without money is zero. -/
theorem Sb_zero : π.Sb 0 = 0 := by
  simp [Sb, π.q_zero, π.d_zero, P.u_zero]

/-- Nosal and Rocheteau (2011), Ch 4, p. 69: the match surplus splits into the buyer's surplus
and the seller's surplus `d(z) − c(q(z))`. -/
theorem surplus_eq_add (z : ℝ) : P.surplus (π.q z) = π.Sb z + (π.d z - P.c (π.q z)) := by
  unfold Sb DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64, and (4.28), p. 80: the protocol is satiated
at `z̄`: for `z ≥ z̄` the buyer obtains `q*` and pays `d(z̄)`. -/
def SatiatesAt (zbar : ℝ) : Prop := ∀ z, zbar ≤ z → π.q z = P.qstar ∧ π.d z = π.d zbar

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.2, p. 65: the quantity traded is nondecreasing in
real balances. -/
def QMonotone : Prop := MonotoneOn π.q (Set.Ici 0)

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.2, p. 65: the terms of trade are continuous in real
balances. -/
def TermsContinuous : Prop := ContinuousOn π.q (Set.Ici 0) ∧ ContinuousOn π.d (Set.Ici 0)

/-- Nosal and Rocheteau (2011), Ch 4, p. 66: a satiated protocol gives a constant surplus beyond
the threshold, `S_b(z) = S_b(z̄)` for `z ≥ z̄`. -/
theorem Sb_eq_of_satiates {zbar : ℝ} (h : π.SatiatesAt zbar) {z : ℝ} (hz : zbar ≤ z) :
    π.Sb z = π.Sb zbar := by
  unfold Sb
  rw [(h z hz).1, (h z hz).2, (h zbar le_rfl).1]

/-- Nosal and Rocheteau (2011), Ch 4, p. 66: continuous terms of trade give a continuous buyer
surplus. -/
theorem Sb_continuousOn (h : π.TermsContinuous) : ContinuousOn π.Sb (Set.Ici 0) :=
  (P.u_continuousOn.comp h.1 (fun z hz => Set.mem_Ici.mpr (π.q_nonneg z hz))).sub h.2

end TradingProtocol

variable (S : ℝ → ℝ) (zbar : ℝ)

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, and (4.31), p. 81: the shape of a buyer
surplus function `S` of real balances used by the money-demand problem: `S(0) = 0`, `S`
continuous and strictly concave on `[0, z̄]`, constant beyond `z̄ > 0`, and the Inada
condition `S(z)/z → ∞` as `z → 0⁺`. -/
structure DemandShape where
  zbar_pos : 0 < zbar
  map_zero : S 0 = 0
  continuousOn : ContinuousOn S (Set.Icc 0 zbar)
  strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 zbar) S
  eq_of_le : ∀ z, zbar ≤ z → S z = S zbar
  inada : Tendsto (fun z => S z / z) (𝓝[>] 0) atTop

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: smoothness of a buyer surplus function:
`S` is differentiable on `(0, z̄)` and has a nonpositive left derivative at `z̄` (zero for
take-it-or-leave-it, where `u'(q*) = c'(q*)`). -/
structure DemandSmooth where
  differentiableAt : ∀ z, 0 < z → z < zbar → DifferentiableAt ℝ S z
  leftDeriv_nonpos : ∃ s, s ≤ 0 ∧ HasDerivWithinAt S s (Set.Iio zbar) zbar

variable {S zbar}

/-- Nosal and Rocheteau (2011), Ch 4, p. 66: under `DemandShape`, `S(z) = S(min(z, z̄))`. -/
theorem DemandShape.eq_min (h : DemandShape S zbar) (z : ℝ) : S z = S (min z zbar) := by
  rcases le_total z zbar with hz | hz
  · rw [min_eq_left hz]
  · rw [min_eq_right hz, h.eq_of_le z hz]

/-- Nosal and Rocheteau (2011), Ch 4, p. 66: a surplus with `DemandShape` that is strictly
increasing on `[0, z̄]` is concave on all of `[0, ∞)`. -/
theorem DemandShape.concaveOn_Ici (h : DemandShape S zbar) (hm : StrictMonoOn S (Set.Icc 0 zbar)) :
    ConcaveOn ℝ (Set.Ici 0) S := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hz := h.zbar_pos.le
  have hmx : min x zbar ∈ Set.Icc 0 zbar := ⟨le_min hx hz, min_le_right _ _⟩
  have hmy : min y zbar ∈ Set.Icc 0 zbar := ⟨le_min hy hz, min_le_right _ _⟩
  have hxy : 0 ≤ a * x + b * y := by positivity
  have hmxy : min (a * x + b * y) zbar ∈ Set.Icc 0 zbar := ⟨le_min hxy hz, min_le_right _ _⟩
  have hcomb : a * min x zbar + b * min y zbar ∈ Set.Icc 0 zbar :=
    h.strictConcaveOn.1 hmx hmy ha hb hab
  have hle : a * min x zbar + b * min y zbar ≤ min (a * x + b * y) zbar := by
    refine le_min ?_ ?_
    · have := min_le_left x zbar; have := min_le_left y zbar
      nlinarith
    · have := min_le_right x zbar; have := min_le_right y zbar
      nlinarith
  have hc := h.strictConcaveOn.concaveOn.2 hmx hmy ha hb hab
  simp only [smul_eq_mul] at hc
  rw [h.eq_min x, h.eq_min y, h.eq_min (a * x + b * y)]
  exact hc.trans (hm.monotoneOn hcomb hmxy hle)

/-- Nosal and Rocheteau (2011), Ch 4, p. 66: under `DemandShape`, `S` is continuous on
`[0, ∞)`. -/
theorem DemandShape.continuousOn_Ici (h : DemandShape S zbar) : ContinuousOn S (Set.Ici 0) := by
  have hmin : ContinuousOn (fun z => min z zbar) (Set.Ici 0) :=
    (continuous_id.min continuous_const).continuousOn
  have hmaps : Set.MapsTo (fun z => min z zbar) (Set.Ici 0) (Set.Icc 0 zbar) :=
    fun z (hz : 0 ≤ z) => ⟨le_min hz h.zbar_pos.le, min_le_right _ _⟩
  exact (h.continuousOn.comp hmin hmaps).congr (fun z _ => h.eq_min z)

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: if `S` with `DemandShape` is strictly
increasing on `[0, z̄]`, then `S'(z) > 0` at every `z ∈ (0, z̄)` where `S` is differentiable. -/
theorem DemandShape.deriv_pos (h : DemandShape S zbar) (hm : StrictMonoOn S (Set.Icc 0 zbar))
    {z s : ℝ} (hz0 : 0 < z) (hz1 : z < zbar) (hd : HasDerivAt S s z) : 0 < s := by
  have hzmem : z ∈ Set.Icc 0 zbar := ⟨hz0.le, hz1.le⟩
  have hbmem : zbar ∈ Set.Icc 0 zbar := ⟨h.zbar_pos.le, le_rfl⟩
  have hs := h.strictConcaveOn.concaveOn.slope_le_of_hasDerivAt hzmem hbmem hz1 hd
  have hlt := hm hzmem hbmem hz1
  rw [slope_def_field] at hs
  exact (div_pos (by linarith) (by linarith)).trans_le hs

end NosalRocheteau.MoneyInEquilibrium.Protocol

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Take-it-or-leave-it offers by buyers

Nosal and Rocheteau (2011), Chapter 4, Section 4.1, pp. 63–66, eqs. (4.5)–(4.10), (4.12).

With linear CM value functions the buyer's offer problem (4.5)–(4.7) reduces to (4.8):
`max u(q) − φ d` subject to `c(q) ≤ φ d` and `d ≤ m`. In real balances `z = φ m` its unique
solution is (4.9)–(4.10): `q = q*` if `z ≥ c(q*)`, `q = c⁻¹(z)` otherwise, and the seller's
participation constraint binds, `φ d = c(q)` (`tioli_isMaxOn`, `tioli_unique`, and the nominal
form `offer_isMaxOn`, `offer_unique` with the seller's holdings and the linear CM values of the
Environment core). This is a `TradingProtocol` (`tioli`) satiated at `c(q*)`.

The buyer's surplus `S(z) = u(q(z)) − c(q(z))` equals `u(c⁻¹(z)) − z` on `[0, c(q*)]`
((4.12), `tS_eq_g`); it is a `DemandShape` with threshold `c(q*)` (strictly concave there by
`u ∘ c⁻¹` strictly concave, the core lemma `DMPrefs.u_cinv_strictConcaveOn`; T4.3), strictly
increasing on `[0, c(q*)]` and concave on `[0, ∞)`, and, when `u` and `c` are differentiable
(`DMPrefs.Smooth`), a `DemandSmooth` with derivative `u'(q)/c'(q) − 1` at `z = c(q) < c(q*)`
and left derivative `0` at `c(q*)`. The inner maximisation of (4.12),
`max_{d ∈ [0, m]} [u ∘ c⁻¹(φ d) − φ d]`, has value `S(φ m)` (`inner_isMaxOn`), and the buyer's
DM value (4.11) is `V^b(m) = σ S(φ m) + φ m + W^b(0)` (`Vb_tioli`).

None of these results needs `c'(0) = 0` or strict convexity of `c`: the book's example
`c(q) = q` is covered.
-/

namespace NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: the quantity of a buyer's take-it-or-leave-it
offer with real balances `z`: `q*` if `z ≥ c(q*)`, `c⁻¹(z)` otherwise. -/
noncomputable def tq (z : ℝ) : ℝ := if P.c P.qstar ≤ z then P.qstar else P.cinv z

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: the satiation threshold `c(q*)` is
positive. -/
theorem zbar_pos : 0 < P.c P.qstar := P.c_pos P.qstar_pos

variable {P}

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64, Fig. 4.2: `q(z) = min(q*, c⁻¹(z))`. -/
theorem tq_eq_min {z : ℝ} (hz : 0 ≤ z) : tq P z = min P.qstar (P.cinv z) := by
  unfold tq
  by_cases h : P.c P.qstar ≤ z
  · simp only [h, ↓reduceIte]
    refine (min_eq_left ?_).symm
    rw [← P.cinv_c P.qstar_pos.le]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg P.qstar_pos.le))
      (Set.mem_Ici.mpr hz) h
  · simp only [h, ↓reduceIte]
    refine (min_eq_right ?_).symm
    exact ((P.cinv_lt_iff hz P.qstar_pos.le).mpr (not_le.mp h)).le

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: `q(z) ≥ 0`. -/
theorem tq_nonneg (z : ℝ) : 0 ≤ tq P z := by
  unfold tq
  split_ifs
  · exact P.qstar_pos.le
  · exact P.cinv_nonneg z

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: `q(z) ≤ q*`. -/
theorem tq_le_qstar {z : ℝ} (hz : 0 ≤ z) : tq P z ≤ P.qstar := by
  rw [tq_eq_min hz]
  exact min_le_left _ _

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: `q(z) = c⁻¹(z)` below the threshold. -/
theorem tq_of_lt {z : ℝ} (hz : z < P.c P.qstar) : tq P z = P.cinv z := by
  simp [tq, not_le.mpr hz]

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: `q(z) = q*` at and above the threshold. -/
theorem tq_of_le {z : ℝ} (hz : P.c P.qstar ≤ z) : tq P z = P.qstar := by
  simp [tq, hz]

/-- Nosal and Rocheteau (2011), Ch 4, (4.9)–(4.10), p. 64: the real payment `c(q(z))` never
exceeds the real balances `z`. -/
theorem c_tq_le {z : ℝ} (hz : 0 ≤ z) : P.c (tq P z) ≤ z := by
  unfold tq
  split_ifs with h
  · exact h
  · exact (P.c_cinv hz).le

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: `c(q) ≤ u(q)` for `0 ≤ q ≤ q*`. -/
theorem c_le_u_of_le_qstar {q : ℝ} (hq : 0 ≤ q) (hqs : q ≤ P.qstar) : P.c q ≤ P.u q := by
  rcases hq.lt_or_eq with h | h
  · exact ((P.c_lt_u_iff h).mpr (hqs.trans_lt P.qstar_lt_qbar)).le
  · rw [← h, P.c_zero, P.u_zero]

variable (P)

/-- Nosal and Rocheteau (2011), Ch 4, (4.9)–(4.10), p. 64: buyer take-it-or-leave-it offers as a
`TradingProtocol`: `q(z)` from (4.9) and real payment `d(z) = c(q(z))` from (4.10). -/
noncomputable def tioli : TradingProtocol P where
  q := tq P
  d z := P.c (tq P z)
  q_nonneg z _ := tq_nonneg z
  d_le _ hz := c_tq_le hz
  seller_ir _ _ := le_rfl
  buyer_ir _ hz := c_le_u_of_le_qstar (tq_nonneg _) (tq_le_qstar hz)

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: the buyer's take-it-or-leave-it surplus as
a function of real balances, `S(z) = u(q(z)) − c(q(z))`. -/
noncomputable def tS (z : ℝ) : ℝ := (tioli P).Sb z

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: the function `g(z) = u(c⁻¹(z)) − z`
maximised over payments `z` in (4.12). -/
noncomputable def g (z : ℝ) : ℝ := P.u (P.cinv z) - z

variable {P}

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: `S(z) = u(q(z)) − c(q(z))`, the match
surplus at `q(z)`. -/
theorem tS_eq_surplus (z : ℝ) : tS P z = P.surplus (tq P z) := rfl

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: `g(c(q)) = u(q) − c(q)`. -/
theorem g_c {q : ℝ} (hq : 0 ≤ q) : g P (P.c q) = P.surplus q := by
  simp [g, P.cinv_c hq, DMPrefs.surplus]

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: `S(z) = u(c⁻¹(z)) − z` on `[0, c(q*)]`. -/
theorem tS_eq_g {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ P.c P.qstar) : tS P z = g P z := by
  rcases hz'.lt_or_eq with h | h
  · rw [tS_eq_surplus, tq_of_lt h, ← g_c (P.cinv_nonneg z), P.c_cinv hz]
  · rw [tS_eq_surplus, tq_of_le h.ge, h, g_c P.qstar_pos.le]

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: `g` is maximised at `c(q*)` over
`[0, ∞)`, with value `u(q*) − c(q*)`. -/
theorem g_le {y : ℝ} (hy : 0 ≤ y) : g P y ≤ P.surplus P.qstar := by
  rw [← P.c_cinv hy, g_c (P.cinv_nonneg y)]
  exact P.qstar_isMaxOn (Set.mem_Ici.mpr (P.cinv_nonneg y))

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: `S` is constant, `u(q*) − c(q*)`, from the
threshold `c(q*)` on. -/
theorem tS_of_le {z : ℝ} (hz : P.c P.qstar ≤ z) : tS P z = P.surplus P.qstar := by
  rw [tS_eq_surplus, tq_of_le hz]

/-- Nosal and Rocheteau (2011), Ch 4, (4.9)–(4.10), p. 64: take-it-or-leave-it is satiated at
`c(q*)`. -/
theorem tioli_satiates : (tioli P).SatiatesAt (P.c P.qstar) := fun _ hz =>
  ⟨tq_of_le hz, by change P.c (tq P _) = P.c (tq P _); rw [tq_of_le hz, tq_of_le le_rfl]⟩

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.2, p. 65: the quantity is nondecreasing in real
balances. -/
theorem tioli_qMonotone : (tioli P).QMonotone := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  change tq P x ≤ tq P y
  rw [tq_eq_min hx, tq_eq_min hy]
  exact min_le_min le_rfl (P.cinv_strictMonoOn.monotoneOn hx hy hxy)

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.2, p. 65: the quantity is continuous in real
balances. -/
theorem tq_continuousOn : ContinuousOn (tq P) (Set.Ici 0) :=
  (ContinuousOn.inf continuousOn_const P.cinv_continuousOn).congr (fun _ hz => tq_eq_min hz)

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.2, p. 65: the terms of trade are continuous in real
balances. -/
theorem tioli_termsContinuous : (tioli P).TermsContinuous :=
  ⟨tq_continuousOn, P.c_continuousOn.comp tq_continuousOn
    (fun z _ => Set.mem_Ici.mpr (tq_nonneg z))⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 66 (T4.3): `S` is strictly concave on `[0, c(q*)]`,
from strict concavity of `u ∘ c⁻¹`. -/
theorem tS_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 (P.c P.qstar)) (tS P) := by
  have h1 : StrictConcaveOn ℝ (Set.Icc 0 (P.c P.qstar)) (fun y => P.u (P.cinv y)) :=
    P.u_cinv_strictConcaveOn.subset Set.Icc_subset_Ici_self (convex_Icc _ _)
  have h2 : StrictConcaveOn ℝ (Set.Icc 0 (P.c P.qstar)) (g P) := by
    refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have := h1.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul, g] at this ⊢
    nlinarith
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hm := (convex_Icc (0 : ℝ) (P.c P.qstar)) hx hy ha.le hb.le hab
  rw [tS_eq_g hx.1 hx.2, tS_eq_g hy.1 hy.2, tS_eq_g hm.1 hm.2]
  exact h2.2 hx hy hxy ha hb hab

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.2, p. 65: `S` is strictly increasing on
`[0, c(q*)]`. -/
theorem tS_strictMonoOn : StrictMonoOn (tS P) (Set.Icc 0 (P.c P.qstar)) := by
  intro x hx y hy hxy
  rw [tS_eq_surplus, tS_eq_surplus]
  have hx' : tq P x ∈ Set.Icc 0 P.qstar := ⟨tq_nonneg x, tq_le_qstar hx.1⟩
  have hy' : tq P y ∈ Set.Icc 0 P.qstar := ⟨tq_nonneg y, tq_le_qstar hy.1⟩
  refine P.surplus_strictMonoOn hx' hy' ?_
  have hxlt : x < P.c P.qstar := hxy.trans_le hy.2
  rw [tq_of_lt hxlt]
  rcases hy.2.lt_or_eq with h | h
  · rw [tq_of_lt h]
    exact P.cinv_strictMonoOn hx.1 hy.1 hxy
  · rw [tq_of_le h.ge]
    exact (P.cinv_lt_iff hx.1 P.qstar_pos.le).mpr hxlt

/-- Nosal and Rocheteau (2011), Ch 4, (4.12)–(4.14), pp. 66–67: the take-it-or-leave-it surplus
has the `DemandShape` of the money-demand problem, with threshold `c(q*)`. -/
theorem tS_demandShape : DemandShape (tS P) (P.c P.qstar) where
  zbar_pos := zbar_pos P
  map_zero := (tioli P).Sb_zero
  continuousOn := ((tioli P).Sb_continuousOn tioli_termsContinuous).mono Set.Icc_subset_Ici_self
  strictConcaveOn := tS_strictConcaveOn
  eq_of_le z hz := by rw [tS_of_le hz, tS_of_le le_rfl]
  inada := by
    have h := tendsto_atTop_add_const_right _ (-1) P.tendsto_u_cinv_div
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zbar_pos P)] with z hz
    rw [tS_eq_g hz.1.le hz.2.le, g, sub_div, div_self hz.1.ne']
    ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 66: the take-it-or-leave-it surplus is concave on
`[0, ∞)`. -/
theorem tS_concaveOn : ConcaveOn ℝ (Set.Ici 0) (tS P) :=
  tS_demandShape.concaveOn_Ici tS_strictMonoOn

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: under `DMPrefs.Smooth`, `S'(z) =
u'(c⁻¹(z))/c'(c⁻¹(z)) − 1` for `0 < z < c(q*)`. -/
theorem hasDerivAt_tS (hS : P.Smooth) {z : ℝ} (hz : 0 < z) (hz' : z < P.c P.qstar) :
    HasDerivAt (tS P) (deriv P.u (P.cinv z) / deriv P.c (P.cinv z) - 1) z := by
  have hg : HasDerivAt (g P) (deriv P.u (P.cinv z) / deriv P.c (P.cinv z) - 1) z :=
    (hS.hasDerivAt_u_cinv hz).sub (hasDerivAt_id z)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz hz'] with y hy
  exact tS_eq_g hy.1.le hy.2.le

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67, and p. 17: under `DMPrefs.Smooth`, `g` has
derivative `0` at `c(q*)` because `u'(q*) = c'(q*)`. -/
theorem hasDerivAt_g_zbar (hS : P.Smooth) : HasDerivAt (g P) 0 (P.c P.qstar) := by
  have h := (hS.hasDerivAt_u_cinv (zbar_pos P)).sub (hasDerivAt_id (P.c P.qstar))
  rw [P.cinv_c P.qstar_pos.le, hS.deriv_u_qstar,
    div_self (hS.deriv_c_pos P.qstar_pos).ne', sub_self] at h
  exact h

/-- Nosal and Rocheteau (2011), Ch 4, (4.13)–(4.14), pp. 66–67: under `DMPrefs.Smooth`, the
take-it-or-leave-it surplus is a `DemandSmooth` with left derivative `0` at `c(q*)`. -/
theorem tS_demandSmooth (hS : P.Smooth) : DemandSmooth (tS P) (P.c P.qstar) where
  differentiableAt _ hz hz' := (hasDerivAt_tS hS hz hz').differentiableAt
  leftDeriv_nonpos := by
    refine ⟨0, le_rfl, (hasDerivAt_g_zbar hS).hasDerivWithinAt.congr_of_eventuallyEq ?_
      (tS_eq_g (zbar_pos P).le le_rfl)⟩
    filter_upwards [Ioo_mem_nhdsLT (zbar_pos P)] with y hy
    exact tS_eq_g hy.1.le hy.2.le

/-- Nosal and Rocheteau (2011), Ch 4, (4.8), p. 64: the real form of the offer problem; a
proposal `(q, y)` (quantity, real payment `y = φ d`) is feasible with real balances `z` if
`q ≥ 0`, the seller participates, `c(q) ≤ y`, and the buyer can pay, `y ≤ z`. -/
def Feasible (z : ℝ) (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ P.c p.1 ≤ p.2 ∧ p.2 ≤ z

/-- Nosal and Rocheteau (2011), Ch 4, (4.9)–(4.10), p. 64 (T4.2): the take-it-or-leave-it offer
`(q(z), c(q(z)))` solves the real offer problem (4.8). -/
theorem tioli_isMaxOn {z : ℝ} (hz : 0 ≤ z) :
    Feasible (P := P) z (tq P z, P.c (tq P z)) ∧
      IsMaxOn (fun p : ℝ × ℝ => P.u p.1 - p.2) {p | Feasible (P := P) z p}
        (tq P z, P.c (tq P z)) := by
  refine ⟨⟨tq_nonneg z, le_rfl, c_tq_le hz⟩, fun p hp => ?_⟩
  obtain ⟨hq, hc, hy⟩ := hp
  change P.u p.1 - p.2 ≤ P.u (tq P z) - P.c (tq P z)
  have hsur : P.surplus p.1 ≤ P.surplus (tq P z) := by
    by_cases hzs : P.c P.qstar ≤ z
    · rw [tq_of_le hzs]
      exact P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
    · have hlt : z < P.c P.qstar := not_le.mp hzs
      have hqz : p.1 ≤ P.cinv z := by
        rw [← P.cinv_c hq]
        exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq))
          (Set.mem_Ici.mpr hz) (hc.trans hy)
      rw [tq_of_lt hlt]
      have hzq : P.cinv z ≤ P.qstar := ((P.cinv_lt_iff hz P.qstar_pos.le).mpr hlt).le
      exact P.surplus_strictMonoOn.monotoneOn ⟨hq, hqz.trans hzq⟩ ⟨P.cinv_nonneg z, hzq⟩ hqz
  unfold DMPrefs.surplus at hsur
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.8)–(4.10), p. 64 (T4.2): the solution of the real offer
problem is unique, and the seller's participation constraint binds. -/
theorem tioli_unique {z : ℝ} (hz : 0 ≤ z) {p : ℝ × ℝ} (hp : Feasible (P := P) z p)
    (hmax : P.u (tq P z) - P.c (tq P z) ≤ P.u p.1 - p.2) :
    p = (tq P z, P.c (tq P z)) := by
  obtain ⟨hq, hc, hy⟩ := hp
  have hle := (tioli_isMaxOn (P := P) hz).2 (show Feasible (P := P) z (p.1, P.c p.1) from
    ⟨hq, le_rfl, hc.trans hy⟩)
  simp only [Set.mem_ofPred_eq] at hle
  have hbind : p.2 = P.c p.1 := by linarith
  have hsur : P.surplus (tq P z) ≤ P.surplus p.1 := by
    unfold DMPrefs.surplus; linarith
  have hq1 : p.1 = tq P z := by
    by_cases hzs : P.c P.qstar ≤ z
    · rw [tq_of_le hzs] at hsur ⊢
      by_contra hne
      exact absurd hsur (not_le.mpr (P.surplus_lt_qstar hq hne))
    · have hlt : z < P.c P.qstar := not_le.mp hzs
      have hqz : p.1 ≤ P.cinv z := by
        rw [← P.cinv_c hq]
        exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq))
          (Set.mem_Ici.mpr hz) (hc.trans hy)
      rw [tq_of_lt hlt] at hsur ⊢
      have hzq : P.cinv z ≤ P.qstar := ((P.cinv_lt_iff hz P.qstar_pos.le).mpr hlt).le
      by_contra hne
      exact absurd hsur (not_le.mpr (P.surplus_strictMonoOn ⟨hq, hqz.trans hzq⟩
        ⟨P.cinv_nonneg z, hzq⟩ (lt_of_le_of_ne hqz hne)))
  ext
  · exact hq1
  · rw [hbind, hq1]

/-- Nosal and Rocheteau (2011), Ch 4, (4.5)–(4.7), p. 63: the set of offers `(q, d)` (quantity,
nominal payment) feasible for a buyer with `m` and a seller with `m_s` money: `q ≥ 0`,
`−m_s ≤ d ≤ m`, and the seller's participation constraint `W^s(m_s) ≤ −c(q) + W^s(m_s + d)`. -/
def OfferSet (Ws : ℝ → ℝ) (m ms : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ -ms ≤ p.2 ∧ p.2 ≤ m ∧ Ws ms ≤ -P.c p.1 + Ws (ms + p.2)}

/-- Nosal and Rocheteau (2011), Ch 4, (4.9)–(4.10), p. 64: the buyer's offer in money,
`q = q(φ m)` and `d = c(q)/φ`. -/
noncomputable def offer (P : DMPrefs) (φ m : ℝ) : ℝ × ℝ := (tq P (φ * m), P.c (tq P (φ * m)) / φ)

/-- Nosal and Rocheteau (2011), Ch 4, (4.5)–(4.10), pp. 63–65 (T4.2): with linear CM value
functions `W^b(m) = φ m + W^b(0)` and `W^s(m) = φ m + W^s(0)` (Ch 4 (4.3)–(4.4)), the offer
`q = q(φ m)`, `d = c(q)/φ` solves the buyer's problem (4.5)–(4.7), whatever the seller's
holdings `m_s ≥ 0`. -/
theorem offer_isMaxOn {φ m ms : ℝ} {Wb Ws : ℝ → ℝ} (hφ : 0 < φ) (hm : 0 ≤ m) (hms : 0 ≤ ms)
    (hWb : ∀ x, Wb x = φ * x + Wb 0) (hWs : ∀ x, Ws x = φ * x + Ws 0) :
    offer P φ m ∈ OfferSet (P := P) Ws m ms ∧
      IsMaxOn (fun p : ℝ × ℝ => P.u p.1 + Wb (m - p.2)) (OfferSet (P := P) Ws m ms)
        (offer P φ m) := by
  have hz : 0 ≤ φ * m := mul_nonneg hφ.le hm
  have hpc : ∀ p : ℝ × ℝ, Ws ms ≤ -P.c p.1 + Ws (ms + p.2) ↔ P.c p.1 ≤ φ * p.2 :=
    fun p => DecentralMarket.seller_pc_iff hWs p.1 p.2 ms
  have hobj : ∀ p : ℝ × ℝ, P.u p.1 + Wb (m - p.2) = (P.u p.1 - φ * p.2) + Wb m :=
    fun p => DecentralMarket.buyer_objective_eq hWb p.1 p.2 m
  have hφd : φ * (P.c (tq P (φ * m)) / φ) = P.c (tq P (φ * m)) := by field_simp
  refine ⟨⟨tq_nonneg _, ?_, ?_, ?_⟩, fun p hp => ?_⟩
  · have := div_nonneg (P.c_nonneg (tq_nonneg (P := P) (φ * m))) hφ.le
    simp only [offer]; linarith
  · simp only [offer]
    rw [div_le_iff₀ hφ, mul_comm m φ]
    exact c_tq_le hz
  · rw [hpc]; simp only [offer]; rw [hφd]
  · obtain ⟨hq, -, hd, hs⟩ := hp
    change P.u p.1 + Wb (m - p.2) ≤ P.u (offer P φ m).1 + Wb (m - (offer P φ m).2)
    rw [hobj, hobj]
    have hfe : Feasible (P := P) (φ * m) (p.1, φ * p.2) :=
      ⟨hq, (hpc p).mp hs, mul_le_mul_of_nonneg_left hd hφ.le⟩
    have := (tioli_isMaxOn (P := P) hz).2 hfe
    simp only [Set.mem_ofPred_eq] at this
    simp only [offer]
    rw [hφd]
    linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.8)–(4.10), p. 64 (T4.2): the solution of the buyer's
offer problem (4.5)–(4.7) is unique; in particular the seller's participation constraint binds,
`φ d = c(q)`, and the terms of trade do not depend on the seller's holdings. -/
theorem offer_unique {φ m ms : ℝ} {Wb Ws : ℝ → ℝ} (hφ : 0 < φ) (hm : 0 ≤ m)
    (hWb : ∀ x, Wb x = φ * x + Wb 0) (hWs : ∀ x, Ws x = φ * x + Ws 0) {p : ℝ × ℝ}
    (hp : p ∈ OfferSet (P := P) Ws m ms)
    (hmax : P.u (offer P φ m).1 + Wb (m - (offer P φ m).2) ≤ P.u p.1 + Wb (m - p.2)) :
    p = offer P φ m := by
  have hz : 0 ≤ φ * m := mul_nonneg hφ.le hm
  obtain ⟨hq, -, hd, hs⟩ := hp
  rw [DecentralMarket.seller_pc_iff hWs] at hs
  rw [DecentralMarket.buyer_objective_eq hWb, DecentralMarket.buyer_objective_eq hWb] at hmax
  have hφd : φ * (P.c (tq P (φ * m)) / φ) = P.c (tq P (φ * m)) := by field_simp
  simp only [offer] at hmax
  rw [hφd] at hmax
  have hu := tioli_unique (P := P) hz (p := (p.1, φ * p.2))
    ⟨hq, hs, mul_le_mul_of_nonneg_left hd hφ.le⟩ (by simp only; linarith)
  simp only [Prod.mk.injEq] at hu
  ext
  · exact hu.1
  · simp only [offer]
    rw [← hu.2]
    field_simp

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: the inner problem
`max_{d ∈ [0, m]} [u ∘ c⁻¹(φ d) − φ d]` is solved by `d = min(m, c(q*)/φ)`, with value
`S(φ m)`. -/
theorem inner_isMaxOn {φ m : ℝ} (hφ : 0 < φ) (hm : 0 ≤ m) :
    min m (P.c P.qstar / φ) ∈ Set.Icc 0 m ∧
      g P (φ * min m (P.c P.qstar / φ)) = tS P (φ * m) ∧
      IsMaxOn (fun d => g P (φ * d)) (Set.Icc 0 m) (min m (P.c P.qstar / φ)) := by
  have hzb := zbar_pos P
  have hz : 0 ≤ φ * m := mul_nonneg hφ.le hm
  have hval : g P (φ * min m (P.c P.qstar / φ)) = tS P (φ * m) := by
    rw [mul_min_of_nonneg _ _ hφ.le, mul_div_cancel₀ _ hφ.ne']
    rcases le_total (φ * m) (P.c P.qstar) with h | h
    · rw [min_eq_left h, tS_eq_g hz h]
    · rw [min_eq_right h, tS_of_le h, g_c P.qstar_pos.le]
  refine ⟨⟨le_min hm (div_pos hzb hφ).le, min_le_left _ _⟩, hval, fun d hd => ?_⟩
  change g P (φ * d) ≤ g P (φ * min m (P.c P.qstar / φ))
  rw [hval]
  have hd0 : 0 ≤ φ * d := mul_nonneg hφ.le hd.1
  have hdm : φ * d ≤ φ * m := mul_le_mul_of_nonneg_left hd.2 hφ.le
  rcases le_total (φ * d) (P.c P.qstar) with h | h
  · rw [← tS_eq_g hd0 h]
    rcases le_total (φ * m) (P.c P.qstar) with h' | h'
    · exact tS_strictMonoOn.monotoneOn ⟨hd0, h⟩ ⟨hz, h'⟩ hdm
    · rw [tS_of_le h']
      exact (tioli P).Sb_le_surplus_qstar hd0
  · rw [tS_of_le (h.trans hdm)]
    exact g_le hd0

/-- Nosal and Rocheteau (2011), Ch 4, (4.11)–(4.12), p. 66: with a linear CM value function the
buyer's DM value under take-it-or-leave-it offers is `V^b(m) = σ S(φ m) + φ m + W^b(0)`. -/
theorem Vb_tioli {σ φ : ℝ} {W : ℝ → ℝ} (hφ : 0 < φ) (hW : ∀ m, W m = φ * m + W 0) (m : ℝ) :
    DecentralMarket.Vb σ P.u W (fun m => (offer P φ m).1) (fun m => (offer P φ m).2) m =
      σ * tS P (φ * m) + φ * m + W 0 := by
  rw [DecentralMarket.Vb_linear hW m]
  simp only [offer]
  rw [mul_div_cancel₀ _ hφ.ne', tS_eq_surplus, DMPrefs.surplus]

end NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The money-demand problem

Nosal and Rocheteau (2011), Chapter 4, Section 4.1, pp. 66–68, eqs. (4.13)–(4.14), and the
general form (4.30)–(4.31), p. 81, reused in Ch 6 (6.6)–(6.8) with `1 + i = (1 + r)γ`.

The buyer chooses real balances `z ≥ 0` to maximise `−i z + σ S(z)` (`demandObj`), where `S` is
the buyer's surplus of a trading protocol and `i` the nominal rate, `1 + i = φ_t/(β φ_{t+1})`
in Ch 4 ((4.13) divided by `β φ_{t+1}`) and `1 + i = γ/β` in Ch 6. For a generic `S`:
* `i < 0`: no solution (`not_exists_isMaxOn_of_neg`);
* `i = 0`: the solutions are exactly `z ≥ z̄` (`isMaxOn_zero_iff`);
* `i > 0`: a unique solution (`existsUnique_isMaxOn`), interior, `0 < z < z̄` (`zD_mem`),
  characterised by the first-order condition `σ S'(z) = i` (`zD_foc`, `zD_eq_of_hasDerivAt`).
The money-demand function `z(i)` (`zD`) is strictly decreasing in `i` (`zD_strictAntiOn`, via the
exchange argument `le_of_isMaxOn_of_lt`, valid for any `S`), strictly increasing in `σ`
(`zD_strictMonoOn_sigma`), tends to `z̄` as `i → 0⁺` (`tendsto_zD`), and has the inverse
`i(z) = σ S'(z)` (`iD`, `zD_iD`, `iD_zD`).

For take-it-or-leave-it offers `S(z) = u(c⁻¹(z)) − z` below `c(q*)`, and the first-order condition
is (4.14), `u'(q)/c'(q) = 1 + i/σ` with `q = c⁻¹(z)` (`ratio_qD`): `q(i)` (`qD`) is the unique
positive root (`eq_qD_iff`), lies in `(0, q*)`, is strictly decreasing in `i`, strictly
increasing in `σ`, tends to `q*` as `i → 0⁺` (`tendsto_qD`), and `i(q) = σ(u'(q)/c'(q) − 1)` is
its inverse (`iq`). Only `DMPrefs.Smooth` is used, so `u = 2√q`, `c = q` is an instance:
there `q(i) = (σ/(σ + i))²` (`sqrtLinear_qD`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.MoneyDemand

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, and (4.31), p. 81: the objective of the
money-demand problem, `−i z + σ S(z)`. -/
def demandObj (S : ℝ → ℝ) (σ i z : ℝ) : ℝ := -i * z + σ * S z

variable {S : ℝ → ℝ} {zbar σ i : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 1, p. 66: if `i < 0` (`φ_t/φ_{t+1} < β`) the
money-demand problem has no solution, for any nonnegative surplus `S`. -/
theorem not_exists_isMaxOn_of_neg (hS : ∀ z, 0 ≤ z → 0 ≤ S z) (hσ : 0 ≤ σ) (hi : i < 0) :
    ¬ ∃ z, IsMaxOn (demandObj S σ i) (Set.Ici 0) z := by
  rintro ⟨z, hz⟩
  set w := max 0 (demandObj S σ i z / (-i)) + 1 with hwdef
  have hw : 0 ≤ w := by positivity
  have h1 : demandObj S σ i w ≤ demandObj S σ i z := hz (Set.mem_Ici.mpr hw)
  have h2 : -i * w ≤ demandObj S σ i w := by
    unfold demandObj
    have := mul_nonneg hσ (hS w hw)
    linarith
  have h3 : demandObj S σ i z < -i * w := by
    have : demandObj S σ i z / (-i) < w :=
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    rwa [div_lt_iff₀ (neg_pos.mpr hi), mul_comm] at this
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 66: under `DemandShape` with `S` strictly increasing on
`[0, z̄]`, `S(z) ≤ S(z̄)` for all `z ≥ 0`. -/
theorem le_zbar_value (h : DemandShape S zbar) (hm : StrictMonoOn S (Set.Icc 0 zbar)) {z : ℝ}
    (hz : 0 ≤ z) : S z ≤ S zbar := by
  rw [h.eq_min z]
  exact hm.monotoneOn ⟨le_min hz h.zbar_pos.le, min_le_right _ _⟩
    ⟨h.zbar_pos.le, le_rfl⟩ (min_le_right _ _)

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 2, p. 67: if `i = 0` (`φ_t/φ_{t+1} = β`) the
solutions of the money-demand problem are exactly the real balances `z ≥ z̄`. -/
theorem isMaxOn_zero_iff (h : DemandShape S zbar) (hm : StrictMonoOn S (Set.Icc 0 zbar))
    (hσ : 0 < σ) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj S σ 0) (Set.Ici 0) z ↔ zbar ≤ z := by
  have hzb := h.zbar_pos
  constructor
  · intro hmax
    by_contra hlt
    have hlt' : z < zbar := not_le.mp hlt
    have h1 : demandObj S σ 0 zbar ≤ demandObj S σ 0 z := hmax (Set.mem_Ici.mpr hzb.le)
    have h2 := hm ⟨hz, hlt'.le⟩ ⟨hzb.le, le_rfl⟩ hlt'
    unfold demandObj at h1
    nlinarith
  · intro hle y (hy : 0 ≤ y)
    change demandObj S σ 0 y ≤ demandObj S σ 0 z
    unfold demandObj
    rw [h.eq_of_le z hle]
    have := le_zbar_value h hm hy
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 3, p. 67: if `i > 0`, real balances above
`z̄` are strictly worse than `z̄`. -/
theorem demandObj_lt_of_gt (h : DemandShape S zbar) (hi : 0 < i) {z : ℝ} (hz : zbar < z) :
    demandObj S σ i z < demandObj S σ i zbar := by
  unfold demandObj
  rw [h.eq_of_le z hz.le]
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66: for `σ > 0` the objective is strictly concave
on `[0, z̄]`. -/
theorem demandObj_strictConcaveOn (h : DemandShape S zbar) (hσ : 0 < σ) :
    StrictConcaveOn ℝ (Set.Icc 0 zbar) (demandObj S σ i) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have := h.strictConcaveOn.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, demandObj] at this ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 3, p. 67: if `i > 0` the money-demand problem
has a solution, and it lies in `[0, z̄]`. -/
theorem exists_isMaxOn (h : DemandShape S zbar) (hi : 0 < i) :
    ∃ z ∈ Set.Icc 0 zbar, IsMaxOn (demandObj S σ i) (Set.Ici 0) z := by
  have hcont : ContinuousOn (demandObj S σ i) (Set.Icc 0 zbar) :=
    (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul h.continuousOn)
  obtain ⟨z, hz, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h.zbar_pos.le) hcont
  refine ⟨z, hz, fun y (hy : 0 ≤ y) => ?_⟩
  change demandObj S σ i y ≤ demandObj S σ i z
  rcases le_or_gt y zbar with hyz | hyz
  · exact hmax ⟨hy, hyz⟩
  · exact (demandObj_lt_of_gt h hi hyz).le.trans (hmax ⟨h.zbar_pos.le, le_rfl⟩)

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 3, p. 67: if `i > 0` every solution is at most
`z̄`. -/
theorem le_zbar_of_isMaxOn (h : DemandShape S zbar) (hi : 0 < i) {z : ℝ}
    (hz : IsMaxOn (demandObj S σ i) (Set.Ici 0) z) : z ≤ zbar := by
  by_contra hlt
  have h1 : demandObj S σ i zbar ≤ demandObj S σ i z := hz (Set.mem_Ici.mpr h.zbar_pos.le)
  exact absurd h1 (not_le.mpr (demandObj_lt_of_gt h hi (not_le.mp hlt)))

/-- Nosal and Rocheteau (2011), Ch 4, (4.13)–(4.14), p. 67: by the Inada condition, if `i > 0`
and `σ > 0` every solution is strictly positive: money is valued. -/
theorem pos_of_isMaxOn (h : DemandShape S zbar) (hσ : 0 < σ) {z : ℝ}
    (hz : IsMaxOn (demandObj S σ i) (Set.Ici 0) z) (hz0 : 0 ≤ z) : 0 < z := by
  rcases hz0.lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  obtain ⟨y, hy1, hy2⟩ :=
    ((h.inada.eventually_gt_atTop (i / σ)).and self_mem_nhdsWithin).exists
  have hy : (0 : ℝ) < y := hy2
  have h1 : demandObj S σ i y ≤ demandObj S σ i z := hz (Set.mem_Ici.mpr hy.le)
  rw [← heq] at h1
  unfold demandObj at h1
  rw [h.map_zero, mul_zero, mul_zero, add_zero] at h1
  have h2 : i / σ * y < S y := (lt_div_iff₀ hy).mp hy1
  have h3 : σ * (i / σ * y) < σ * S y := mul_lt_mul_of_pos_left h2 hσ
  rw [show σ * (i / σ * y) = i * y by field_simp] at h3
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.13)–(4.14), p. 67: with a nonpositive left derivative of
`S` at `z̄` (`DemandSmooth`), if `i > 0` and `σ > 0` every solution is strictly below `z̄`:
buyers do not carry enough money to buy `q*`. -/
theorem lt_zbar_of_isMaxOn (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hσ : 0 < σ)
    (hi : 0 < i) {z : ℝ} (hz : IsMaxOn (demandObj S σ i) (Set.Ici 0) z) : z < zbar := by
  rcases (le_zbar_of_isMaxOn h hi hz).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  subst heq
  obtain ⟨s, hs, hder⟩ := hd.leftDeriv_nonpos
  have hF : HasDerivWithinAt (demandObj S σ i) (-i * 1 + σ * s) (Set.Iio z) z :=
    ((hasDerivWithinAt_id z (Set.Iio z)).const_mul (-i)).add (hder.const_mul σ)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (show z ∉ Set.Iio z from lt_irrefl z)).mp hF
  have hge : 0 ≤ -i * 1 + σ * s := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT h.zbar_pos] with y hy
    rw [slope_def_field]
    have h1 : demandObj S σ i y ≤ demandObj S σ i z := hz (Set.mem_Ici.mpr hy.1.le)
    exact div_nonneg_of_nonpos (by linarith) (by linarith [hy.2])
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 3, p. 67: if `i > 0` and `σ > 0` the
money-demand problem has at most one solution (strict concavity on `[0, z̄]`). -/
theorem isMaxOn_unique (h : DemandShape S zbar) (hσ : 0 < σ) (hi : 0 < i) {z₁ z₂ : ℝ}
    (h₁ : IsMaxOn (demandObj S σ i) (Set.Ici 0) z₁) (h₂ : IsMaxOn (demandObj S σ i) (Set.Ici 0) z₂)
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) : z₁ = z₂ :=
  (demandObj_strictConcaveOn h hσ).eq_of_isMaxOn (h₁.on_subset Set.Icc_subset_Ici_self)
    (h₂.on_subset Set.Icc_subset_Ici_self) ⟨hz₁, le_zbar_of_isMaxOn h hi h₁⟩
    ⟨hz₂, le_zbar_of_isMaxOn h hi h₂⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 3, p. 67: if `i > 0` and `σ > 0` the
money-demand problem has a unique solution. -/
theorem existsUnique_isMaxOn (h : DemandShape S zbar) (hσ : 0 < σ) (hi : 0 < i) :
    ∃! z, 0 ≤ z ∧ IsMaxOn (demandObj S σ i) (Set.Ici 0) z := by
  obtain ⟨z, hz, hmax⟩ := exists_isMaxOn (σ := σ) h hi
  exact ⟨z, ⟨hz.1, hmax⟩, fun y hy => isMaxOn_unique h hσ hi hy.2 hmax hy.1 hz.1⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: the first-order condition `σ S'(z) = i` at an
interior solution `0 < z < z̄`. -/
theorem foc_of_isMaxOn (hd : DemandSmooth S zbar) {z : ℝ}
    (hz : IsMaxOn (demandObj S σ i) (Set.Ici 0) z) (hz0 : 0 < z) (hz1 : z < zbar) :
    σ * deriv S z = i := by
  have hF : HasDerivAt (demandObj S σ i) (-i * 1 + σ * deriv S z) z :=
    ((hasDerivAt_id z).const_mul (-i)).add
      ((hd.differentiableAt z hz0 hz1).hasDerivAt.const_mul σ)
  have := (hz.isLocalMax (Ici_mem_nhds hz0)).hasDerivAt_eq_zero hF
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: the first-order condition is sufficient: if
`0 < z < z̄`, `S'(z) = s` and `σ s = i > 0`, then `z` solves the money-demand problem. -/
theorem isMaxOn_of_hasDerivAt (h : DemandShape S zbar) (hσ : 0 < σ) (hi : 0 < i) {z s : ℝ}
    (hz0 : 0 < z) (hz1 : z < zbar) (hd : HasDerivAt S s z) (hfoc : σ * s = i) :
    IsMaxOn (demandObj S σ i) (Set.Ici 0) z := by
  have hF : HasDerivAt (demandObj S σ i) 0 z := by
    have := ((hasDerivAt_id z).const_mul (-i)).add (hd.const_mul σ)
    rw [hfoc, mul_one, neg_add_cancel] at this
    exact this
  have hconc := (demandObj_strictConcaveOn (i := i) h hσ).concaveOn
  have hzmem : z ∈ Set.Icc 0 zbar := ⟨hz0.le, hz1.le⟩
  have hin : ∀ y ∈ Set.Icc 0 zbar, demandObj S σ i y ≤ demandObj S σ i z := by
    intro y hy
    rcases lt_trichotomy y z with hlt | heq | hgt
    · have hs := hconc.le_slope_of_hasDerivAt hy hzmem hlt hF
      rw [slope_def_field] at hs
      have := (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
      linarith
    · rw [heq]
    · have hs := hconc.slope_le_of_hasDerivAt hzmem hy hgt hF
      rw [slope_def_field] at hs
      have := (div_le_iff₀ (sub_pos.mpr hgt)).mp hs
      linarith
  intro y (hy : 0 ≤ y)
  change demandObj S σ i y ≤ demandObj S σ i z
  rcases le_or_gt y zbar with hyz | hyz
  · exact hin y ⟨hy, hyz⟩
  · exact (demandObj_lt_of_gt h hi hyz).le.trans (hin zbar ⟨h.zbar_pos.le, le_rfl⟩)

/-- Nosal and Rocheteau (2011), Ch 8, (8.20)–(8.21), and Ch 4, Fig. 4.3, p. 68 (monotone
comparative statics, for any `S`): if `z` solves the money-demand problem at rate `i` and `z'`
at rate `i' > i`, then `z' ≤ z`. -/
theorem le_of_isMaxOn_of_lt {i' z z' : ℝ} (hii : i < i')
    (hz : IsMaxOn (demandObj S σ i) (Set.Ici 0) z) (hz' : IsMaxOn (demandObj S σ i') (Set.Ici 0) z')
    (hz0 : 0 ≤ z) (hz0' : 0 ≤ z') : z' ≤ z := by
  have h1 : demandObj S σ i z' ≤ demandObj S σ i z := hz (Set.mem_Ici.mpr hz0')
  have h2 : demandObj S σ i' z ≤ demandObj S σ i' z' := hz' (Set.mem_Ici.mpr hz0)
  unfold demandObj at h1 h2
  nlinarith

open Classical in
/-- Nosal and Rocheteau (2011), Ch 4, p. 68, and Ch 6 (6.7): the money-demand function `z(i)`,
the solution of `max_{z ≥ 0} {−i z + σ S(z)}` (junk value `0` when there is none). -/
noncomputable def zD (S : ℝ → ℝ) (σ i : ℝ) : ℝ :=
  if h : ∃ z, 0 ≤ z ∧ IsMaxOn (demandObj S σ i) (Set.Ici 0) z then h.choose else 0

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 3, p. 67: for `i > 0`, `z(i)` solves the
money-demand problem. -/
theorem zD_spec (h : DemandShape S zbar) (hi : 0 < i) :
    0 ≤ zD S σ i ∧ IsMaxOn (demandObj S σ i) (Set.Ici 0) (zD S σ i) := by
  have hex : ∃ z, 0 ≤ z ∧ IsMaxOn (demandObj S σ i) (Set.Ici 0) z := by
    obtain ⟨z, hz, hmax⟩ := exists_isMaxOn (σ := σ) h hi
    exact ⟨z, hz.1, hmax⟩
  simp only [zD, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: for `i > 0` and `σ > 0`, `0 < z(i) < z̄`. -/
theorem zD_mem (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hσ : 0 < σ) (hi : 0 < i) :
    zD S σ i ∈ Set.Ioo 0 zbar :=
  ⟨pos_of_isMaxOn h hσ (zD_spec h hi).2 (zD_spec h hi).1,
    lt_zbar_of_isMaxOn h hd hσ hi (zD_spec h hi).2⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: `z(i)` satisfies the first-order condition
`σ S'(z(i)) = i`. -/
theorem zD_foc (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hσ : 0 < σ) (hi : 0 < i) :
    σ * deriv S (zD S σ i) = i :=
  foc_of_isMaxOn hd (zD_spec h hi).2 (zD_mem h hd hσ hi).1 (zD_mem h hd hσ hi).2

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: any `z ∈ (0, z̄)` with `σ S'(z) = i > 0` is
`z(i)`. -/
theorem zD_eq_of_hasDerivAt (h : DemandShape S zbar) (hσ : 0 < σ) (hi : 0 < i) {z s : ℝ}
    (hz0 : 0 < z) (hz1 : z < zbar) (hd : HasDerivAt S s z) (hfoc : σ * s = i) : zD S σ i = z :=
  isMaxOn_unique h hσ hi (zD_spec h hi).2 (isMaxOn_of_hasDerivAt h hσ hi hz0 hz1 hd hfoc)
    (zD_spec h hi).1 hz0.le

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.3, p. 68: the money-demand function is strictly
decreasing in the nominal rate `i > 0`. -/
theorem zD_strictAntiOn (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hσ : 0 < σ) :
    StrictAntiOn (zD S σ) (Set.Ioi 0) := by
  intro i (hi : 0 < i) i' (hi' : 0 < i') hii
  have hle := le_of_isMaxOn_of_lt hii (zD_spec (σ := σ) h hi).2 (zD_spec (σ := σ) h hi').2
    (zD_spec (σ := σ) h hi).1 (zD_spec (σ := σ) h hi').1
  refine lt_of_le_of_ne hle (fun heq => ?_)
  have h1 := zD_foc h hd hσ hi
  have h2 := zD_foc h hd hσ hi'
  rw [heq] at h2
  linarith

/-- Nosal and Rocheteau (2011), Ch 6, Section 6.8 (and Ch 4, (4.14)): the inverse money-demand
function `i(z) = σ S'(z)`. -/
noncomputable def iD (S : ℝ → ℝ) (σ z : ℝ) : ℝ := σ * deriv S z

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: `i(z(i)) = i`. -/
theorem iD_zD (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hσ : 0 < σ) (hi : 0 < i) :
    iD S σ (zD S σ i) = i :=
  zD_foc h hd hσ hi

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: `z(i(z)) = z` for `0 < z < z̄` with
`i(z) > 0`. -/
theorem zD_iD (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hσ : 0 < σ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < zbar) (hpos : 0 < iD S σ z) : zD S σ (iD S σ z) = z :=
  zD_eq_of_hasDerivAt h hσ hpos hz0 hz1 (hd.differentiableAt z hz0 hz1).hasDerivAt rfl

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: if `S` is strictly increasing on `[0, z̄]`,
then `i(z) > 0` for every `0 < z < z̄`. -/
theorem iD_pos (h : DemandShape S zbar) (hd : DemandSmooth S zbar)
    (hm : StrictMonoOn S (Set.Icc 0 zbar)) (hσ : 0 < σ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < zbar) :
    0 < iD S σ z :=
  mul_pos hσ (h.deriv_pos hm hz0 hz1 (hd.differentiableAt z hz0 hz1).hasDerivAt)

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, and Ch 6 (6.8): if `S` is strictly increasing on
`[0, z̄]`, then `z(i) → z̄` as `i → 0⁺`. -/
theorem tendsto_zD (h : DemandShape S zbar) (hd : DemandSmooth S zbar)
    (hm : StrictMonoOn S (Set.Icc 0 zbar)) (hσ : 0 < σ) :
    Tendsto (zD S σ) (𝓝[>] 0) (𝓝 zbar) := by
  have hzb := h.zbar_pos
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · set z' := (max a 0 + zbar) / 2 with hz'
    have hm0 : max a 0 < zbar := max_lt ha hzb
    have hz'0 : 0 < z' := by have := le_max_right a 0; rw [hz']; linarith
    have hz'1 : z' < zbar := by rw [hz']; linarith
    have ha' : a < z' := by have := le_max_left a 0; rw [hz']; linarith
    have hip := iD_pos h hd hm hσ hz'0 hz'1
    filter_upwards [Ioo_mem_nhdsGT hip] with j hj
    have := (zD_strictAntiOn h hd hσ).antitoneOn (Set.mem_Ioi.mpr hj.1)
      (Set.mem_Ioi.mpr hip) hj.2.le
    rw [zD_iD h hd hσ hz'0 hz'1 hip] at this
    linarith
  · filter_upwards [self_mem_nhdsWithin] with j (hj : 0 < j)
    exact (zD_mem h hd hσ hj).2.trans ha

/-- Nosal and Rocheteau (2011), Ch 4, p. 70: `S'` is strictly decreasing on `(0, z̄)`. -/
theorem deriv_strictAntiOn (h : DemandShape S zbar) (hd : DemandSmooth S zbar) :
    StrictAntiOn (deriv S) (Set.Ioo 0 zbar) :=
  (h.strictConcaveOn.subset Set.Ioo_subset_Icc_self (convex_Ioo 0 zbar)).strictAntiOn_deriv
    (fun x hx => hd.differentiableAt x hx.1 hx.2)

/-- Nosal and Rocheteau (2011), Ch 4, p. 70 (`∂q^ss/∂σ > 0`): for `i > 0`, real balances `z(i)`
are strictly increasing in the matching probability `σ`. -/
theorem zD_strictMonoOn_sigma (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hi : 0 < i) :
    StrictMonoOn (fun σ => zD S σ i) (Set.Ioi 0) := by
  intro σ (hσ : 0 < σ) σ' (hσ' : 0 < σ') hss
  have h1 := zD_foc h hd hσ hi
  have h2 := zD_foc h hd hσ' hi
  have m1 := zD_mem h hd hσ hi
  have m2 := zD_mem h hd hσ' hi
  simp only
  by_contra hle
  have hle' : zD S σ' i ≤ zD S σ i := not_lt.mp hle
  have hder : deriv S (zD S σ i) ≤ deriv S (zD S σ' i) :=
    (deriv_strictAntiOn h hd).antitoneOn m2 m1 hle'
  have hpos : 0 < deriv S (zD S σ' i) := by
    by_contra hneg
    have : σ' * deriv S (zD S σ' i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσ'.le (not_lt.mp hneg)
    linarith
  have : σ * deriv S (zD S σ i) < σ' * deriv S (zD S σ' i) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hder hσ.le) (mul_lt_mul_of_pos_right hss hpos)
  linarith

/-! ### Take-it-or-leave-it: the first-order condition (4.14) -/

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: the ratio `u'(q)/c'(q)`. -/
noncomputable def ratio (P : DMPrefs) (q : ℝ) : ℝ := deriv P.u q / deriv P.c q

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: the take-it-or-leave-it quantity
`q(i) = c⁻¹(z(i))` demanded at nominal rate `i`. -/
noncomputable def qD (P : DMPrefs) (σ i : ℝ) : ℝ := P.cinv (zD (tS P) σ i)

/-- Nosal and Rocheteau (2011), Ch 6, Section 6.8 (Ch 4 (4.14) inverted): the nominal rate at
which `q` is demanded, `i(q) = σ (u'(q)/c'(q) − 1)`. -/
noncomputable def iq (P : DMPrefs) (σ q : ℝ) : ℝ := σ * (ratio P q - 1)

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), Ch 4, p. 70: under `DMPrefs.Smooth`, `u'/c'` is strictly
decreasing on `(0, ∞)`. -/
theorem ratio_strictAntiOn (hS : P.Smooth) : StrictAntiOn (ratio P) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have hu : deriv P.u y < deriv P.u x :=
    (P.u_strictConcaveOn.subset (Set.Ioi_subset_Ici_self) (convex_Ioi 0)).strictAntiOn_deriv
      (fun q hq => hS.u_differentiableAt q hq) hx hy hxy
  have hc : deriv P.c x ≤ deriv P.c y := hS.deriv_c_mono hx hxy.le
  have hcx := hS.deriv_c_pos hx
  unfold ratio
  calc deriv P.u y / deriv P.c y ≤ deriv P.u y / deriv P.c x :=
        div_le_div_of_nonneg_left (hS.deriv_u_pos hy).le hcx hc
    _ < deriv P.u x / deriv P.c x := div_lt_div_of_pos_right hu hcx

/-- Nosal and Rocheteau (2011), Ch 4, p. 68 ((4.16), the bracket vanishes): under
`DMPrefs.Smooth`, `u'(q)/c'(q) ≤ 1` for `q ≥ q*`. -/
theorem ratio_le_one (hS : P.Smooth) {q : ℝ} (hq : P.qstar ≤ q) : ratio P q ≤ 1 := by
  have hq0 := P.qstar_pos.trans_le hq
  have hu : deriv P.u q ≤ deriv P.u P.qstar :=
    (P.u_strictConcaveOn.concaveOn.subset (Set.Ioi_subset_Ici_self) (convex_Ioi 0)).antitoneOn_deriv
      (fun q hq => hS.u_differentiableAt q hq) P.qstar_pos hq0 hq
  have hc := hS.deriv_c_mono P.qstar_pos hq
  rw [ratio, div_le_one (hS.deriv_c_pos hq0)]
  rw [hS.deriv_u_qstar] at hu
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 70, Fig. 4.4: under `DMPrefs.Smooth`,
`u'(q)/c'(q) > 1` for `0 < q < q*`. -/
theorem one_lt_ratio (hS : P.Smooth) {q : ℝ} (hq0 : 0 < q) (hq : q < P.qstar) : 1 < ratio P q := by
  have hz0 := P.c_pos hq0
  have hz1 : P.c q < P.c P.qstar :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hq0.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq
  have hd := hasDerivAt_tS hS hz0 hz1
  rw [P.cinv_c hq0.le] at hd
  have := tS_demandShape.deriv_pos tS_strictMonoOn hz0 hz1 hd
  unfold ratio
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: for take-it-or-leave-it offers,
`σ S'(z) = σ (u'(c⁻¹(z))/c'(c⁻¹(z)) − 1)` for `0 < z < c(q*)`. -/
theorem iD_tS (hS : P.Smooth) {z : ℝ} (hz0 : 0 < z) (hz1 : z < P.c P.qstar) :
    iD (tS P) σ z = iq P σ (P.cinv z) := by
  rw [iD, iq, ratio, (hasDerivAt_tS hS hz0 hz1).deriv]

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: for `i, σ > 0`, `0 < q(i) < q*` and
`c(q(i)) = z(i)`. -/
theorem qD_mem (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) :
    qD P σ i ∈ Set.Ioo 0 P.qstar ∧ P.c (qD P σ i) = zD (tS P) σ i := by
  have hm := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  refine ⟨⟨P.cinv_pos hm.1, ?_⟩, P.c_cinv hm.1.le⟩
  exact (P.cinv_lt_iff hm.1.le P.qstar_pos.le).mpr hm.2

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: the first-order condition of the buyer under
take-it-or-leave-it offers, `u'(q)/c'(q) = 1 + i/σ` at `q = q(i)`. -/
theorem ratio_qD (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) : ratio P (qD P σ i) = 1 + i / σ := by
  have hm := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  have hf := zD_foc (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  have := iD_tS (σ := σ) hS hm.1 hm.2
  rw [iD, hf, iq] at this
  unfold qD
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: `q(i)` is the unique positive solution of
`u'(q)/c'(q) = 1 + i/σ`. -/
theorem eq_qD_iff (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) {q : ℝ} (hq0 : 0 < q) :
    ratio P q = 1 + i / σ ↔ q = qD P σ i := by
  constructor
  · intro hr
    have hq : q < P.qstar := by
      by_contra hle
      have := ratio_le_one hS (not_lt.mp hle)
      have : 0 < i / σ := div_pos hi hσ
      linarith
    have hz0 := P.c_pos hq0
    have hz1 : P.c q < P.c P.qstar :=
      P.c_strictMonoOn (Set.mem_Ici.mpr hq0.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq
    have hd := hasDerivAt_tS hS hz0 hz1
    rw [P.cinv_c hq0.le] at hd
    have hfoc : σ * (deriv P.u q / deriv P.c q - 1) = i := by
      rw [show deriv P.u q / deriv P.c q = ratio P q from rfl, hr]
      field_simp
      ring
    have := zD_eq_of_hasDerivAt tS_demandShape hσ hi hz0 hz1 hd hfoc
    unfold qD
    rw [this, P.cinv_c hq0.le]
  · rintro rfl
    exact ratio_qD hS hσ hi

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.4, p. 70, and Ch 6 (6.8): `q(i)` is strictly
decreasing in `i > 0`. -/
theorem qD_strictAntiOn (hS : P.Smooth) (hσ : 0 < σ) : StrictAntiOn (qD P σ) (Set.Ioi 0) := by
  intro i (hi : 0 < i) j (hj : 0 < j) hij
  have hmi := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  have hmj := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hj
  exact P.cinv_strictMonoOn (Set.mem_Ici.mpr hmj.1.le) (Set.mem_Ici.mpr hmi.1.le)
    (zD_strictAntiOn tS_demandShape (tS_demandSmooth hS) hσ hi hj hij)

/-- Nosal and Rocheteau (2011), Ch 4, p. 70 (`∂q/∂σ > 0`): for `i > 0`, `q(i)` is strictly
increasing in `σ`. -/
theorem qD_strictMonoOn_sigma (hS : P.Smooth) (hi : 0 < i) :
    StrictMonoOn (fun σ => qD P σ i) (Set.Ioi 0) := by
  intro σ (hσ : 0 < σ) σ' (hσ' : 0 < σ') hss
  have hm := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  have hm' := zD_mem (σ := σ') tS_demandShape (tS_demandSmooth hS) hσ' hi
  exact P.cinv_strictMonoOn (Set.mem_Ici.mpr hm.1.le) (Set.mem_Ici.mpr hm'.1.le)
    (zD_strictMonoOn_sigma tS_demandShape (tS_demandSmooth hS) hi hσ hσ' hss)

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, and Ch 6 (6.8): `q(i) → q*` as `i → 0⁺`. -/
theorem tendsto_qD (hS : P.Smooth) (hσ : 0 < σ) : Tendsto (qD P σ) (𝓝[>] 0) (𝓝 P.qstar) := by
  have h := tendsto_zD (σ := σ) tS_demandShape (tS_demandSmooth hS) tS_strictMonoOn hσ
  have hc := (P.cinv_continuousAt (zbar_pos P)).tendsto
  rw [P.cinv_c P.qstar_pos.le] at hc
  exact hc.comp h

/-- Nosal and Rocheteau (2011), Ch 6, Section 6.8 (Ch 4 (4.14) inverted): `i(q(i)) = i`. -/
theorem iq_qD (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) : iq P σ (qD P σ i) = i := by
  rw [iq, ratio_qD hS hσ hi]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 6, Section 6.8 (Ch 4 (4.14) inverted): for `0 < q < q*`,
`i(q) > 0` and `q(i(q)) = q`. -/
theorem qD_iq (hS : P.Smooth) (hσ : 0 < σ) {q : ℝ} (hq0 : 0 < q) (hq : q < P.qstar) :
    0 < iq P σ q ∧ qD P σ (iq P σ q) = q := by
  have hpos : 0 < iq P σ q := mul_pos hσ (by linarith [one_lt_ratio hS hq0 hq])
  refine ⟨hpos, ((eq_qD_iff hS hσ hpos hq0).mp ?_).symm⟩
  rw [iq]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 1, p. 66, take-it-or-leave-it: no solution
when `i < 0`. -/
theorem tioli_not_exists_of_neg (hσ : 0 ≤ σ) (hi : i < 0) :
    ¬ ∃ z, IsMaxOn (demandObj (tS P) σ i) (Set.Ici 0) z :=
  not_exists_isMaxOn_of_neg (fun _ hz => (tioli P).Sb_nonneg hz) hσ hi

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 2, p. 67, take-it-or-leave-it: when `i = 0`
the solutions are exactly `z ≥ c(q*)`. -/
theorem tioli_isMaxOn_zero_iff (hσ : 0 < σ) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (tS P) σ 0) (Set.Ici 0) z ↔ P.c P.qstar ≤ z :=
  isMaxOn_zero_iff tS_demandShape tS_strictMonoOn hσ hz

/-- Nosal and Rocheteau (2011), Ch 4, (4.13)–(4.14), case 3, p. 67, take-it-or-leave-it: when
`i > 0` the solutions are exactly `z = c(q(i))`. -/
theorem tioli_isMaxOn_iff (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (tS P) σ i) (Set.Ici 0) z ↔ z = P.c (qD P σ i) := by
  rw [(qD_mem hS hσ hi).2]
  constructor
  · intro hmax
    exact isMaxOn_unique tS_demandShape hσ hi hmax (zD_spec tS_demandShape hi).2 hz
      (zD_spec tS_demandShape hi).1
  · rintro rfl
    exact (zD_spec tS_demandShape hi).2

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, example `u = 2√q`, `c = q` (with `q* = 1`): the
money-demand quantity is `q(i) = (σ/(σ + i))²`. -/
theorem sqrtLinear_qD (hσ : 0 < σ) (hi : 0 < i) :
    qD Examples.sqrtLinear σ i = (σ / (σ + i)) ^ 2 := by
  have hq0 : 0 < (σ / (σ + i)) ^ 2 := by positivity
  refine ((eq_qD_iff Examples.sqrtLinear_smooth hσ hi hq0).mp ?_).symm
  have hs : Real.sqrt ((σ / (σ + i)) ^ 2) = σ / (σ + i) :=
    Real.sqrt_sq (div_pos hσ (by linarith)).le
  have hu : HasDerivAt Examples.sqrtLinear.u (2 * (1 / (2 * Real.sqrt ((σ / (σ + i)) ^ 2))))
      ((σ / (σ + i)) ^ 2) :=
    HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hq0.ne')
  have hc : HasDerivAt Examples.sqrtLinear.c 1 ((σ / (σ + i)) ^ 2) := hasDerivAt_id _
  rw [ratio, hu.deriv, hc.deriv, hs]
  field_simp

end NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Equilibrium with divisible money

Nosal and Rocheteau (2011), Chapter 4, Section 4.1, pp. 62–69, eqs. (4.1)–(4.4), (4.11)–(4.16)
and the feasibility bound of p. 69.

* (4.1)–(4.4): the CM value function is linear, `W_t(m) = φ_t m + W_t(0)` (`cm_linear`, the core
  lemma `CentralMarket.W_money_linear`).
* (4.11)–(4.13): substituting the buyer's DM value `V_{t+1}(m) = σ S(φ_{t+1} m) + φ_{t+1} m +
  W_{t+1}(0)` into (4.3) leaves the problem `max_{m ≥ 0} −(φ_t − β φ_{t+1}) m + β σ S(φ_{t+1} m)`
  (`cm_objective_eq`), which is `β` times (4.13) and, in real balances `z = φ_{t+1} m`, `β` times
  the money-demand problem at the nominal rate `1 + i = φ_t/(β φ_{t+1})`
  (`buyerObj_eq_demandObj`). Its solutions (T4.4): none if `φ_t < β φ_{t+1}`
  (`buyerArgmax_of_lt`), all `m ≥ c(q*)/φ_{t+1}` if `φ_t = β φ_{t+1}` (`buyerArgmax_of_eq`),
  and the unique `m` solving (4.14) if `φ_t > β φ_{t+1}` (`buyerArgmax_of_gt`, `foc_eq_414`).
  The seller's problem (4.15) (`sellerArgmax_of_lt`, `sellerArgmax_of_eq`, `sellerArgmax_of_gt`).
* T4.5: the aggregate demand correspondence `M^d(φ_t)` (`aggDemand_of_eq`, `aggDemand_of_gt`)
  and market clearing `M ∈ M^d(φ_t)` iff the difference equation (4.16)
  `φ_t = β φ_{t+1} [1 + σ (u'(q)/c'(q) − 1)^+]`, `q = c⁻¹(φ_{t+1} M)` (`marketClears_iff`;
  also for `φ_{t+1} = 0`). An equilibrium is a sequence `φ : ℕ → ℝ`, `φ_t ≥ 0`, solving (4.16)
  (`IsEquilibrium`, `isEquilibrium_iff_marketClears`); it is either identically zero or
  everywhere positive (`IsEquilibrium.eq_zero_or_pos`).
* T4.6: the feasibility bound `φ_t M ≤ σ (u(q*) − c(q*))/(1 − β)` (`feasibility_bound`), from the
  book's welfare accounting, which we state as the buyer's value recursions along the path
  (bounded values, optimal holdings `M`, the option of holding no money). The difference
  equation alone does not imply the bound: paths with `φ_{t+1} M ≥ c(q*)` grow like `β^{−t}`.
-/

namespace NosalRocheteau.MoneyInEquilibrium.Equilibrium

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-- Nosal and Rocheteau (2011), Ch 4, (4.1)–(4.3), p. 63 (T4.1): the buyer's CM value function is
linear in money, `W_t(m) = φ_t m + W_t(0)`, with holdings `m' ∈ ℝ₊` (core lemma
`CentralMarket.W_money_linear`). -/
theorem cm_linear {φ β : ℝ} {V : ℝ → ℝ}
    (hb : BddAbove (CentralMarket.contObj (fun m => φ * m) β V '' Set.Ici 0)) (m : ℝ) :
    CentralMarket.W (Set.Ici 0) (fun m => φ * m) β V m =
      φ * m + CentralMarket.W (Set.Ici 0) (fun m => φ * m) β V 0 :=
  CentralMarket.W_money_linear ⟨0, le_rfl⟩ hb m

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, multiplied by `β`: the buyer's CM choice of
money `m`, `−(φ_t − β φ_{t+1}) m + β σ S(φ_{t+1} m)`. -/
noncomputable def buyerObj (P : DMPrefs) (β σ φt φt1 m : ℝ) : ℝ :=
  -(φt - β * φt1) * m + β * σ * tS P (φt1 * m)

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), Ch 4, (4.3) and (4.12)–(4.13), p. 66: with the buyer's DM value
`V_{t+1}(m) = σ S(φ_{t+1} m) + φ_{t+1} m + W_{t+1}(0)` (`Vb_tioli`), the CM objective
`−φ_t m + β V_{t+1}(m)` is `β W_{t+1}(0)` plus the objective of (4.13). -/
theorem cm_objective_eq {β σ φt φt1 : ℝ} {W : ℝ → ℝ} (hφ1 : 0 < φt1)
    (hW : ∀ m, W m = φt1 * m + W 0) (m : ℝ) :
    -(φt * m) + β * DecentralMarket.Vb σ P.u W (fun m => (offer P φt1 m).1)
      (fun m => (offer P φt1 m).2) m = β * W 0 + buyerObj P β σ φt φt1 m := by
  rw [Vb_tioli hφ1 hW m, buyerObj]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66: for `φ_{t+1} > 0`, (4.13) is `β` times the
money-demand problem in real balances `z = φ_{t+1} m` at the nominal rate
`i = φ_t/(β φ_{t+1}) − 1`. -/
theorem buyerObj_eq_demandObj {β σ φt φt1 : ℝ} (hβ : 0 < β) (hφ1 : 0 < φt1) (m : ℝ) :
    buyerObj P β σ φt φt1 m = β * demandObj (tS P) σ (φt / (β * φt1) - 1) (φt1 * m) := by
  unfold buyerObj demandObj
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: the nominal rate of (4.13) is
`i = (φ_t/φ_{t+1} − β)/β`. -/
theorem rate_eq {β φt φt1 : ℝ} (hβ : 0 < β) (hφ1 : 0 < φt1) :
    φt / (β * φt1) - 1 = (φt / φt1 - β) / β := by
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66: the buyer's optimal money holdings. -/
def buyerArgmax (P : DMPrefs) (β σ φt φt1 : ℝ) : Set ℝ :=
  {m | 0 ≤ m ∧ IsMaxOn (buyerObj P β σ φt φt1) (Set.Ici 0) m}

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66: for `φ_{t+1} > 0`, `m` solves (4.13) iff
`z = φ_{t+1} m` solves the money-demand problem. -/
theorem mem_buyerArgmax_iff {β σ φt φt1 m : ℝ} (hβ : 0 < β) (hφ1 : 0 < φt1) :
    m ∈ buyerArgmax P β σ φt φt1 ↔
      0 ≤ m ∧ IsMaxOn (demandObj (tS P) σ (φt / (β * φt1) - 1)) (Set.Ici 0) (φt1 * m) := by
  simp only [buyerArgmax, Set.mem_ofPred_eq]
  refine and_congr_right (fun _ => ⟨fun h y (hy : 0 ≤ y) => ?_, fun h y (hy : 0 ≤ y) => ?_⟩)
  · have h1 : buyerObj P β σ φt φt1 (y / φt1) ≤ buyerObj P β σ φt φt1 m :=
      h (Set.mem_Ici.mpr (div_nonneg hy hφ1.le))
    rw [buyerObj_eq_demandObj hβ hφ1, buyerObj_eq_demandObj hβ hφ1,
      mul_div_cancel₀ _ hφ1.ne'] at h1
    exact le_of_mul_le_mul_left h1 hβ
  · have h1 := h (Set.mem_Ici.mpr (mul_nonneg hφ1.le hy))
    change buyerObj P β σ φt φt1 y ≤ buyerObj P β σ φt φt1 m
    rw [buyerObj_eq_demandObj hβ hφ1, buyerObj_eq_demandObj hβ hφ1]
    exact mul_le_mul_of_nonneg_left h1 hβ.le

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 1, p. 66 (T4.4): if `φ_t/φ_{t+1} < β` the
buyer's problem has no solution. -/
theorem buyerArgmax_of_lt {β σ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (hφ1 : 0 < φt1)
    (h : φt < β * φt1) : buyerArgmax P β σ φt φt1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem (fun m hm => ?_)
  rw [mem_buyerArgmax_iff hβ hφ1] at hm
  have hi : φt / (β * φt1) - 1 < 0 := by
    rw [sub_neg, div_lt_one (mul_pos hβ hφ1)]; exact h
  exact tioli_not_exists_of_neg hσ hi ⟨_, hm.2⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 2, p. 67 (T4.4): if `φ_t/φ_{t+1} = β` the
buyer's solutions are all `m ≥ c(q*)/φ_{t+1}`. -/
theorem buyerArgmax_of_eq {β σ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hφ1 : 0 < φt1)
    (h : φt = β * φt1) : buyerArgmax P β σ φt φt1 = Set.Ici (P.c P.qstar / φt1) := by
  ext m
  rw [mem_buyerArgmax_iff hβ hφ1, h, div_self (mul_pos hβ hφ1).ne', sub_self, Set.mem_Ici,
    div_le_iff₀ hφ1]
  constructor
  · rintro ⟨hm, hmax⟩
    rw [mul_comm]
    exact (tioli_isMaxOn_zero_iff hσ (mul_nonneg hφ1.le hm)).mp hmax
  · intro hm
    have hm0 : 0 ≤ m := by
      have := zbar_pos P
      by_contra hneg
      nlinarith
    refine ⟨hm0, (tioli_isMaxOn_zero_iff hσ (mul_nonneg hφ1.le hm0)).mpr ?_⟩
    rw [mul_comm]
    exact hm

/-- Nosal and Rocheteau (2011), Ch 4, (4.13)–(4.14), case 3, p. 67 (T4.4): if
`φ_t/φ_{t+1} > β` the buyer's problem has the unique solution `m = c(q(i))/φ_{t+1}` with
`i = φ_t/(β φ_{t+1}) − 1 > 0`. -/
theorem buyerArgmax_of_gt (hS : P.Smooth) {β σ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hφ1 : 0 < φt1) (h : β * φt1 < φt) :
    buyerArgmax P β σ φt φt1 = {P.c (qD P σ (φt / (β * φt1) - 1)) / φt1} := by
  have hi : 0 < φt / (β * φt1) - 1 := by
    rw [sub_pos, one_lt_div (mul_pos hβ hφ1)]; exact h
  ext m
  rw [mem_buyerArgmax_iff hβ hφ1, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hmax⟩
    rw [eq_div_iff hφ1.ne', mul_comm]
    exact (tioli_isMaxOn_iff hS hσ hi (mul_nonneg hφ1.le hm)).mp hmax
  · intro hm
    have hm0 : 0 ≤ m := by
      rw [hm]; exact div_nonneg (P.c_nonneg (qD_mem hS hσ hi).1.1.le) hφ1.le
    refine ⟨hm0, (tioli_isMaxOn_iff hS hσ hi (mul_nonneg hφ1.le hm0)).mpr ?_⟩
    rw [hm, mul_div_cancel₀ _ hφ1.ne']

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: if `φ_t/φ_{t+1} > β`, the buyer's solution
`m` satisfies `u'(q)/c'(q) = 1 + (1/σ)(φ_t/φ_{t+1} − β)/β` at `q = c⁻¹(φ_{t+1} m)`, and spends
all his money, `c(q) = φ_{t+1} m < c(q*)`. -/
theorem foc_eq_414 (hS : P.Smooth) {β σ φt φt1 m : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hφ1 : 0 < φt1) (h : β * φt1 < φt) (hm : m ∈ buyerArgmax P β σ φt φt1) :
    ratio P (P.cinv (φt1 * m)) = 1 + 1 / σ * ((φt / φt1 - β) / β) ∧
      P.c (P.cinv (φt1 * m)) = φt1 * m ∧ φt1 * m < P.c P.qstar := by
  have hi : 0 < φt / (β * φt1) - 1 := by
    rw [sub_pos, one_lt_div (mul_pos hβ hφ1)]; exact h
  rw [buyerArgmax_of_gt hS hβ hσ hφ1 h, Set.mem_singleton_iff] at hm
  have hz : φt1 * m = P.c (qD P σ (φt / (β * φt1) - 1)) := by
    rw [hm, mul_div_cancel₀ _ hφ1.ne']
  have hq := qD_mem hS hσ hi
  have hc := P.c_strictMonoOn (Set.mem_Ici.mpr hq.1.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq.1.2
  rw [hz, P.cinv_c hq.1.1.le, ratio_qD hS hσ hi, rate_eq hβ hφ1]
  rw [rate_eq hβ hφ1] at hc
  exact ⟨by ring, rfl, hc⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.15), p. 67, multiplied by `β φ_{t+1}`: the seller's
choice of money, `−(φ_t − β φ_{t+1}) m`. -/
def sellerObj (β φt φt1 m : ℝ) : ℝ := -(φt - β * φt1) * m

/-- Nosal and Rocheteau (2011), Ch 4, (4.15), p. 67: the seller's optimal money holdings. -/
def sellerArgmax (β φt φt1 : ℝ) : Set ℝ := {m | 0 ≤ m ∧ IsMaxOn (sellerObj β φt φt1) (Set.Ici 0) m}

/-- Nosal and Rocheteau (2011), Ch 4, p. 67: the seller's DM value with take-it-or-leave-it
offers is `V^s(m) = φ m + W^s(0)`: the seller has no surplus, `c(q) = φ d`. -/
theorem Vs_tioli {σ φ m z : ℝ} {Ws : ℝ → ℝ} (hφ : 0 < φ) (hW : ∀ m, Ws m = φ * m + Ws 0) :
    DecentralMarket.Vs σ P.c Ws (offer P φ z).1 (offer P φ z).2 m = φ * m + Ws 0 := by
  rw [DecentralMarket.Vs_linear hW]
  simp only [offer]
  rw [mul_div_cancel₀ _ hφ.ne']
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.15), p. 67: if `φ_t/φ_{t+1} < β` the seller's problem
has no solution. -/
theorem sellerArgmax_of_lt {β φt φt1 : ℝ} (h : φt < β * φt1) : sellerArgmax β φt φt1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem (fun m ⟨hm, hmax⟩ => ?_)
  have h1 : sellerObj β φt φt1 (m + 1) ≤ sellerObj β φt φt1 m :=
    hmax (Set.mem_Ici.mpr (by linarith))
  unfold sellerObj at h1
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.15), p. 67: if `φ_t/φ_{t+1} = β` the seller is
indifferent among all `m ≥ 0`. -/
theorem sellerArgmax_of_eq {β φt φt1 : ℝ} (h : φt = β * φt1) :
    sellerArgmax β φt φt1 = Set.Ici 0 := by
  ext m
  simp only [sellerArgmax, Set.mem_ofPred_eq, Set.mem_Ici]
  refine ⟨fun h' => h'.1, fun hm => ⟨hm, fun y _ => ?_⟩⟩
  change sellerObj β φt φt1 y ≤ sellerObj β φt φt1 m
  simp [sellerObj, h]

/-- Nosal and Rocheteau (2011), Ch 4, (4.15), p. 67: if `φ_t/φ_{t+1} > β` the seller holds no
money. -/
theorem sellerArgmax_of_gt {β φt φt1 : ℝ} (h : β * φt1 < φt) : sellerArgmax β φt φt1 = {0} := by
  ext m
  simp only [sellerArgmax, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hmax⟩
    have h1 : sellerObj β φt φt1 0 ≤ sellerObj β φt φt1 m := hmax (Set.mem_Ici.mpr le_rfl)
    unfold sellerObj at h1
    nlinarith
  · rintro rfl
    refine ⟨le_rfl, fun y (hy : 0 ≤ y) => ?_⟩
    change sellerObj β φt φt1 y ≤ sellerObj β φt φt1 0
    unfold sellerObj
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 67: the aggregate money demand correspondence
`M^d(φ_t)`, the sums of the buyers' and the sellers' optimal holdings (unit measures). -/
def aggDemand (P : DMPrefs) (β σ φt φt1 : ℝ) : Set ℝ :=
  {m | ∃ mb ∈ buyerArgmax P β σ φt φt1, ∃ ms ∈ sellerArgmax β φt φt1, m = mb + ms}

/-- Nosal and Rocheteau (2011), Ch 4, p. 67, Fig. 4.3 (T4.5): if `φ_t = β φ_{t+1}`,
`M^d(φ_t) = [c(q*)/φ_{t+1}, ∞)`. -/
theorem aggDemand_of_eq {β σ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hφ1 : 0 < φt1)
    (h : φt = β * φt1) : aggDemand P β σ φt φt1 = Set.Ici (P.c P.qstar / φt1) := by
  ext m
  simp only [aggDemand, buyerArgmax_of_eq hβ hσ hφ1 h, sellerArgmax_of_eq h, Set.mem_Ici,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨mb, hmb, ms, hms, rfl⟩
    linarith
  · intro hm
    exact ⟨m, hm, 0, le_rfl, by ring⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 67, Fig. 4.3 (T4.5): if `φ_t > β φ_{t+1}`,
`M^d(φ_t) = {m}` with `m` solving (4.14). -/
theorem aggDemand_of_gt (hS : P.Smooth) {β σ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hφ1 : 0 < φt1) (h : β * φt1 < φt) :
    aggDemand P β σ φt φt1 = {P.c (qD P σ (φt / (β * φt1) - 1)) / φt1} := by
  ext m
  simp only [aggDemand, buyerArgmax_of_gt hS hβ hσ hφ1 h, sellerArgmax_of_gt h,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨mb, rfl, ms, rfl, rfl⟩
    ring
  · intro hm
    exact ⟨_, rfl, 0, rfl, by rw [hm]; ring⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 67 (T4.5): if `φ_t < β φ_{t+1}`, `M^d(φ_t)` is empty. -/
theorem aggDemand_of_lt {β σ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (hφ1 : 0 < φt1)
    (h : φt < β * φt1) : aggDemand P β σ φt φt1 = ∅ := by
  ext m
  simp only [aggDemand, buyerArgmax_of_lt hβ hσ hφ1 h, Set.mem_empty_iff_false, false_and,
    exists_false, Set.mem_ofPred_eq]

/-- Nosal and Rocheteau (2011), Ch 4, p. 68: the money market clears, `M ∈ M^d(φ_t)`. -/
def MarketClears (P : DMPrefs) (β σ M φt φt1 : ℝ) : Prop := M ∈ aggDemand P β σ φt φt1

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68: the right side of the difference equation,
`Γ(φ_{t+1}) = β φ_{t+1} [1 + σ (u'(q)/c'(q) − 1)^+]` with `q = c⁻¹(φ_{t+1} M)`. -/
noncomputable def Gamma (P : DMPrefs) (β σ M x : ℝ) : ℝ :=
  β * x * (1 + σ * max (ratio P (P.cinv (x * M)) - 1) 0)

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68: `Γ(0) = 0`. -/
theorem Gamma_zero {β σ M : ℝ} : Gamma P β σ M 0 = 0 := by simp [Gamma]

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68: `Γ(x) ≥ β x` for `x ≥ 0`, `σ ≥ 0`, `β ≥ 0`. -/
theorem le_Gamma {β σ M x : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hx : 0 ≤ x) :
    β * x ≤ Gamma P β σ M x := by
  unfold Gamma
  have : 0 ≤ σ * max (ratio P (P.cinv (x * M)) - 1) 0 := mul_nonneg hσ (le_max_right _ _)
  have hbx : 0 ≤ β * x := mul_nonneg hβ hx
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 71: `Γ(x) = β x` when `x M ≥ c(q*)` (the liquidity factor
vanishes). -/
theorem Gamma_of_le (hS : P.Smooth) {β σ M x : ℝ} (hx : 0 ≤ x * M) (h : P.c P.qstar ≤ x * M) :
    Gamma P β σ M x = β * x := by
  have hq : P.qstar ≤ P.cinv (x * M) := by
    rw [← P.cinv_c P.qstar_pos.le]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg P.qstar_pos.le))
      (Set.mem_Ici.mpr hx) h
  have := ratio_le_one hS hq
  rw [Gamma, max_eq_right (by linarith)]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68, and appendix p. 93: `Γ(x) =
β x [1 + σ (u'(q)/c'(q) − 1)]` with `q = c⁻¹(x M) < q*` when `0 < x M < c(q*)`. -/
theorem Gamma_of_lt (hS : P.Smooth) {β σ M x : ℝ} (hx : 0 < x * M) (h : x * M < P.c P.qstar) :
    Gamma P β σ M x = β * x * (1 + σ * (ratio P (P.cinv (x * M)) - 1)) := by
  have hq : P.cinv (x * M) < P.qstar := (P.cinv_lt_iff hx.le P.qstar_pos.le).mpr h
  have := one_lt_ratio hS (P.cinv_pos hx) hq
  rw [Gamma, max_eq_left (by linarith)]

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68 (T4.5): for `φ_t, φ_{t+1} ≥ 0`, the money
market clears iff `φ_t = Γ(φ_{t+1})`, the difference equation (4.16). -/
theorem marketClears_iff (hS : P.Smooth) {β σ M φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hM : 0 < M) (hφt : 0 ≤ φt) (hφ1 : 0 ≤ φt1) :
    MarketClears P β σ M φt φt1 ↔ φt = Gamma P β σ M φt1 := by
  rcases hφ1.lt_or_eq with hφ1 | hφ1
  · rcases lt_trichotomy φt (β * φt1) with hlt | heq | hgt
    · rw [MarketClears, aggDemand_of_lt hβ hσ.le hφ1 hlt]
      simp only [Set.mem_empty_iff_false, false_iff]
      intro he
      have := le_Gamma (P := P) (M := M) hβ.le hσ.le hφ1.le
      linarith
    · rw [MarketClears, aggDemand_of_eq hβ hσ hφ1 heq, Set.mem_Ici, div_le_iff₀ hφ1]
      constructor
      · intro hle
        rw [Gamma_of_le hS (by positivity) (by linarith), heq]
      · intro hG
        by_contra hlt
        have hlt' : φt1 * M < P.c P.qstar := by linarith
        have hpos : 0 < φt1 * M := mul_pos hφ1 hM
        rw [Gamma_of_lt hS hpos hlt'] at hG
        have h1 := one_lt_ratio hS (P.cinv_pos hpos)
          ((P.cinv_lt_iff hpos.le P.qstar_pos.le).mpr hlt')
        have : 0 < β * φt1 * (σ * (ratio P (P.cinv (φt1 * M)) - 1)) :=
          mul_pos (mul_pos hβ hφ1) (mul_pos hσ (by linarith))
        nlinarith
    · have hi : 0 < φt / (β * φt1) - 1 := by
        rw [sub_pos, one_lt_div (mul_pos hβ hφ1)]; exact hgt
      have hq := qD_mem hS hσ hi
      rw [MarketClears, aggDemand_of_gt hS hβ hσ hφ1 hgt, Set.mem_singleton_iff,
        eq_div_iff hφ1.ne']
      constructor
      · intro hMe
        have hpos : 0 < M * φt1 := mul_pos hM hφ1
        have hlt : φt1 * M < P.c P.qstar := by
          rw [mul_comm, hMe]
          exact P.c_strictMonoOn (Set.mem_Ici.mpr hq.1.1.le) (Set.mem_Ici.mpr P.qstar_pos.le)
            hq.1.2
        rw [Gamma_of_lt hS (by linarith) hlt, mul_comm φt1 M, hMe, P.cinv_c hq.1.1.le,
          ratio_qD hS hσ hi]
        field_simp
        ring
      · intro hG
        have hpos : 0 < φt1 * M := mul_pos hφ1 hM
        rcases lt_or_ge (φt1 * M) (P.c P.qstar) with hlt | hge
        · rw [Gamma_of_lt hS hpos hlt] at hG
          have hr : ratio P (P.cinv (φt1 * M)) = 1 + (φt / (β * φt1) - 1) / σ := by
            rw [hG]
            field_simp
            ring
          have := (eq_qD_iff hS hσ hi (P.cinv_pos hpos)).mp hr
          rw [← this, P.c_cinv hpos.le, mul_comm]
        · rw [Gamma_of_le hS hpos.le hge] at hG
          linarith
  · subst hφ1
    have hb : buyerObj P β σ φt 0 = fun m => -(φt - β * 0) * m := by
      funext m
      simp [buyerObj, tS, (tioli P).Sb_zero]
    rw [MarketClears, Gamma_zero]
    rcases hφt.lt_or_eq with hpos | hzero
    · constructor
      · rintro ⟨mb, ⟨hmb, hmaxb⟩, ms, ⟨hms, hmaxs⟩, hsum⟩
        have hs0 : ms = 0 := by
          have h1 : sellerObj β φt 0 0 ≤ sellerObj β φt 0 ms := hmaxs (Set.mem_Ici.mpr le_rfl)
          unfold sellerObj at h1
          nlinarith
        have hb0 : mb = 0 := by
          have h1 : buyerObj P β σ φt 0 0 ≤ buyerObj P β σ φt 0 mb :=
            hmaxb (Set.mem_Ici.mpr le_rfl)
          rw [hb] at h1
          nlinarith
        rw [hs0, hb0] at hsum
        linarith
      · intro h; linarith
    · subst hzero
      refine iff_of_true ?_ rfl
      refine ⟨M, ⟨hM.le, fun y _ => ?_⟩, 0, ⟨le_rfl, fun y _ => ?_⟩, by ring⟩
      · change buyerObj P β σ 0 0 y ≤ buyerObj P β σ 0 0 M
        rw [hb]; simp
      · change sellerObj β 0 0 y ≤ sellerObj β 0 0 0
        simp [sellerObj]

/-- Nosal and Rocheteau (2011), Ch 4, p. 69: an equilibrium of the economy with divisible money is
a sequence `φ_t ≥ 0` solving the difference equation (4.16). -/
def IsEquilibrium (P : DMPrefs) (β σ M : ℝ) (φ : ℕ → ℝ) : Prop :=
  ∀ t, 0 ≤ φ t ∧ φ t = Gamma P β σ M (φ (t + 1))

/-- Nosal and Rocheteau (2011), Ch 4, pp. 68–69 (T4.5): `φ` is an equilibrium iff the money
market clears in every period. -/
theorem isEquilibrium_iff_marketClears (hS : P.Smooth) {β σ M : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hM : 0 < M) (φ : ℕ → ℝ) :
    IsEquilibrium P β σ M φ ↔ ∀ t, 0 ≤ φ t ∧ MarketClears P β σ M (φ t) (φ (t + 1)) := by
  constructor
  · intro h t
    exact ⟨(h t).1, (marketClears_iff hS hβ hσ hM (h t).1 (h (t + 1)).1).mpr (h t).2⟩
  · intro h t
    exact ⟨(h t).1, (marketClears_iff hS hβ hσ hM (h t).1 (h (t + 1)).1).mp (h t).2⟩

/-- Nosal and Rocheteau (2011), Ch 4, pp. 69–70: in an equilibrium money is either never valued
or always valued. -/
theorem IsEquilibrium.eq_zero_or_pos {β σ M : ℝ} {φ : ℕ → ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ)
    (h : IsEquilibrium P β σ M φ) : (∀ t, φ t = 0) ∨ (∀ t, 0 < φ t) := by
  have step : ∀ t, φ t = 0 ↔ φ (t + 1) = 0 := by
    intro t
    constructor
    · intro h0
      by_contra hne
      have hpos : 0 < φ (t + 1) := lt_of_le_of_ne (h (t + 1)).1 (Ne.symm hne)
      have := le_Gamma (P := P) (M := M) hβ.le hσ (h (t + 1)).1
      rw [← (h t).2, h0] at this
      nlinarith
    · intro h1
      rw [(h t).2, h1, Gamma_zero]
  have hall : ∀ t, φ t = 0 ↔ φ 0 = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih => rw [← step n, ih]
  by_cases h0 : φ 0 = 0
  · exact Or.inl (fun t => (hall t).mpr h0)
  · exact Or.inr (fun t => lt_of_le_of_ne (h t).1 (fun he => h0 ((hall t).mp he.symm)))

/-- Nosal and Rocheteau (2011), Ch 4, p. 69 (T4.6): the feasibility bound. Let `V_t` and `W_t` be
the buyer's DM value at holdings `M` and CM value at `0` along the path `φ`, bounded, with
`V_t = σ S(φ_t M) + φ_t M + W_t` ((4.11)–(4.12)), `W_t = −φ_t M + β V_{t+1}` ((4.3) at the optimal
holdings `M`) and `β W_{t+1} ≤ W_t` (the option of holding no money, `V_{t+1}(0) = W_{t+1}`).
Then real balances never exceed the discounted maximal match surplus:
`φ_t M ≤ σ (u(q*) − c(q*))/(1 − β)`. -/
theorem feasibility_bound {β σ M : ℝ} {φ V W : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hσ : 0 ≤ σ)
    (hM : 0 ≤ M) (hφ : ∀ t, 0 ≤ φ t)
    (hV : ∀ t, V t = σ * tS P (φ t * M) + φ t * M + W t)
    (hW : ∀ t, W t = -(φ t * M) + β * V (t + 1)) (hW0 : ∀ t, β * W (t + 1) ≤ W t)
    (hB : ∃ B, ∀ t, |V t| ≤ B ∧ |W t| ≤ B) (t : ℕ) :
    φ t * M ≤ σ * P.surplus P.qstar / (1 - β) := by
  obtain ⟨B, hB⟩ := hB
  have hβpow : Tendsto (fun n : ℕ => β ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
  -- `W_t ≥ 0`
  have hWiter : ∀ n s, β ^ n * W (s + n) ≤ W s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      have h1 := hW0 (s + n)
      have h2 := ih s
      have hp : 0 ≤ β ^ n := pow_nonneg hβ0 n
      calc β ^ (n + 1) * W (s + (n + 1)) = β ^ n * (β * W (s + n + 1)) := by
            rw [pow_succ, ← add_assoc]; ring
        _ ≤ β ^ n * W (s + n) := mul_le_mul_of_nonneg_left h1 hp
        _ ≤ W s := h2
  have hWnn : 0 ≤ W t := by
    have hlim : Tendsto (fun n : ℕ => β ^ n * (-B)) atTop (𝓝 0) := by
      simpa using hβpow.mul_const (-B)
    refine le_of_tendsto' hlim (fun n => ?_)
    have hb := (abs_le.mp (hB (t + n)).2).1
    have hp : 0 ≤ β ^ n := pow_nonneg hβ0 n
    exact (mul_le_mul_of_nonneg_left hb hp).trans (hWiter n t)
  -- `V_t ≤ σ S* / (1 − β)`
  set K := σ * P.surplus P.qstar / (1 - β) with hK
  have hKrec : K = σ * P.surplus P.qstar + β * K := by
    have h1b : (1 : ℝ) - β ≠ 0 := (by linarith : (0 : ℝ) < 1 - β).ne'
    rw [hK]; field_simp; ring
  have hVrec : ∀ s, V s = σ * tS P (φ s * M) + β * V (s + 1) := by
    intro s; rw [hV s, hW s]; ring
  have hSle : ∀ s, σ * tS P (φ s * M) ≤ σ * P.surplus P.qstar := fun s =>
    mul_le_mul_of_nonneg_left ((tioli P).Sb_le_surplus_qstar (mul_nonneg (hφ s) hM)) hσ
  have hViter : ∀ n s, V s - K ≤ β ^ n * (V (s + n) - K) := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      have h1 := ih s
      have h2 : V (s + n) - K ≤ β * (V (s + n + 1) - K) := by
        rw [hVrec (s + n)]
        linarith [hSle (s + n), hKrec]
      have hp : 0 ≤ β ^ n := pow_nonneg hβ0 n
      calc V s - K ≤ β ^ n * (V (s + n) - K) := h1
        _ ≤ β ^ n * (β * (V (s + n + 1) - K)) := mul_le_mul_of_nonneg_left h2 hp
        _ = β ^ (n + 1) * (V (s + (n + 1)) - K) := by rw [pow_succ, ← add_assoc]; ring
  have hVle : V t ≤ K := by
    have hlim : Tendsto (fun n : ℕ => β ^ n * (B + |K|)) atTop (𝓝 0) := by
      simpa using hβpow.mul_const (B + |K|)
    have : V t - K ≤ 0 := by
      refine ge_of_tendsto' hlim (fun n => ?_)
      have hb := (abs_le.mp (hB (t + n)).1).2
      have hk := neg_abs_le K
      have hp : 0 ≤ β ^ n := pow_nonneg hβ0 n
      exact (hViter n t).trans (mul_le_mul_of_nonneg_left (by linarith) hp)
    linarith
  have hS0 : 0 ≤ σ * tS P (φ t * M) :=
    mul_nonneg hσ ((tioli P).Sb_nonneg (mul_nonneg (hφ t) hM))
  have := hV t
  linarith

end NosalRocheteau.MoneyInEquilibrium.Equilibrium

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Steady-state equilibria

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.1, pp. 69–71, eqs. (4.17)–(4.18) (T4.7).

With `r = (1 − β)/β > 0` (`Env.rate`), the monetary steady state is characterised by (4.17),
`u'(q^ss)/c'(q^ss) = 1 + r/σ`: the left side is strictly decreasing (`ratio_strictAntiOn`), tends
to `∞` as `q → 0⁺` (`tendsto_ratio_atTop`) and equals `1` at `q*` (`ratio_qstar`), so `q^ss`
(`qss`, the money-demand quantity at `i = r`) is the unique positive root and lies in `(0, q*)`
(`existsUnique_qss`, `qss_mem`): output is inefficiently low. It is strictly increasing in `σ`,
strictly decreasing in `r`, and tends to `q*` as `r → 0⁺` (`qss_strictMonoOn_sigma`,
`qss_strictAntiOn_r`, `tendsto_qss`). The value of money is (4.18), `φ^ss = c(q^ss)/M`
(`phiss`): real balances `φ^ss M = c(q^ss)` and `q^ss` do not depend on `M`, and the price level
`1/φ^ss` is proportional to `M` (neutrality, `phiss_mul`, `phiss_neutral`, `inv_phiss`).

The steady states of (4.16) are exactly `φ = 0` (the non-monetary equilibrium) and `φ = φ^ss`
(`isSteady_iff`); both constant sequences are equilibria (`isEquilibrium_const_phiss`,
`isEquilibrium_const_zero`), and the monetary steady state satisfies the hypotheses of the
feasibility bound with its own value functions (`feasibility_hyps_phiss`). For `u = 2√q`, `c = q`:
`q^ss = (σ/(σ + r))²` (`sqrtLinear_qss`). Only `DMPrefs.Smooth` is used (`c = q` is covered).
-/

namespace NosalRocheteau.MoneyInEquilibrium.SteadyState

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.Equilibrium

/-- Nosal and Rocheteau (2011), Ch 4, (4.17), p. 70: the steady-state quantity `q^ss`, the
take-it-or-leave-it money-demand quantity at the nominal rate `i = r`. -/
noncomputable def qss (P : DMPrefs) (σ r : ℝ) : ℝ := qD P σ r

/-- Nosal and Rocheteau (2011), Ch 4, (4.18), p. 70: the steady-state value of money
`φ^ss = c(q^ss)/M`. -/
noncomputable def phiss (P : DMPrefs) (σ r M : ℝ) : ℝ := P.c (qss P σ r) / M

variable {P : DMPrefs} {σ r : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 70, Fig. 4.4: `u'(q*)/c'(q*) = 1`. -/
theorem ratio_qstar (hS : P.Smooth) : ratio P P.qstar = 1 := by
  rw [ratio, hS.deriv_u_qstar, div_self (hS.deriv_c_pos P.qstar_pos).ne']

/-- Nosal and Rocheteau (2011), Ch 4, p. 70, Fig. 4.4: `u'(q)/c'(q) → ∞` as `q → 0⁺`
("`u'(0)/c'(0) = ∞`"). -/
theorem tendsto_ratio_atTop (hS : P.Smooth) : Tendsto (ratio P) (𝓝[>] 0) atTop := by
  have hc1 := hS.deriv_c_pos (by norm_num : (0 : ℝ) < 1)
  refine tendsto_atTop_mono' _ ?_ (hS.deriv_u_tendsto.atTop_div_const hc1)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
    hS.deriv_u_tendsto.eventually_gt_atTop 0] with q hq hu
  exact div_le_div_of_nonneg_left hu.le (hS.deriv_c_pos hq.1) (hS.deriv_c_mono hq.1 hq.2.le)

/-- Nosal and Rocheteau (2011), Ch 4, (4.17), p. 70 (T4.7): for `σ, r > 0`, `0 < q^ss < q*`. -/
theorem qss_mem (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) : qss P σ r ∈ Set.Ioo 0 P.qstar :=
  (qD_mem hS hσ hr).1

/-- Nosal and Rocheteau (2011), Ch 4, (4.17), p. 70 (T4.7): `u'(q^ss)/c'(q^ss) = 1 + r/σ`. -/
theorem ratio_qss (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) : ratio P (qss P σ r) = 1 + r / σ :=
  ratio_qD hS hσ hr

/-- Nosal and Rocheteau (2011), Ch 4, (4.17), p. 70 (T4.7): `q^ss` is the unique positive solution
of (4.17). -/
theorem existsUnique_qss (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) :
    ∃! q, 0 < q ∧ ratio P q = 1 + r / σ :=
  ⟨qss P σ r, ⟨(qss_mem hS hσ hr).1, ratio_qss hS hσ hr⟩,
    fun _ hq => (eq_qD_iff hS hσ hr hq.1).mp hq.2⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 70 (T4.7, `∂q^ss/∂σ > 0`): `q^ss` is strictly increasing
in `σ`. -/
theorem qss_strictMonoOn_sigma (hS : P.Smooth) (hr : 0 < r) :
    StrictMonoOn (fun σ => qss P σ r) (Set.Ioi 0) :=
  qD_strictMonoOn_sigma hS hr

/-- Nosal and Rocheteau (2011), Ch 4, p. 70 (T4.7, `∂q^ss/∂r < 0`): `q^ss` is strictly decreasing
in `r`. -/
theorem qss_strictAntiOn_r (hS : P.Smooth) (hσ : 0 < σ) : StrictAntiOn (qss P σ) (Set.Ioi 0) :=
  qD_strictAntiOn hS hσ

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 (T4.7): `q^ss → q*` as `r → 0⁺`. -/
theorem tendsto_qss (hS : P.Smooth) (hσ : 0 < σ) : Tendsto (qss P σ) (𝓝[>] 0) (𝓝 P.qstar) :=
  tendsto_qD hS hσ

/-- Nosal and Rocheteau (2011), Ch 4, (4.18), p. 70: `φ^ss M = c(q^ss)`. -/
theorem phiss_mul {M : ℝ} (hM : 0 < M) : phiss P σ r M * M = P.c (qss P σ r) := by
  rw [phiss, div_mul_cancel₀ _ hM.ne']

/-- Nosal and Rocheteau (2011), Ch 4, (4.18), p. 70: `φ^ss > 0`. -/
theorem phiss_pos (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} (hM : 0 < M) :
    0 < phiss P σ r M :=
  div_pos (P.c_pos (qss_mem hS hσ hr).1) hM

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 (T4.7, neutrality): aggregate real balances
`φ^ss M` are the same for every money stock `M > 0`, and so is the quantity traded
`c⁻¹(φ^ss M) = q^ss`. -/
theorem phiss_neutral (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M M' : ℝ} (hM : 0 < M)
    (hM' : 0 < M') :
    phiss P σ r M * M = phiss P σ r M' * M' ∧ P.cinv (phiss P σ r M * M) = qss P σ r := by
  rw [phiss_mul hM, phiss_mul hM', P.cinv_c (qss_mem hS hσ hr).1.le]
  exact ⟨rfl, rfl⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 (T4.7, neutrality): the price level `1/φ^ss` is
proportional to `M`. -/
theorem inv_phiss {M : ℝ} : (phiss P σ r M)⁻¹ = M / P.c (qss P σ r) := by
  rw [phiss, inv_div]

/-- Nosal and Rocheteau (2011), Ch 4, (4.16)–(4.18), pp. 69–70 (T4.7): for `0 < β < 1`,
`r = 1/β − 1`, `σ > 0`, `M > 0`, the steady states `φ ≥ 0` of (4.16) are exactly the
non-monetary one `φ = 0` and the monetary one `φ = φ^ss`. -/
theorem isSteady_iff (hS : P.Smooth) {β M x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hM : 0 < M) (hx : 0 ≤ x) :
    x = Gamma P β σ M x ↔ x = 0 ∨ x = phiss P σ (Env.rate β) M := by
  have hr := Env.rate_pos hβ0 hβ1
  have hbr : β * (1 + Env.rate β) = 1 := by
    rw [Env.rate]; field_simp; ring
  have hq := qss_mem (P := P) hS hσ hr
  constructor
  · intro hfix
    rcases hx.lt_or_eq with hpos | hzero
    · right
      have hxM : 0 < x * M := mul_pos hpos hM
      rcases lt_or_ge (x * M) (P.c P.qstar) with hlt | hge
      · rw [Gamma_of_lt hS hxM hlt] at hfix
        have hr' : ratio P (P.cinv (x * M)) = 1 + Env.rate β / σ := by
          have h1 : β * (1 + σ * (ratio P (P.cinv (x * M)) - 1)) = 1 := by
            have := hfix
            field_simp at this
            nlinarith
          have h2 : 1 + σ * (ratio P (P.cinv (x * M)) - 1) = 1 + Env.rate β := by
            have hb : β ≠ 0 := hβ0.ne'
            have := h1.trans hbr.symm
            exact mul_left_cancel₀ hb this
          field_simp
          linarith
        have := (eq_qD_iff hS hσ hr (P.cinv_pos hxM)).mp hr'
        rw [phiss, qss, ← this, P.c_cinv hxM.le, mul_div_cancel_right₀ _ hM.ne']
      · rw [Gamma_of_le hS hxM.le hge] at hfix
        nlinarith
    · exact Or.inl hzero.symm
  · rintro (rfl | rfl)
    · rw [Gamma_zero]
    · have hxM := phiss_mul (P := P) (σ := σ) (r := Env.rate β) hM
      have hcpos := P.c_pos hq.1
      have hlt : P.c (qss P σ (Env.rate β)) < P.c P.qstar :=
        P.c_strictMonoOn (Set.mem_Ici.mpr hq.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq.2
      rw [Gamma_of_lt hS (by rw [hxM]; exact hcpos) (by rw [hxM]; exact hlt), hxM,
        P.cinv_c hq.1.le, ratio_qss hS hσ hr]
      have hs : σ * (1 + Env.rate β / σ - 1) = Env.rate β := by field_simp; ring
      rw [hs]
      linear_combination -(phiss P σ (Env.rate β) M) * hbr

/-- Nosal and Rocheteau (2011), Ch 4, pp. 69–70: the constant sequence `φ_t = φ^ss` is an
equilibrium. -/
theorem isEquilibrium_const_phiss (hS : P.Smooth) {β M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ : 0 < σ) (hM : 0 < M) :
    IsEquilibrium P β σ M (fun _ => phiss P σ (Env.rate β) M) := fun _ =>
  ⟨(phiss_pos hS hσ (Env.rate_pos hβ0 hβ1) hM).le,
    (isSteady_iff hS hβ0 hβ1 hσ hM (phiss_pos hS hσ (Env.rate_pos hβ0 hβ1) hM).le).mpr
      (Or.inr rfl)⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 69: the non-monetary equilibrium `φ_t = 0`. -/
theorem isEquilibrium_const_zero {β M : ℝ} : IsEquilibrium P β σ M (fun _ => 0) := fun _ =>
  ⟨le_rfl, Gamma_zero.symm⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 69 (non-vacuity of T4.6): at the monetary steady state
the buyer's values `V = σ S(c(q^ss))/(1 − β)` and `W = −c(q^ss) + β V` satisfy all hypotheses of
`Equilibrium.feasibility_bound` (the option of holding no money is not better, `W ≥ 0`, by
optimality of `c(q^ss)` in the money-demand problem); hence `φ^ss M ≤ σ (u(q*) − c(q*))/(1 − β)`. -/
theorem feasibility_hyps_phiss (hS : P.Smooth) {β M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ : 0 < σ) (hM : 0 < M) :
    ∃ V W : ℕ → ℝ,
      (∀ t, V t = σ * tS P (phiss P σ (Env.rate β) M * M) + phiss P σ (Env.rate β) M * M + W t) ∧
      (∀ t, W t = -(phiss P σ (Env.rate β) M * M) + β * V (t + 1)) ∧
      (∀ t, β * W (t + 1) ≤ W t) ∧ (∃ B, ∀ t, |V t| ≤ B ∧ |W t| ≤ B) := by
  have hr := Env.rate_pos hβ0 hβ1
  set z := phiss P σ (Env.rate β) M * M with hz
  set S := tS P z with hSdef
  have h1b : (0 : ℝ) < 1 - β := by linarith
  set V := σ * S / (1 - β) with hV
  set W := -z + β * V with hW
  -- optimality: `−r z + σ S(z) ≥ 0`
  have hopt : 0 ≤ -(Env.rate β) * z + σ * S := by
    have hzq : z = P.c (qD P σ (Env.rate β)) := by rw [hz, phiss_mul hM]; rfl
    have hmax := (tioli_isMaxOn_iff hS hσ hr (P.c_nonneg (qD_mem hS hσ hr).1.1.le)).mpr rfl
    have h0 : demandObj (tS P) σ (Env.rate β) 0 ≤ demandObj (tS P) σ (Env.rate β)
        (P.c (qD P σ (Env.rate β))) := hmax (Set.mem_Ici.mpr le_rfl)
    simp only [demandObj, mul_zero, zero_add, tS, (tioli P).Sb_zero] at h0
    rw [hSdef, hzq]
    exact h0
  have hWnn : 0 ≤ W := by
    have hbr : β / (1 - β) = 1 / Env.rate β := Env.beta_div_one_sub hβ0 hβ1
    have : W = (-(Env.rate β) * z + σ * S) / Env.rate β := by
      rw [hW, hV, mul_div_assoc', mul_comm β, mul_div_assoc, hbr]
      field_simp
    rw [this]
    exact div_nonneg hopt hr.le
  refine ⟨fun _ => V, fun _ => W, fun _ => ?_, fun _ => rfl, fun _ => ?_,
    ⟨|V| + |W|, fun _ => ⟨by simp, by simp⟩⟩⟩
  · rw [hW, hV]
    field_simp
    ring
  · nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, example `u = 2√q`, `c = q`: `q^ss = (σ/(σ + r))²`
and `φ^ss = (σ/(σ + r))²/M`. -/
theorem sqrtLinear_qss (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} :
    qss Examples.sqrtLinear σ r = (σ / (σ + r)) ^ 2 ∧
      phiss Examples.sqrtLinear σ r M = (σ / (σ + r)) ^ 2 / M := by
  have h := sqrtLinear_qD hσ hr
  refine ⟨h, ?_⟩
  change qss Examples.sqrtLinear σ r / M = _
  rw [qss, h]

end NosalRocheteau.MoneyInEquilibrium.SteadyState

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The phase line of the difference equation (4.16)

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.2, p. 71, and the appendix "Difference
Equation (4.16)", pp. 93–94 (T4.8); and a general toolkit for forward difference equations
`φ_t = Γ(φ_{t+1})` used in Sections 4.1.2–4.1.3 and Ch 5 (5.24), (5.27).

**The phase line of (4.16).** `Γ(φ) = β φ [1 + σ (u'(q)/c'(q) − 1)^+]`, `q = c⁻¹(φ M)`
(`Equilibrium.Gamma`):
* `Γ ≥ 0`, `Γ(φ) = β φ` for `φ M ≥ c(q*)`, and the appendix bound
  `Γ(φ) ≤ M⁻¹ β [(1 − σ) c(q) + σ u(q)]` from `q u'(q) ≤ u(q)` and `q c'(q) ≥ c(q)`
  (`q_deriv_u_le`, `c_le_q_deriv_c`, `Gamma_le`), so `Γ(φ) → 0` as `φ → 0⁺`
  (`tendsto_Gamma_zero`): `φ_t = φ_{t+1} = 0` solves (4.16).
* `Γ(φ) > φ` on `(0, φ^ss)` and `Γ(φ) < φ` above `φ^ss`: the phase line crosses the 45° line
  from below (`lt_Gamma_self`, `Gamma_lt_self`).
* With the second derivatives of the book (mixin `C2Prefs`: `u''` exists and is negative, `c''`
  exists; `c'' ≥ 0` then follows from convexity, `C2Prefs.c2_nonneg`), `Γ` is continuous on
  `[0, ∞)` (`Gamma_continuousOn`) and its slope at the monetary steady state is
  `1 + σ β φ^ss M (u''c' − u'c'')/c'³ < 1` (`hasDerivAt_Gamma_phiss`, `slope_phiss_lt_one`).
  Printed error (p. 93): the factor is printed `φ^s`; it is `φ^ss`, the steady state.
  `u = 2√q`, `c = q` is a `C2Prefs` instance (`sqrtLinear_C2`).

**Toolkit (general `Γ`).** `IsPath Γ φ`: `φ_t = Γ(φ_{t+1})` for all `t`; constant paths are
the steady states `x = Γ(x)` (`isPath_const_iff`).
* Below a steady state `x^ss` (`Γ(0) = 0`, `x < Γ(x)` on `(0, x^ss)`, `Γ ≥ x^ss` on
  `[x^ss, ∞)`): paths starting in `(0, x^ss)` are strictly decreasing and, with `Γ` continuous on
  `[0, x^ss]`, tend to `0` (`path_strictAnti_of_below`, `path_tendsto_zero`).
* Existence: with `Γ` continuous on `[0, x^ss]`, `Γ(0) = 0`, `Γ(x^ss) = x^ss`, every
  `φ_0 ∈ [0, x^ss]` starts a path in `[0, x^ss]` (`exists_path`): a continuum of equilibria.
* Above (`Γ ≤ x^ss` on `[0, x^ss]`, `Γ(x) < x` above `x^ss`, `Γ` continuous there): nonnegative
  paths starting above `x^ss` are strictly increasing and unbounded (`path_unbounded_of_above`),
  so they violate any feasibility bound such as `Equilibrium.feasibility_bound`
  (`le_xss_of_bounded`); an increasing `Γ` satisfies the "above" hypothesis of the first item
  (`le_of_monotoneOn`).
For (4.16) these give `tioli_exists_equilibrium`, `tioli_tendsto_zero` and `tioli_unbounded`
(the last two assume the phase line is increasing, as in example (4.19); it bends backward in
example (4.20)).

**Printed error in (4.19), p. 71.** The book's condition `a < 1` must be `0 < a < 1`: for
`a ≤ 0` the printed phase line `eq419` satisfies `Γ(x) < x` for all `x > 0`, so no monetary
steady state exists (`eq419_lt_self_of_nonpos`); for `0 < a < 1`,
`φ^ss = (1 + r/σ)^(−1/a)/M` is one (`eq419_fixed`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.PhaseLine

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.Equilibrium NosalRocheteau.MoneyInEquilibrium.SteadyState

/-! ### Toolkit for `φ_t = Γ(φ_{t+1})` -/

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68, and Ch 5 (5.24): `φ` solves the forward
difference equation `φ_t = Γ(φ_{t+1})`. -/
def IsPath (Γ : ℝ → ℝ) (φ : ℕ → ℝ) : Prop := ∀ t, φ t = Γ (φ (t + 1))

variable {Γ : ℝ → ℝ} {φ : ℕ → ℝ} {xss : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 72, Fig. 4.5: a nonnegative path starting in
`(0, x^ss)` stays there and is strictly decreasing, if `Γ(0) = 0`, `x < Γ(x)` on `(0, x^ss)` and
`Γ(x) ≥ x^ss` for `x ≥ x^ss`. -/
theorem path_strictAnti_of_below (h0 : Γ 0 = 0) (habove : ∀ x, xss ≤ x → xss ≤ Γ x)
    (hbelow : ∀ x ∈ Set.Ioo 0 xss, x < Γ x) (hp : IsPath Γ φ) (hnn : ∀ t, 0 ≤ φ t)
    (hφ0 : φ 0 ∈ Set.Ioo 0 xss) : (∀ t, φ t ∈ Set.Ioo 0 xss) ∧ StrictAnti φ := by
  have step : ∀ t, φ t ∈ Set.Ioo 0 xss → φ (t + 1) ∈ Set.Ioo 0 xss := by
    intro t ht
    refine ⟨lt_of_le_of_ne (hnn (t + 1)) (fun he => ?_), lt_of_not_ge (fun hge => ?_)⟩
    · have := hp t
      rw [← he, h0] at this
      exact absurd this ht.1.ne'
    · have := habove _ hge
      rw [← hp t] at this
      exact absurd this (not_le.mpr ht.2)
  have hall : ∀ t, φ t ∈ Set.Ioo 0 xss := by
    intro t
    induction t with
    | zero => exact hφ0
    | succ n ih => exact step n ih
  refine ⟨hall, strictAnti_nat_of_succ_lt (fun t => ?_)⟩
  have := hbelow _ (hall (t + 1))
  rw [← hp t] at this
  exact this

/-- Nosal and Rocheteau (2011), Ch 4, p. 72, Fig. 4.5: under the hypotheses of
`path_strictAnti_of_below` and continuity of `Γ` on `[0, x^ss]`, the path tends to `0` (money
loses its value asymptotically). -/
theorem path_tendsto_zero (h0 : Γ 0 = 0) (habove : ∀ x, xss ≤ x → xss ≤ Γ x)
    (hbelow : ∀ x ∈ Set.Ioo 0 xss, x < Γ x) (hcont : ContinuousOn Γ (Set.Icc 0 xss))
    (hp : IsPath Γ φ) (hnn : ∀ t, 0 ≤ φ t) (hφ0 : φ 0 ∈ Set.Ioo 0 xss) :
    Tendsto φ atTop (𝓝 0) := by
  obtain ⟨hall, hanti⟩ := path_strictAnti_of_below h0 habove hbelow hp hnn hφ0
  have hbdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hnn t⟩
  have hL := tendsto_atTop_ciInf hanti.antitone hbdd
  set L := ⨅ t, φ t with hLdef
  have hL0 : 0 ≤ L := le_ciInf hnn
  have hLx : L < xss := (ciInf_le hbdd 0).trans_lt hφ0.2
  have hLmem : L ∈ Set.Icc 0 xss := ⟨hL0, hLx.le⟩
  have hshift : Tendsto (fun t => φ (t + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have hwithin : Tendsto (fun t => φ (t + 1)) atTop (𝓝[Set.Icc 0 xss] L) :=
    tendsto_nhdsWithin_iff.mpr ⟨hshift, Eventually.of_forall (fun t =>
      ⟨(hall (t + 1)).1.le, (hall (t + 1)).2.le⟩)⟩
  have hG : Tendsto (fun t => Γ (φ (t + 1))) atTop (𝓝 (Γ L)) := (hcont L hLmem).tendsto.comp hwithin
  have heq : Tendsto φ atTop (𝓝 (Γ L)) := hG.congr (fun t => (hp t).symm)
  have hfix : L = Γ L := tendsto_nhds_unique hL heq
  rcases hL0.lt_or_eq with hpos | hzero
  · exact absurd hfix (hbelow L ⟨hpos, hLx⟩).ne
  · rw [← hzero] at hL; exact hL

/-- Nosal and Rocheteau (2011), Ch 4, p. 72 (a continuum of equilibria): if `Γ` is continuous on
`[0, x^ss]`, `Γ(0) = 0` and `Γ(x^ss) = x^ss`, every `φ_0 ∈ [0, x^ss]` starts a path with values
in `[0, x^ss]`. -/
theorem exists_path (hxss : 0 ≤ xss) (hcont : ContinuousOn Γ (Set.Icc 0 xss)) (h0 : Γ 0 = 0)
    (hss : Γ xss = xss) {y : ℝ} (hy : y ∈ Set.Icc 0 xss) :
    ∃ φ : ℕ → ℝ, φ 0 = y ∧ IsPath Γ φ ∧ ∀ t, φ t ∈ Set.Icc 0 xss := by
  have hpre : ∀ w : Set.Icc 0 xss, ∃ x : Set.Icc 0 xss, Γ x = w := by
    intro w
    have himg := intermediate_value_Icc hxss hcont
    rw [h0, hss] at himg
    obtain ⟨x, hx, hxw⟩ := himg w.2
    exact ⟨⟨x, hx⟩, hxw⟩
  choose f hf using hpre
  refine ⟨fun n => (f^[n] ⟨y, hy⟩ : Set.Icc 0 xss), rfl, fun t => ?_, fun t => (f^[t] ⟨y, hy⟩).2⟩
  change ((f^[t] ⟨y, hy⟩ : Set.Icc 0 xss) : ℝ) = Γ (f^[t + 1] ⟨y, hy⟩)
  rw [Function.iterate_succ_apply', hf]

/-- Nosal and Rocheteau (2011), Ch 4, p. 72, Fig. 4.5: if `Γ ≤ x^ss` on `[0, x^ss]`, `Γ(x) < x`
for `x > x^ss` and `Γ` is continuous on `(x^ss, ∞)`, a nonnegative path starting above `x^ss`
is strictly increasing and unbounded. -/
theorem path_unbounded_of_above (hle : ∀ x ∈ Set.Icc 0 xss, Γ x ≤ xss)
    (hgt : ∀ x, xss < x → Γ x < x) (hcont : ContinuousOn Γ (Set.Ioi xss)) (hp : IsPath Γ φ)
    (hnn : ∀ t, 0 ≤ φ t) (hφ0 : xss < φ 0) : StrictMono φ ∧ Tendsto φ atTop atTop := by
  have step : ∀ t, xss < φ t → xss < φ (t + 1) := by
    intro t ht
    by_contra hle'
    have := hle _ ⟨hnn (t + 1), not_lt.mp hle'⟩
    rw [← hp t] at this
    linarith
  have hall : ∀ t, xss < φ t := by
    intro t
    induction t with
    | zero => exact hφ0
    | succ n ih => exact step n ih
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ (fun t => by
    have := hgt _ (hall (t + 1))
    rw [← hp t] at this
    exact this)
  refine ⟨hmono, (tendsto_atTop_atTop_iff_of_monotone hmono.monotone).mpr (fun b => ?_)⟩
  by_contra hcon
  push Not at hcon
  have hbdd : BddAbove (Set.range φ) := ⟨b, by rintro _ ⟨t, rfl⟩; exact (hcon t).le⟩
  have hL := tendsto_atTop_ciSup hmono.monotone hbdd
  set L := ⨆ t, φ t with hLdef
  have hLx : xss < L := (hall 0).trans_le (le_ciSup hbdd 0)
  have hshift : Tendsto (fun t => φ (t + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have hG : Tendsto (fun t => Γ (φ (t + 1))) atTop (𝓝 (Γ L)) :=
    ((hcont L hLx).continuousAt (Ioi_mem_nhds hLx)).tendsto.comp hshift
  have heq : Tendsto φ atTop (𝓝 (Γ L)) := hG.congr (fun t => (hp t).symm)
  have hfix : L = Γ L := tendsto_nhds_unique hL heq
  exact absurd hfix (hgt L hLx).ne'

/-- Nosal and Rocheteau (2011), Ch 4, p. 69: a constant sequence `φ_t = x` solves
`φ_t = Γ(φ_{t+1})` iff `x` is a steady state, `x = Γ(x)`. -/
theorem isPath_const_iff {x : ℝ} : IsPath Γ (fun _ => x) ↔ x = Γ x :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 72, Fig. 4.5: if `Γ` is increasing on `[0, ∞)` and
`x^ss = Γ(x^ss) ≥ 0`, then `Γ(x) ≥ x^ss` for `x ≥ x^ss` (hypothesis of
`path_strictAnti_of_below`). -/
theorem le_of_monotoneOn (hmono : MonotoneOn Γ (Set.Ici 0)) (hxss : 0 ≤ xss) (hss : Γ xss = xss)
    {x : ℝ} (hx : xss ≤ x) : xss ≤ Γ x := by
  have := hmono (Set.mem_Ici.mpr hxss) (Set.mem_Ici.mpr (hxss.trans hx)) hx
  rwa [hss] at this

/-- Nosal and Rocheteau (2011), Ch 4, p. 69 and Fig. 4.5: under the hypotheses of
`path_unbounded_of_above`, a nonnegative path that is bounded above (as the feasibility bound
requires) starts at or below `x^ss`. -/
theorem le_xss_of_bounded (hle : ∀ x ∈ Set.Icc 0 xss, Γ x ≤ xss)
    (hgt : ∀ x, xss < x → Γ x < x) (hcont : ContinuousOn Γ (Set.Ioi xss)) (hp : IsPath Γ φ)
    (hnn : ∀ t, 0 ≤ φ t) (hB : ∃ B, ∀ t, φ t ≤ B) : φ 0 ≤ xss := by
  by_contra hlt
  obtain ⟨B, hB⟩ := hB
  obtain ⟨-, htend⟩ := path_unbounded_of_above hle hgt hcont hp hnn (not_le.mp hlt)
  obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop B).exists
  exact absurd (hB t) (not_le.mpr ht)

/-! ### The phase line of (4.16) -/

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93: `q u'(q) ≤ u(q)` for `q > 0`
(`q u'/u ≤ 1`, from concavity and `u(0) = 0`). -/
theorem q_deriv_u_le (hS : P.Smooth) {q : ℝ} (hq : 0 < q) : q * deriv P.u q ≤ P.u q := by
  have hs := P.u_strictConcaveOn.concaveOn.le_slope_of_hasDerivAt (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hq.le) hq (hS.u_differentiableAt q hq).hasDerivAt
  rw [slope_def_field, P.u_zero, sub_zero, sub_zero, le_div_iff₀ hq] at hs
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93: `c(q) ≤ q c'(q)` for `q > 0`
(`q c'/c ≥ 1`, from convexity and `c(0) = 0`). -/
theorem c_le_q_deriv_c (hS : P.Smooth) {q : ℝ} (hq : 0 < q) : P.c q ≤ q * deriv P.c q := by
  have hs := P.c_convexOn.slope_le_of_hasDerivAt (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hq.le) hq (hS.c_differentiableAt q hq).hasDerivAt
  rw [slope_def_field, P.c_zero, sub_zero, sub_zero, div_le_iff₀ hq] at hs
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93: `c(q) u'(q)/c'(q) ≤ u(q)` for `q > 0`. -/
theorem c_mul_ratio_le (hS : P.Smooth) {q : ℝ} (hq : 0 < q) : P.c q * ratio P q ≤ P.u q := by
  have h1 := c_le_q_deriv_c hS hq
  have h2 := q_deriv_u_le hS hq
  have hc := hS.deriv_c_pos hq
  have hu := hS.deriv_u_pos hq
  rw [ratio, mul_div_assoc']
  rw [div_le_iff₀ hc]
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68: `Γ(φ) ≥ 0` for `φ ≥ 0`. -/
theorem Gamma_nonneg {β σ M x : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hx : 0 ≤ x) :
    0 ≤ Gamma P β σ M x :=
  (mul_nonneg hβ hx).trans (le_Gamma hβ hσ hx)

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93: for `0 < φ M < c(q*)`,
`Γ(φ) ≤ M⁻¹ β [(1 − σ) c(q) + σ u(q)]` with `q = c⁻¹(φ M)`, `c(q) = φ M`. -/
theorem Gamma_le (hS : P.Smooth) {β σ M x : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hM : 0 < M)
    (hx : 0 < x * M) (hlt : x * M < P.c P.qstar) :
    Gamma P β σ M x ≤ M⁻¹ * (β * ((1 - σ) * (x * M) + σ * P.u (P.cinv (x * M)))) := by
  rw [Gamma_of_lt hS hx hlt]
  have h := c_mul_ratio_le hS (P.cinv_pos hx)
  rw [P.c_cinv hx.le] at h
  have hb : β * σ * (x * M * ratio P (P.cinv (x * M))) ≤ β * σ * P.u (P.cinv (x * M)) :=
    mul_le_mul_of_nonneg_left h (mul_nonneg hβ hσ)
  have hM' := hM.ne'
  have e1 : β * x * (1 + σ * (ratio P (P.cinv (x * M)) - 1)) =
      β * (1 - σ) * x + M⁻¹ * (β * σ * (x * M * ratio P (P.cinv (x * M)))) := by
    field_simp; ring
  have e2 : M⁻¹ * (β * ((1 - σ) * (x * M) + σ * P.u (P.cinv (x * M)))) =
      β * (1 - σ) * x + M⁻¹ * (β * σ * P.u (P.cinv (x * M))) := by
    field_simp
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hM.le)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93 (T4.8): `Γ(φ) → 0` as `φ → 0⁺`, so
`φ_t = φ_{t+1} = 0` solves (4.16). -/
theorem tendsto_Gamma_zero (hS : P.Smooth) {β σ M : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hM : 0 < M) :
    Tendsto (Gamma P β σ M) (𝓝[>] 0) (𝓝 0) := by
  have hxM : Tendsto (fun x : ℝ => x * M) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const M
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_pos hx hM
  have hu : Tendsto (fun x : ℝ => P.u (P.cinv (x * M))) (𝓝[>] 0) (𝓝 0) := by
    have hu0 : Tendsto P.u (𝓝[>] 0) (𝓝 0) := by
      have := (P.u_continuousOn 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
      rwa [P.u_zero] at this
    exact hu0.comp (P.tendsto_cinv_nhdsGT.comp hxM)
  have hid : Tendsto (fun x : ℝ => x * M) (𝓝[>] 0) (𝓝 0) := hxM.mono_right nhdsWithin_le_nhds
  have hbound : Tendsto (fun x : ℝ => M⁻¹ * (β * ((1 - σ) * (x * M) + σ * P.u (P.cinv (x * M)))))
      (𝓝[>] 0) (𝓝 0) := by
    have := ((hid.const_mul (1 - σ)).add (hu.const_mul σ)).const_mul β |>.const_mul M⁻¹
    simpa using this
  have hevent : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * M < P.c P.qstar :=
    hid.eventually (gt_mem_nhds (zbar_pos P))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact Gamma_nonneg hβ hσ hx.le
  · filter_upwards [self_mem_nhdsWithin, hevent] with x (hx : 0 < x) hlt
    exact Gamma_le hS hβ hσ hM (mul_pos hx hM) hlt

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 and Fig. 4.5: below the monetary steady state the
phase line lies above the 45° line, `φ < Γ(φ)` for `0 < φ < φ^ss`. -/
theorem lt_Gamma_self (hS : P.Smooth) {β σ M x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hM : 0 < M) (hx0 : 0 < x) (hx : x < phiss P σ (Env.rate β) M) : x < Gamma P β σ M x := by
  have hr := Env.rate_pos hβ0 hβ1
  have hq := qss_mem (P := P) hS hσ hr
  have hxM : 0 < x * M := mul_pos hx0 hM
  have hlt1 : x * M < P.c (qss P σ (Env.rate β)) := by
    rw [← phiss_mul (r := Env.rate β) (σ := σ) (P := P) hM]
    exact mul_lt_mul_of_pos_right hx hM
  have hlt2 : P.c (qss P σ (Env.rate β)) < P.c P.qstar :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hq.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq.2
  have hqlt : P.cinv (x * M) < qss P σ (Env.rate β) := (P.cinv_lt_iff hxM.le hq.1.le).mpr hlt1
  have hR : 1 + Env.rate β / σ < ratio P (P.cinv (x * M)) := by
    rw [← ratio_qss hS hσ hr]
    exact ratio_strictAntiOn hS (P.cinv_pos hxM) hq.1 hqlt
  have hbr : β * (1 + Env.rate β) = 1 := by rw [Env.rate]; field_simp; ring
  rw [Gamma_of_lt hS hxM (hlt1.trans hlt2)]
  have h1 : Env.rate β < σ * (ratio P (P.cinv (x * M)) - 1) := by
    have := mul_lt_mul_of_pos_left (show Env.rate β / σ < ratio P (P.cinv (x * M)) - 1 by linarith)
      hσ
    rwa [mul_div_cancel₀ _ hσ.ne'] at this
  have h2 : β * x * (1 + Env.rate β) < β * x * (1 + σ * (ratio P (P.cinv (x * M)) - 1)) :=
    mul_lt_mul_of_pos_left (by linarith) (mul_pos hβ0 hx0)
  linarith [show β * x * (1 + Env.rate β) = x by rw [mul_comm β x, mul_assoc, hbr, mul_one]]

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 and Fig. 4.5: above the monetary steady state the
phase line lies below the 45° line, `Γ(φ) < φ` for `φ > φ^ss`. -/
theorem Gamma_lt_self (hS : P.Smooth) {β σ M x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hM : 0 < M) (hx : phiss P σ (Env.rate β) M < x) : Gamma P β σ M x < x := by
  have hr := Env.rate_pos hβ0 hβ1
  have hq := qss_mem (P := P) hS hσ hr
  have hx0 : 0 < x := (phiss_pos hS hσ hr hM).trans hx
  have hxM : 0 < x * M := mul_pos hx0 hM
  have hbr : β * (1 + Env.rate β) = 1 := by rw [Env.rate]; field_simp; ring
  rcases lt_or_ge (x * M) (P.c P.qstar) with hlt | hge
  · have hgt1 : P.c (qss P σ (Env.rate β)) < x * M := by
      rw [← phiss_mul (r := Env.rate β) (σ := σ) (P := P) hM]
      exact mul_lt_mul_of_pos_right hx hM
    have hqgt : qss P σ (Env.rate β) < P.cinv (x * M) :=
      (P.lt_cinv_iff hxM.le hq.1.le).mpr hgt1
    have hR : ratio P (P.cinv (x * M)) < 1 + Env.rate β / σ := by
      rw [← ratio_qss hS hσ hr]
      exact ratio_strictAntiOn hS hq.1 (P.cinv_pos hxM) hqgt
    rw [Gamma_of_lt hS hxM hlt]
    have h1 : σ * (ratio P (P.cinv (x * M)) - 1) < Env.rate β := by
      have := mul_lt_mul_of_pos_left (show ratio P (P.cinv (x * M)) - 1 < Env.rate β / σ by
        linarith) hσ
      rwa [mul_div_cancel₀ _ hσ.ne'] at this
    have h2 : β * x * (1 + σ * (ratio P (P.cinv (x * M)) - 1)) < β * x * (1 + Env.rate β) :=
      mul_lt_mul_of_pos_left (by linarith) (mul_pos hβ0 hx0)
    linarith [show β * x * (1 + Env.rate β) = x by rw [mul_comm β x, mul_assoc, hbr, mul_one]]
  · rw [Gamma_of_le hS hxM.le hge]
    nlinarith

variable (P)

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93: the book's second-order assumptions as a
mixin: `u''` and `c''` exist on `(0, ∞)` and `u'' < 0`. -/
structure C2Prefs where
  u2 : ℝ → ℝ
  c2 : ℝ → ℝ
  hasDerivAt_deriv_u : ∀ q, 0 < q → HasDerivAt (deriv P.u) (u2 q) q
  hasDerivAt_deriv_c : ∀ q, 0 < q → HasDerivAt (deriv P.c) (c2 q) q
  u2_neg : ∀ q, 0 < q → u2 q < 0

variable {P}

/-- Nosal and Rocheteau (2011), Ch 1, p. 16 (`c'' ≥ 0`): under `C2Prefs`, convexity of `c` gives
`c''(q) ≥ 0`. -/
theorem C2Prefs.c2_nonneg (hS : P.Smooth) (hC : C2Prefs P) {q : ℝ} (hq : 0 < q) :
    0 ≤ hC.c2 q := by
  have ht := hasDerivAt_iff_tendsto_slope.mp (hC.hasDerivAt_deriv_c q hq)
  refine ge_of_tendsto ht ?_
  have hmem : Set.Ioi 0 ∈ 𝓝[≠] q := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hq)
  filter_upwards [hmem, self_mem_nhdsWithin] with y (hy : 0 < y) (hyq : y ≠ q)
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hyq with h | h
  · exact div_nonneg_of_nonpos (by linarith [hS.deriv_c_mono hy h.le]) (by linarith)
  · exact div_nonneg (by linarith [hS.deriv_c_mono hq h.le]) (by linarith)

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93: under `C2Prefs`, `u'/c'` is continuous on
`(0, ∞)`. -/
theorem C2Prefs.continuousOn_ratio (hS : P.Smooth) (hC : C2Prefs P) :
    ContinuousOn (ratio P) (Set.Ioi 0) := fun q (hq : 0 < q) =>
  ((hC.hasDerivAt_deriv_u q hq).continuousAt.div (hC.hasDerivAt_deriv_c q hq).continuousAt
    (hS.deriv_c_pos hq).ne').continuousWithinAt

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 and appendix p. 93 (T4.8): under `C2Prefs`, the phase
line `Γ` is continuous on `[0, ∞)`. -/
theorem Gamma_continuousOn (hS : P.Smooth) (hC : C2Prefs P) {β σ M : ℝ} (hβ : 0 ≤ β)
    (hσ : 0 ≤ σ) (hM : 0 < M) : ContinuousOn (Gamma P β σ M) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x)
  rcases hx.lt_or_eq with hpos | hzero
  · refine ContinuousAt.continuousWithinAt ?_
    have hxM : 0 < x * M := mul_pos hpos hM
    have hlin : ContinuousAt (fun y : ℝ => y * M) x :=
      (continuous_id.mul continuous_const).continuousAt
    have hcinv : ContinuousAt (fun y : ℝ => P.cinv (y * M)) x :=
      ContinuousAt.comp (g := P.cinv) (f := fun y : ℝ => y * M) (P.cinv_continuousAt hxM) hlin
    have hrat : ContinuousAt (fun y : ℝ => ratio P (P.cinv (y * M))) x :=
      ContinuousAt.comp (g := ratio P) (f := fun y : ℝ => P.cinv (y * M))
        ((hC.continuousOn_ratio hS).continuousAt (Ioi_mem_nhds (P.cinv_pos hxM))) hcinv
    unfold Gamma
    exact (continuousAt_const.mul continuousAt_id).mul
      (continuousAt_const.add (continuousAt_const.mul ((hrat.sub continuousAt_const).max
        continuousAt_const)))
  · subst hzero
    refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    rw [ContinuousWithinAt, Gamma_zero]
    exact tendsto_Gamma_zero hS hβ hσ hM

/-- Nosal and Rocheteau (2011), Ch 4, appendix, pp. 93–94 (T4.8): under `C2Prefs`, the slope of
the phase line at the monetary steady state is
`dφ_t/dφ_{t+1} = 1 + σ β φ^ss M (u''c' − u'c'')/c'³`, evaluated at `q^ss` (printed with `φ^s`;
it is `φ^ss`). -/
theorem hasDerivAt_Gamma_phiss (hS : P.Smooth) (hC : C2Prefs P) {β σ M : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M) :
    HasDerivAt (Gamma P β σ M)
      (1 + σ * β * phiss P σ (Env.rate β) M * M *
        (hC.u2 (qss P σ (Env.rate β)) * deriv P.c (qss P σ (Env.rate β)) -
          deriv P.u (qss P σ (Env.rate β)) * hC.c2 (qss P σ (Env.rate β))) /
        deriv P.c (qss P σ (Env.rate β)) ^ 3)
      (phiss P σ (Env.rate β) M) := by
  have hr := Env.rate_pos hβ0 hβ1
  have hq := qss_mem (P := P) hS hσ hr
  set q := qss P σ (Env.rate β) with hqdef
  set x0 := phiss P σ (Env.rate β) M with hx0def
  have hx0M : x0 * M = P.c q := phiss_mul hM
  have hcq : 0 < P.c q := P.c_pos hq.1
  have hcqs : P.c q < P.c P.qstar :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hq.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq.2
  have hcinv : P.cinv (x0 * M) = q := by rw [hx0M, P.cinv_c hq.1.le]
  have hcp := hS.deriv_c_pos hq.1
  -- derivative of `ratio ∘ cinv ∘ (· M)`
  have hR : HasDerivAt (ratio P)
      ((hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q) / deriv P.c q ^ 2) q :=
    (hC.hasDerivAt_deriv_u q hq.1).div (hC.hasDerivAt_deriv_c q hq.1) hcp.ne'
  have hci : HasDerivAt P.cinv (deriv P.c q)⁻¹ (x0 * M) := by
    have := hS.hasDerivAt_cinv (y := x0 * M) (by rw [hx0M]; exact hcq)
    rwa [hcinv] at this
  have hlin : HasDerivAt (fun x : ℝ => x * M) M x0 := hasDerivAt_mul_const M
  have hcomp : HasDerivAt (fun x : ℝ => ratio P (P.cinv (x * M)))
      ((hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q) / deriv P.c q ^ 2 *
        ((deriv P.c q)⁻¹ * M)) x0 := by
    have h1 : HasDerivAt (fun x : ℝ => P.cinv (x * M)) ((deriv P.c q)⁻¹ * M) x0 :=
      HasDerivAt.comp (h₂ := P.cinv) (h := fun x : ℝ => x * M) x0 hci hlin
    have h2 : HasDerivAt (ratio P)
        ((hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q) / deriv P.c q ^ 2)
        (P.cinv (x0 * M)) := by rw [hcinv]; exact hR
    exact HasDerivAt.comp (h₂ := ratio P) (h := fun x : ℝ => P.cinv (x * M)) x0 h2 h1
  have hF : HasDerivAt (fun x : ℝ => β * x * (1 + σ * (ratio P (P.cinv (x * M)) - 1)))
      (β * 1 * (1 + σ * (ratio P (P.cinv (x0 * M)) - 1)) +
        β * x0 * (σ * ((hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q) / deriv P.c q ^ 2 *
          ((deriv P.c q)⁻¹ * M)))) x0 :=
    ((hasDerivAt_id x0).const_mul β).mul (((hcomp.sub_const 1).const_mul σ).const_add 1)
  -- `Γ` agrees with this formula near `φ^ss`
  have hev : Gamma P β σ M =ᶠ[𝓝 x0] fun x => β * x * (1 + σ * (ratio P (P.cinv (x * M)) - 1)) := by
    have hcont : ContinuousAt (fun x : ℝ => x * M) x0 :=
      (continuous_id.mul continuous_const).continuousAt
    have hmem : Set.Ioo 0 (P.c P.qstar) ∈ 𝓝 (x0 * M) := by
      rw [hx0M]; exact Ioo_mem_nhds hcq hcqs
    filter_upwards [hcont.preimage_mem_nhds hmem] with x hx
    exact Gamma_of_lt hS hx.1 hx.2
  refine (hF.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hcinv, ratio_qss hS hσ hr]
  have hbr : β * (1 + Env.rate β) = 1 := by rw [Env.rate]; field_simp; ring
  have hs : σ * (1 + Env.rate β / σ - 1) = Env.rate β := by field_simp; ring
  rw [hs, mul_one, hbr]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 94 (T4.8): the slope of the phase line at the
monetary steady state is `< 1`: in the `(φ_t, φ_{t+1})` plane the phase line crosses the 45° line
from below. -/
theorem slope_phiss_lt_one (hS : P.Smooth) (hC : C2Prefs P) {β σ M : ℝ} (hβ0 : 0 < β)
    (hσ : 0 < σ) (hβ1 : β < 1) (hM : 0 < M) :
    1 + σ * β * phiss P σ (Env.rate β) M * M *
        (hC.u2 (qss P σ (Env.rate β)) * deriv P.c (qss P σ (Env.rate β)) -
          deriv P.u (qss P σ (Env.rate β)) * hC.c2 (qss P σ (Env.rate β))) /
        deriv P.c (qss P σ (Env.rate β)) ^ 3 < 1 := by
  have hr := Env.rate_pos hβ0 hβ1
  have hq := (qss_mem (P := P) hS hσ hr).1
  have hcp := hS.deriv_c_pos hq
  have hup := hS.deriv_u_pos hq
  have hu2 := hC.u2_neg _ hq
  have hc2 := hC.c2_nonneg hS hq
  have hphi := phiss_pos hS hσ hr hM
  have hnum : hC.u2 (qss P σ (Env.rate β)) * deriv P.c (qss P σ (Env.rate β)) -
      deriv P.u (qss P σ (Env.rate β)) * hC.c2 (qss P σ (Env.rate β)) < 0 := by
    have h1 := mul_neg_of_neg_of_pos hu2 hcp
    have h2 := mul_nonneg hup.le hc2
    linarith
  have hk : 0 < σ * β * phiss P σ (Env.rate β) M * M := by positivity
  have : σ * β * phiss P σ (Env.rate β) M * M *
      (hC.u2 (qss P σ (Env.rate β)) * deriv P.c (qss P σ (Env.rate β)) -
        deriv P.u (qss P σ (Env.rate β)) * hC.c2 (qss P σ (Env.rate β))) /
      deriv P.c (qss P σ (Env.rate β)) ^ 3 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hnum) (by positivity)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 71: `u = 2√q`, `c = q` has `u'(q) = 1/√q`. -/
theorem sqrtLinear_deriv_u {q : ℝ} (hq : 0 < q) :
    deriv Examples.sqrtLinear.u q = (Real.sqrt q)⁻¹ := by
  have hd : HasDerivAt Examples.sqrtLinear.u (2 * (1 / (2 * Real.sqrt q))) q :=
    HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hq.ne')
  rw [hd.deriv]
  have := (Real.sqrt_pos.mpr hq).ne'
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 71: `c(q) = q` has `c' = 1`. -/
theorem sqrtLinear_deriv_c (q : ℝ) : deriv Examples.sqrtLinear.c q = 1 :=
  (hasDerivAt_id q).deriv

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93 (non-vacuity of `C2Prefs`): `u = 2√q`,
`c = q`, with `u''(q) = −(2√q)⁻¹/q < 0` and `c'' = 0`. -/
noncomputable def sqrtLinear_C2 : C2Prefs Examples.sqrtLinear where
  u2 q := -(1 / (2 * Real.sqrt q)) / Real.sqrt q ^ 2
  c2 _ := 0
  hasDerivAt_deriv_u q hq := by
    have hs := (Real.sqrt_pos.mpr hq).ne'
    have h := (Real.hasDerivAt_sqrt hq.ne').inv hs
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hq] with y (hy : 0 < y)
    rw [sqrtLinear_deriv_u hy]
    rfl
  hasDerivAt_deriv_c q _ := by
    have : deriv Examples.sqrtLinear.c = fun _ => (1 : ℝ) := funext sqrtLinear_deriv_c
    rw [this]
    exact hasDerivAt_const q 1
  u2_neg q hq := by
    have hs := Real.sqrt_pos.mpr hq
    have : 0 < 1 / (2 * Real.sqrt q) / Real.sqrt q ^ 2 := by positivity
    linarith [neg_div (Real.sqrt q ^ 2) (1 / (2 * Real.sqrt q))]

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 and Fig. 4.5: a path of (4.16) through every
`φ_0 ∈ [0, φ^ss]`: a continuum of equilibria. -/
theorem tioli_exists_equilibrium (hS : P.Smooth) (hC : C2Prefs P) {β σ M y : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M) (hy : y ∈ Set.Icc 0 (phiss P σ (Env.rate β) M)) :
    ∃ φ : ℕ → ℝ, φ 0 = y ∧ IsEquilibrium P β σ M φ := by
  have hss := phiss_pos hS hσ (Env.rate_pos hβ0 hβ1) hM
  obtain ⟨φ, h0, hp, hmem⟩ := exists_path hss.le
    ((Gamma_continuousOn hS hC hβ0.le hσ.le hM).mono Set.Icc_subset_Ici_self) Gamma_zero
    ((isSteady_iff hS hβ0 hβ1 hσ hM hss.le).mpr (Or.inr rfl)).symm hy
  exact ⟨φ, h0, fun t => ⟨(hmem t).1, hp t⟩⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 72, Fig. 4.5: if the phase line is increasing (as in
example (4.19)), every equilibrium with `0 < φ_0 < φ^ss` is strictly decreasing and tends to `0`. -/
theorem tioli_tendsto_zero (hS : P.Smooth) (hC : C2Prefs P) {β σ M : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M) (hmono : MonotoneOn (Gamma P β σ M) (Set.Ici 0))
    {φ : ℕ → ℝ} (he : IsEquilibrium P β σ M φ)
    (hφ0 : φ 0 ∈ Set.Ioo 0 (phiss P σ (Env.rate β) M)) :
    StrictAnti φ ∧ Tendsto φ atTop (𝓝 0) := by
  have hss := phiss_pos hS hσ (Env.rate_pos hβ0 hβ1) hM
  have hfix : Gamma P β σ M (phiss P σ (Env.rate β) M) = phiss P σ (Env.rate β) M :=
    ((isSteady_iff hS hβ0 hβ1 hσ hM hss.le).mpr (Or.inr rfl)).symm
  have habove : ∀ x, phiss P σ (Env.rate β) M ≤ x →
      phiss P σ (Env.rate β) M ≤ Gamma P β σ M x := fun x hx => by
    have := hmono (Set.mem_Ici.mpr hss.le) (Set.mem_Ici.mpr (hss.le.trans hx)) hx
    rwa [hfix] at this
  have hbelow : ∀ x ∈ Set.Ioo 0 (phiss P σ (Env.rate β) M), x < Gamma P β σ M x :=
    fun x hx => lt_Gamma_self hS hβ0 hβ1 hσ hM hx.1 hx.2
  have hp : IsPath (Gamma P β σ M) φ := fun t => (he t).2
  have hnn : ∀ t, 0 ≤ φ t := fun t => (he t).1
  exact ⟨(path_strictAnti_of_below Gamma_zero habove hbelow hp hnn hφ0).2,
    path_tendsto_zero Gamma_zero habove hbelow
      ((Gamma_continuousOn hS hC hβ0.le hσ.le hM).mono Set.Icc_subset_Ici_self) hp hnn hφ0⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 72, Fig. 4.5: if the phase line is increasing on
`[0, φ^ss]`, every equilibrium with `φ_0 > φ^ss` is strictly increasing and unbounded, so it
violates the feasibility bound `φ_t M ≤ σ (u(q*) − c(q*))/(1 − β)`
(`Equilibrium.feasibility_bound`). -/
theorem tioli_unbounded (hS : P.Smooth) (hC : C2Prefs P) {β σ M : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M)
    (hmono : MonotoneOn (Gamma P β σ M) (Set.Icc 0 (phiss P σ (Env.rate β) M)))
    {φ : ℕ → ℝ} (he : IsEquilibrium P β σ M φ) (hφ0 : phiss P σ (Env.rate β) M < φ 0) :
    StrictMono φ ∧ Tendsto φ atTop atTop ∧
      ∃ t, σ * P.surplus P.qstar / (1 - β) < φ t * M := by
  have hss := phiss_pos hS hσ (Env.rate_pos hβ0 hβ1) hM
  have hfix : Gamma P β σ M (phiss P σ (Env.rate β) M) = phiss P σ (Env.rate β) M :=
    ((isSteady_iff hS hβ0 hβ1 hσ hM hss.le).mpr (Or.inr rfl)).symm
  have hle : ∀ x ∈ Set.Icc 0 (phiss P σ (Env.rate β) M),
      Gamma P β σ M x ≤ phiss P σ (Env.rate β) M := fun x hx =>
    (hmono hx ⟨hss.le, le_rfl⟩ hx.2).trans_eq hfix
  have hgt : ∀ x, phiss P σ (Env.rate β) M < x → Gamma P β σ M x < x :=
    fun x hx => Gamma_lt_self hS hβ0 hβ1 hσ hM hx
  have hcont : ContinuousOn (Gamma P β σ M) (Set.Ioi (phiss P σ (Env.rate β) M)) :=
    (Gamma_continuousOn hS hC hβ0.le hσ.le hM).mono (fun x hx => le_of_lt (hss.trans hx))
  obtain ⟨hmono', htend⟩ := path_unbounded_of_above hle hgt hcont (fun t => (he t).2)
    (fun t => (he t).1) hφ0
  refine ⟨hmono', htend, ?_⟩
  obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop (σ * P.surplus P.qstar / (1 - β) / M)).exists
  exact ⟨t, by rwa [div_lt_iff₀ hM] at ht⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: the printed phase line for `c(q) = q`,
`u(q) = q^(1−a)/(1 − a)`: `φ_t = β[(1 − σ) φ_{t+1} + σ φ_{t+1}^(1−a) M^(−a)]` if `φ_{t+1} M < 1`,
`φ_t = β φ_{t+1}` otherwise. -/
noncomputable def eq419 (a β σ M x : ℝ) : ℝ :=
  if x * M < 1 then β * ((1 - σ) * x + σ * x ^ (1 - a) * M ^ (-a)) else β * x

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: for `x, M > 0`,
`x^(1−a) M^(−a) = x (x M)^(−a)`. -/
theorem rpow_identity {a x M : ℝ} (hx : 0 < x) (hM : 0 < M) :
    x ^ (1 - a) * M ^ (-a) = x * (x * M) ^ (-a) := by
  rw [Real.mul_rpow hx.le hM.le, Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg hx.le]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71 (printed error: the book writes `a < 1`; it
must be `0 < a < 1`): for `a ≤ 0` the printed phase line lies strictly below the 45° line,
`Γ(x) < x` for every `x > 0`, so there is no monetary steady state. -/
theorem eq419_lt_self_of_nonpos {a β σ M x : ℝ} (ha : a ≤ 0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ0 : 0 ≤ σ) (hM : 0 < M) (hx : 0 < x) : eq419 a β σ M x < x := by
  unfold eq419
  split_ifs with h
  · have hxM : 0 < x * M := mul_pos hx hM
    have hp : (x * M) ^ (-a) ≤ 1 := Real.rpow_le_one hxM.le h.le (by linarith)
    rw [mul_assoc σ, rpow_identity hx hM]
    have h1 : σ * (x * (x * M) ^ (-a)) ≤ σ * x := by
      apply mul_le_mul_of_nonneg_left _ hσ0
      nlinarith [Real.rpow_nonneg hxM.le (-a)]
    nlinarith
  · nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71 (corrected statement, `0 < a < 1`): with
`r = 1/β − 1` and `σ ∈ (0, 1]`, `φ^ss = (1 + r/σ)^(−1/a)/M` is a monetary steady state of the
printed phase line, with `φ^ss M < 1`. -/
theorem eq419_fixed {a β σ M : ℝ} (ha0 : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ)
    (hM : 0 < M) :
    (1 + Env.rate β / σ) ^ (-1 / a) / M * M < 1 ∧
      eq419 a β σ M ((1 + Env.rate β / σ) ^ (-1 / a) / M) =
        (1 + Env.rate β / σ) ^ (-1 / a) / M := by
  have hr := Env.rate_pos hβ0 hβ1
  set k := 1 + Env.rate β / σ with hk
  have hk1 : 1 < k := by have := div_pos hr hσ0; linarith
  have hk0 : 0 < k := by linarith
  set x := k ^ (-1 / a) / M with hx
  have hxM : x * M = k ^ (-1 / a) := by rw [hx, div_mul_cancel₀ _ hM.ne']
  have hlt : x * M < 1 := by
    rw [hxM]
    exact Real.rpow_lt_one_of_one_lt_of_neg hk1 (div_neg_of_neg_of_pos (by norm_num) ha0)
  have hx0 : 0 < x := div_pos (Real.rpow_pos_of_pos hk0 _) hM
  have hpow : (x * M) ^ (-a) = k := by
    rw [hxM, ← Real.rpow_mul hk0.le]
    have : -1 / a * -a = 1 := by field_simp
    rw [this, Real.rpow_one]
  refine ⟨hlt, ?_⟩
  have hbr : β * (1 + Env.rate β) = 1 := by rw [Env.rate]; field_simp; ring
  unfold eq419
  simp only [hlt, ↓reduceIte]
  rw [mul_assoc σ, rpow_identity hx0 hM, hpow]
  clear_value x k
  have e : (1 - σ) * x + σ * (x * k) = x * (1 + Env.rate β) := by
    rw [hk]; field_simp; ring
  rw [e]
  linear_combination x * hbr

end NosalRocheteau.MoneyInEquilibrium.PhaseLine

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Example (4.19): a monotone phase line and paths to autarky

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.2, pp. 71–72, eq. (4.19) and Fig. 4.5 (T4.9).

**Link to (4.16).** For `u(q) = q^(1−a)/(1 − a)` and `c(q) = q` with `0 < a < 1`
(`prefs`, the `DMPrefs` instance `Examples.powerPrefs a 0`), `q* = 1`, `c⁻¹(y) = y` and
`u'(q)/c'(q) = q^(−a)` (`prefs_c`, `prefs_cinv`, `prefs_ratio`), so the general phase line
`Equilibrium.Gamma` of (4.16) IS the printed (4.19) `PhaseLine.eq419` on `[0, ∞)`
(`Gamma_eq_eq419`), and the equilibria of the example are exactly the nonnegative solutions of
(4.19) (`isEquilibrium_iff`). The preferences satisfy `DMPrefs.Smooth` and the second-order mixin
`PhaseLine.C2Prefs` (`prefs_C2`), so the generic toolkit of `PhaseLine` applies.

**Shape of the phase line.** For `0 < β`, `0 < σ ≤ 1`, `M > 0`:
* `Γ` is strictly increasing on `[0, ∞)` (`eq419_strictMonoOn`);
* strictly concave on `[0, 1/M]` (`eq419_strictConcaveOn`), i.e. convex in the book's
  `(φ_t, φ_{t+1})` plane where `φ_{t+1} M < 1`, and linear with slope `β` above `1/M`; it is
  NOT concave on all of `[0, ∞)`: the slope jumps up from `β (1 − σ a)` to `β` at the kink
  (`eq419_not_concaveOn`). The book's wording ("convex ... when `φ_{t+1} M < 1` and linear
  otherwise") is exact; "concave" for the whole line would be false.
* the monetary steady state is `φ^ss = (1 + r/σ)^(−1/a)/M` (`phiss_eq`).

**Dynamics (Fig. 4.5).** Every `φ_0 ∈ [0, φ^ss]` starts an equilibrium (`exists_equilibrium`,
a continuum); if `0 < φ_0 < φ^ss` the path is strictly decreasing to `0` and the price level
`1/φ_t` strictly increases (`tendsto_zero`, `price_level_strictMono`); if `φ_0 = φ^ss` it is
stationary (`eq_phiss_of_eq`); if `φ_0 > φ^ss` it is strictly increasing, unbounded and violates
the feasibility bound of T4.6 (`unbounded`). Hence the monetary steady state is the unique
equilibrium that satisfies the feasibility bound and in which money does not lose its value
asymptotically (`unique_nonvanishing`, `existsUnique_nonvanishing`).

The printed condition `a < 1` must be `0 < a < 1` (`PhaseLine.eq419_lt_self_of_nonpos`, chain A).
-/

namespace NosalRocheteau.MoneyInEquilibrium.Example419

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand NosalRocheteau.MoneyInEquilibrium.Equilibrium
open NosalRocheteau.MoneyInEquilibrium.SteadyState NosalRocheteau.MoneyInEquilibrium.PhaseLine

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: the preferences of the example,
`u(q) = q^(1−a)/(1 − a)`, `c(q) = q`, with `0 < a < 1`. -/
noncomputable def prefs (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : DMPrefs :=
  Examples.powerPrefs a 0 ha0 ha1 le_rfl

variable {a : ℝ} {ha0 : 0 < a} {ha1 : a < 1}

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: `c(q) = q`. -/
theorem prefs_c (q : ℝ) : (prefs a ha0 ha1).c q = q := by
  change (1 + 0 : ℝ)⁻¹ * q ^ ((1 : ℝ) + 0) = q
  simp

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: `c⁻¹(y) = y` for `y ≥ 0`. -/
theorem prefs_cinv {y : ℝ} (hy : 0 ≤ y) : (prefs a ha0 ha1).cinv y = y := by
  have h := (prefs a ha0 ha1).cinv_c hy
  rwa [prefs_c] at h

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: `u'(q) = q^(−a)` for `q > 0`. -/
theorem prefs_deriv_u {q : ℝ} (hq : 0 < q) : deriv (prefs a ha0 ha1).u q = q ^ (-a) :=
  (Examples.powerPrefs_hasDerivAt_u ha0 ha1 le_rfl hq).deriv

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: `c'(q) = 1` for `q > 0`. -/
theorem prefs_deriv_c {q : ℝ} (hq : 0 < q) : deriv (prefs a ha0 ha1).c q = 1 := by
  exact (Examples.powerPrefs_hasDerivAt_c ha0 ha1 le_rfl hq).deriv.trans (Real.rpow_zero q)

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: `u'(q)/c'(q) = q^(−a)` for `q > 0`. -/
theorem prefs_ratio {q : ℝ} (hq : 0 < q) : ratio (prefs a ha0 ha1) q = q ^ (-a) := by
  rw [ratio, prefs_deriv_u hq, prefs_deriv_c hq, div_one]

/-- Nosal and Rocheteau (2011), Ch 4, p. 71: the example satisfies `DMPrefs.Smooth`. -/
theorem prefs_smooth : (prefs a ha0 ha1).Smooth :=
  Examples.powerPrefs_smooth a 0 ha0 ha1 le_rfl

/-- Nosal and Rocheteau (2011), Ch 4, p. 71: `q* = 1` in example (4.19). -/
theorem prefs_qstar : (prefs a ha0 ha1).qstar = 1 :=
  Examples.powerPrefs_qstar ha0 ha1 le_rfl

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93 (second-order mixin for (4.19)):
`u''(q) = −a q^(−a−1) < 0`, `c'' = 0`. -/
noncomputable def prefs_C2 (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    C2Prefs (prefs a ha0 ha1) where
  u2 q := -a * q ^ (-a - 1)
  c2 _ := 0
  hasDerivAt_deriv_u q hq := by
    have h : HasDerivAt (fun y : ℝ => y ^ (-a)) (-a * q ^ (-a - 1)) q :=
      Real.hasDerivAt_rpow_const (Or.inl hq.ne')
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hq] with y (hy : 0 < y)
    exact prefs_deriv_u hy
  hasDerivAt_deriv_c q hq := by
    refine (hasDerivAt_const q (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hq] with y (hy : 0 < y)
    exact prefs_deriv_c hy
  u2_neg q hq := by
    have := Real.rpow_pos_of_pos hq (-a - 1)
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.16) and (4.19), pp. 68 and 71: the general phase line
of (4.16) for the preferences of the example is the printed (4.19) on `[0, ∞)`. -/
theorem Gamma_eq_eq419 {β σ M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    Gamma (prefs a ha0 ha1) β σ M x = eq419 a β σ M x := by
  have h1a : (1 : ℝ) - a ≠ 0 := by linarith
  rcases hx.lt_or_eq with hx | rfl
  · have hxM : 0 < x * M := mul_pos hx hM
    rw [Gamma, prefs_cinv hxM.le, prefs_ratio hxM, eq419]
    split_ifs with h
    · have h1 : 1 < (x * M) ^ (-a) :=
        Real.one_lt_rpow_of_pos_of_lt_one_of_neg hxM h (neg_neg_of_pos ha0)
      rw [max_eq_left (by linarith), mul_assoc σ, rpow_identity hx hM]
      ring
    · have h1 : (x * M) ^ (-a) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (not_lt.mp h) (by linarith)
      rw [max_eq_right (by linarith)]
      ring
  · simp [Gamma, eq419, Real.zero_rpow h1a]

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: the equilibria of the example are the
nonnegative solutions of (4.19). -/
theorem isEquilibrium_iff {β σ M : ℝ} (hM : 0 < M) {φ : ℕ → ℝ} :
    IsEquilibrium (prefs a ha0 ha1) β σ M φ ↔ (∀ t, 0 ≤ φ t) ∧ IsPath (eq419 a β σ M) φ := by
  constructor
  · intro h
    refine ⟨fun t => (h t).1, fun t => ?_⟩
    rw [← Gamma_eq_eq419 hM (h (t + 1)).1]
    exact (h t).2
  · rintro ⟨hnn, hp⟩ t
    refine ⟨hnn t, ?_⟩
    rw [Gamma_eq_eq419 hM (hnn (t + 1))]
    exact hp t

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: the nonlinear branch of (4.19),
`β[(1 − σ) x + σ x^(1−a) M^(−a)]`. -/
noncomputable def branch (a β σ M x : ℝ) : ℝ := β * ((1 - σ) * x + σ * x ^ (1 - a) * M ^ (-a))

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: the nonlinear branch is strictly increasing
on `[0, ∞)` for `β > 0`, `0 < σ ≤ 1`, `M > 0`. -/
theorem branch_strictMonoOn {β σ M : ℝ} (ha1' : a < 1) (hβ : 0 < β) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hM : 0 < M) : StrictMonoOn (branch a β σ M) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  have h1 : x ^ (1 - a) < y ^ (1 - a) := Real.rpow_lt_rpow hx hxy (by linarith)
  have hMa : 0 < M ^ (-a) := Real.rpow_pos_of_pos hM _
  have h2 : σ * x ^ (1 - a) * M ^ (-a) < σ * y ^ (1 - a) * M ^ (-a) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 hσ0) hMa
  have h3 : (1 - σ) * x ≤ (1 - σ) * y := mul_le_mul_of_nonneg_left hxy.le (by linarith)
  unfold branch
  exact mul_lt_mul_of_pos_left (by linarith) hβ

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: at the kink `x = 1/M` the nonlinear branch
equals `β/M`, so (4.19) is continuous there. -/
theorem branch_inv {β σ M : ℝ} (hM : 0 < M) : branch a β σ M M⁻¹ = β * M⁻¹ := by
  have hi : 0 < M⁻¹ := inv_pos.mpr hM
  rw [branch, mul_assoc σ, rpow_identity hi hM, inv_mul_cancel₀ hM.ne', Real.one_rpow]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: on `[0, 1/M]` the phase line is the
nonlinear branch. -/
theorem eq419_eq_branch {β σ M x : ℝ} (hM : 0 < M) (hx : x ≤ M⁻¹) :
    eq419 a β σ M x = branch a β σ M x := by
  unfold eq419
  split_ifs with h
  · rfl
  · have : x = M⁻¹ := le_antisymm hx (by rw [inv_le_iff_one_le_mul₀ hM]; linarith)
    rw [this, branch_inv hM]

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, Fig. 4.5 (T4.9): for `0 < a < 1`, `β > 0`,
`0 < σ ≤ 1`, `M > 0`, the phase line (4.19) is strictly increasing on `[0, ∞)`. -/
theorem eq419_strictMonoOn {β σ M : ℝ} (ha1' : a < 1) (hβ : 0 < β) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hM : 0 < M) : StrictMonoOn (eq419 a β σ M) (Set.Ici 0) := by
  have hb := branch_strictMonoOn ha1' hβ hσ0 hσ1 hM
  have hi : 0 < M⁻¹ := inv_pos.mpr hM
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  by_cases hyM : y ≤ M⁻¹
  · rw [eq419_eq_branch hM (hxy.le.trans hyM), eq419_eq_branch hM hyM]
    exact hb hx hy hxy
  · push Not at hyM
    have hey : eq419 a β σ M y = β * y := by
      unfold eq419
      have : ¬ y * M < 1 := by
        rw [not_lt]; have := (inv_lt_iff_one_lt_mul₀ hM).mp hyM; linarith
      simp only [this, ↓reduceIte]
    rw [hey]
    by_cases hxM : x ≤ M⁻¹
    · rw [eq419_eq_branch hM hxM]
      rcases hxM.lt_or_eq with hlt | heq
      · have := hb hx hi.le hlt
        rw [branch_inv hM] at this
        nlinarith
      · rw [heq, branch_inv hM]; nlinarith
    · push Not at hxM
      have : ¬ x * M < 1 := by
        rw [not_lt]; have := (inv_lt_iff_one_lt_mul₀ hM).mp hxM; linarith
      unfold eq419
      simp only [this, ↓reduceIte]
      nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 (T4.9): the phase line of (4.16) is increasing on
`[0, ∞)` in example (4.19). -/
theorem Gamma_monotoneOn {β σ M : ℝ} (hβ : 0 < β) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hM : 0 < M) :
    MonotoneOn (Gamma (prefs a ha0 ha1) β σ M) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [Gamma_eq_eq419 hM hx, Gamma_eq_eq419 hM hy]
  exact (eq419_strictMonoOn ha1 hβ hσ0 hσ1 hM).monotoneOn hx hy hxy

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, Fig. 4.5 (T4.9): for `0 < a < 1`, `β, σ > 0`,
`M > 0`, the phase line (4.19) is strictly concave on `[0, 1/M]` (convex in the book's
`(φ_t, φ_{t+1})` plane where `φ_{t+1} M < 1`). -/
theorem eq419_strictConcaveOn {β σ M : ℝ} (ha0' : 0 < a) (ha1' : a < 1) (hβ : 0 < β)
    (hσ0 : 0 < σ) (hM : 0 < M) : StrictConcaveOn ℝ (Set.Icc 0 M⁻¹) (eq419 a β σ M) := by
  have hr := Real.strictConcaveOn_rpow (p := 1 - a) (by linarith) (by linarith)
  have hk : 0 < β * σ * M ^ (-a) := by have := Real.rpow_pos_of_pos hM (-a); positivity
  refine ⟨convex_Icc 0 M⁻¹, fun x hx y hy hxy s t hs ht hst => ?_⟩
  have hmem : s • x + t • y ∈ Set.Icc 0 M⁻¹ := convex_Icc 0 M⁻¹ hx hy hs.le ht.le hst
  rw [eq419_eq_branch hM hx.2, eq419_eq_branch hM hy.2, eq419_eq_branch hM hmem.2]
  have h := hr.2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy hs ht hst
  simp only [smul_eq_mul] at h ⊢
  unfold branch
  have := mul_lt_mul_of_pos_left h hk
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, Fig. 4.5 (precision of T4.9): for `0 < a < 1`,
`β, σ > 0`, `M > 0`, the phase line (4.19) is NOT concave on `[0, ∞)`: with `x = 1/(2M)`,
`y = 3/(2M)`, `Γ((x + y)/2) < (Γ(x) + Γ(y))/2` (the slope jumps up at the kink `1/M`); this
holds for every `a > 0`. -/
theorem eq419_not_concaveOn {β σ M : ℝ} (ha0' : 0 < a) (hβ : 0 < β)
    (hσ0 : 0 < σ) (hM : 0 < M) : ¬ ConcaveOn ℝ (Set.Ici 0) (eq419 a β σ M) := by
  intro hc
  have hi : 0 < M⁻¹ := inv_pos.mpr hM
  have hx : (0 : ℝ) ≤ M⁻¹ / 2 := by positivity
  have hy : (0 : ℝ) ≤ 3 * M⁻¹ / 2 := by positivity
  have h := hc.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have hmid : 1 / 2 * (M⁻¹ / 2) + 1 / 2 * (3 * M⁻¹ / 2) = M⁻¹ := by ring
  rw [hmid, eq419_eq_branch (x := M⁻¹) hM le_rfl, branch_inv hM,
    eq419_eq_branch (x := M⁻¹ / 2) hM (by linarith)] at h
  have hey : eq419 a β σ M (3 * M⁻¹ / 2) = β * (3 * M⁻¹ / 2) := by
    unfold eq419
    have : ¬ 3 * M⁻¹ / 2 * M < 1 := by
      rw [not_lt, show 3 * M⁻¹ / 2 * M = 3 / 2 * (M⁻¹ * M) by ring, inv_mul_cancel₀ hM.ne']
      norm_num
    simp only [this, ↓reduceIte]
  rw [hey] at h
  have hx0 : 0 < M⁻¹ / 2 := by positivity
  have hp : (M⁻¹ / 2) ^ (1 - a) * M ^ (-a) = M⁻¹ / 2 * (1 / 2) ^ (-a) := by
    rw [rpow_identity hx0 hM, show M⁻¹ / 2 * M = 1 / 2 * (M⁻¹ * M) by ring,
      inv_mul_cancel₀ hM.ne', mul_one]
  have hgt : 1 < (1 / 2 : ℝ) ^ (-a) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num) (neg_neg_of_pos ha0')
  unfold branch at h
  rw [mul_assoc σ, hp] at h
  have hk : 0 < β * σ * (M⁻¹ / 2) := by positivity
  nlinarith [mul_lt_mul_of_pos_left hgt hk]

variable {β σ M : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, (4.17)–(4.19), pp. 70–71: in example (4.19) the monetary
steady state is `φ^ss = (1 + r/σ)^(−1/a)/M`. -/
theorem phiss_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hM : 0 < M) :
    phiss (prefs a ha0 ha1) σ (Env.rate β) M = (1 + Env.rate β / σ) ^ (-1 / a) / M := by
  obtain ⟨-, hfix⟩ := eq419_fixed ha0 hβ0 hβ1 hσ0 hM
  have hk : 0 < 1 + Env.rate β / σ := by
    have := div_pos (Env.rate_pos hβ0 hβ1) hσ0; linarith
  have hx0 : 0 < (1 + Env.rate β / σ) ^ (-1 / a) / M := div_pos (Real.rpow_pos_of_pos hk _) hM
  have hG : (1 + Env.rate β / σ) ^ (-1 / a) / M =
      Gamma (prefs a ha0 ha1) β σ M ((1 + Env.rate β / σ) ^ (-1 / a) / M) := by
    rw [Gamma_eq_eq419 hM hx0.le, hfix]
  rcases (isSteady_iff prefs_smooth hβ0 hβ1 hσ0 hM hx0.le).mp hG with h | h
  · exact absurd h hx0.ne'
  · exact h.symm

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, Fig. 4.5 (T4.9): every `φ_0 ∈ [0, φ^ss]` starts an
equilibrium of example (4.19): a continuum of equilibria. -/
theorem exists_equilibrium (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hM : 0 < M) {y : ℝ}
    (hy : y ∈ Set.Icc 0 (phiss (prefs a ha0 ha1) σ (Env.rate β) M)) :
    ∃ φ : ℕ → ℝ, φ 0 = y ∧ IsEquilibrium (prefs a ha0 ha1) β σ M φ :=
  tioli_exists_equilibrium prefs_smooth (prefs_C2 a ha0 ha1) hβ0 hβ1 hσ0 hM hy

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, Fig. 4.5 (T4.9): in example (4.19), every
equilibrium with `0 < φ_0 < φ^ss` is strictly decreasing and tends to `0`. -/
theorem tendsto_zero (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hM : 0 < M)
    {φ : ℕ → ℝ} (he : IsEquilibrium (prefs a ha0 ha1) β σ M φ)
    (hφ0 : φ 0 ∈ Set.Ioo 0 (phiss (prefs a ha0 ha1) σ (Env.rate β) M)) :
    StrictAnti φ ∧ Tendsto φ atTop (𝓝 0) :=
  tioli_tendsto_zero prefs_smooth (prefs_C2 a ha0 ha1) hβ0 hβ1 hσ0 hM
    (Gamma_monotoneOn hβ0 hσ0 hσ1 hM) he hφ0

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 (T4.9): along these equilibria the price level
`1/φ_t` is strictly increasing (inflation with a constant money supply). -/
theorem price_level_strictMono (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hM : 0 < M) {φ : ℕ → ℝ} (he : IsEquilibrium (prefs a ha0 ha1) β σ M φ)
    (hφ0 : φ 0 ∈ Set.Ioo 0 (phiss (prefs a ha0 ha1) σ (Env.rate β) M)) :
    StrictMono fun t => (φ t)⁻¹ := by
  have hanti := (tendsto_zero hβ0 hβ1 hσ0 hσ1 hM he hφ0).1
  have hpos : ∀ t, 0 < φ t := by
    rcases he.eq_zero_or_pos hβ0 hσ0.le with h | h
    · exact absurd (h 0) hφ0.1.ne'
    · exact h
  intro s t hst
  exact (inv_lt_inv₀ (hpos s) (hpos t)).mpr (hanti hst)

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 (T4.9): in example (4.19), an equilibrium with
`φ_0 = φ^ss` is stationary (`Γ` is strictly increasing, hence injective). -/
theorem eq_phiss_of_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hM : 0 < M)
    {φ : ℕ → ℝ} (he : IsEquilibrium (prefs a ha0 ha1) β σ M φ)
    (hφ0 : φ 0 = phiss (prefs a ha0 ha1) σ (Env.rate β) M) (t : ℕ) :
    φ t = phiss (prefs a ha0 ha1) σ (Env.rate β) M := by
  have hss := phiss_pos prefs_smooth hσ0 (Env.rate_pos hβ0 hβ1) hM (P := prefs a ha0 ha1)
  have hfix : eq419 a β σ M (phiss (prefs a ha0 ha1) σ (Env.rate β) M) =
      phiss (prefs a ha0 ha1) σ (Env.rate β) M := by
    rw [← Gamma_eq_eq419 hM hss.le]
    exact ((isSteady_iff prefs_smooth hβ0 hβ1 hσ0 hM hss.le).mpr (Or.inr rfl)).symm
  have hmono := eq419_strictMonoOn ha1 hβ0 hσ0 hσ1 hM
  induction t with
  | zero => exact hφ0
  | succ n ih =>
    have h1 := (he n).2
    rw [ih, Gamma_eq_eq419 hM (he (n + 1)).1, ← hfix] at h1
    exact (hmono.injOn (Set.mem_Ici.mpr (he (n + 1)).1) (Set.mem_Ici.mpr hss.le) h1.symm)

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, Fig. 4.5 (T4.9): in example (4.19), every
equilibrium with `φ_0 > φ^ss` is strictly increasing and unbounded, and violates the feasibility
bound `φ_t M ≤ σ (u(q*) − c(q*))/(1 − β)` (`Equilibrium.feasibility_bound`, T4.6). -/
theorem unbounded (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hM : 0 < M)
    {φ : ℕ → ℝ} (he : IsEquilibrium (prefs a ha0 ha1) β σ M φ)
    (hφ0 : phiss (prefs a ha0 ha1) σ (Env.rate β) M < φ 0) :
    StrictMono φ ∧ Tendsto φ atTop atTop ∧
      ∃ t, σ * (prefs a ha0 ha1).surplus (prefs a ha0 ha1).qstar / (1 - β) < φ t * M :=
  tioli_unbounded prefs_smooth (prefs_C2 a ha0 ha1) hβ0 hβ1 hσ0 hM
    ((Gamma_monotoneOn hβ0 hσ0 hσ1 hM).mono Set.Icc_subset_Ici_self) he hφ0

/-- Nosal and Rocheteau (2011), Ch 4, p. 72 (T4.9): in example (4.19), an equilibrium that
satisfies the feasibility bound of T4.6 and along which money does not lose its value
asymptotically is the monetary steady state. -/
theorem unique_nonvanishing (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hM : 0 < M) {φ : ℕ → ℝ} (he : IsEquilibrium (prefs a ha0 ha1) β σ M φ)
    (hF : ∀ t, φ t * M ≤ σ * (prefs a ha0 ha1).surplus (prefs a ha0 ha1).qstar / (1 - β))
    (hv : ¬ Tendsto φ atTop (𝓝 0)) (t : ℕ) :
    φ t = phiss (prefs a ha0 ha1) σ (Env.rate β) M := by
  rcases lt_trichotomy (φ 0) (phiss (prefs a ha0 ha1) σ (Env.rate β) M) with hlt | heq | hgt
  · rcases (he 0).1.lt_or_eq with hpos | hzero
    · exact absurd (tendsto_zero hβ0 hβ1 hσ0 hσ1 hM he ⟨hpos, hlt⟩).2 hv
    · rcases he.eq_zero_or_pos hβ0 hσ0.le with h | h
      · exact absurd (tendsto_const_nhds.congr (fun s => (h s).symm)) hv
      · exact absurd hzero.symm (h 0).ne'
  · exact eq_phiss_of_eq hβ0 hβ1 hσ0 hσ1 hM he heq t
  · obtain ⟨-, -, s, hs⟩ := unbounded hβ0 hβ1 hσ0 hσ1 hM he hgt
    exact absurd (hF s) (not_le.mpr hs)

/-- Nosal and Rocheteau (2011), Ch 4, p. 72 (T4.9): in example (4.19) there is a unique
equilibrium satisfying the feasibility bound in which the value of money does not vanish
asymptotically: the monetary steady state. -/
theorem existsUnique_nonvanishing (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hM : 0 < M) :
    ∃! φ : ℕ → ℝ, IsEquilibrium (prefs a ha0 ha1) β σ M φ ∧
      (∀ t, φ t * M ≤ σ * (prefs a ha0 ha1).surplus (prefs a ha0 ha1).qstar / (1 - β)) ∧
      ¬ Tendsto φ atTop (𝓝 0) := by
  have hr := Env.rate_pos hβ0 hβ1
  have hss := phiss_pos prefs_smooth hσ0 hr hM (P := prefs a ha0 ha1)
  refine ⟨fun _ => phiss (prefs a ha0 ha1) σ (Env.rate β) M,
    ⟨isEquilibrium_const_phiss prefs_smooth hβ0 hβ1 hσ0 hM, fun _ => ?_, ?_⟩, ?_⟩
  · obtain ⟨V, W, hV, hW, hW0, hB⟩ := feasibility_hyps_phiss prefs_smooth hβ0 hβ1 hσ0 hM
      (P := prefs a ha0 ha1)
    exact feasibility_bound (φ := fun _ => phiss (prefs a ha0 ha1) σ (Env.rate β) M) hβ0.le hβ1
      hσ0.le hM.le (fun _ => hss.le) hV hW hW0 hB 0
  · intro h
    exact hss.ne' (tendsto_nhds_unique tendsto_const_nhds h)
  · rintro ψ ⟨he, hF, hv⟩
    exact funext (unique_nonvanishing hβ0 hβ1 hσ0 hσ1 hM he hF hv)

end NosalRocheteau.MoneyInEquilibrium.Example419

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Example (4.20): a backward-bending phase line

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.2, pp. 72–74, eqs. (4.20)–(4.22),
Figs. 4.6–4.7 (T4.10).

**Preferences.** `σ = 1`, `c(q) = q` and `u(q) = [(q + b)^(1−a) − b^(1−a)]/(1 − a)`
(`Examples.correctedU`) with `a > 1`, `0 < b < 1`. Then `u(0) = 0`, `u'(q) = (q + b)^(−a)`
(`hasDerivAt_u`), `u` is strictly increasing and strictly concave on `[0, ∞)`
(`u_strictMonoOn`, `u_strictConcaveOn`), and `u'(q) = c'(q) = 1` iff `q = q* = 1 − b`
(`deriv_u_eq_one_iff`). But `u'(0) = b^(−a)` is finite (`hasDerivAt_u` at `0`), so the Inada
condition fails (`not_inada`) and `u` is NOT the utility of any `DMPrefs` (`not_dmPrefs`): the
results of this file carry their own hypotheses and do not use the general (4.16) machinery.

**(4.20) is the (4.16) phase line.** With `c = q`, (4.16) reads
`Γ(x) = β x [1 + σ (u'(q) − 1)]`, `q = min(x M, q*)` (`phaseLine`); for these preferences and
`σ = 1` this is the printed (4.20) `eq420` on `[0, ∞)` (`eq420_eq_phaseLine`).

**Steady state and slope.** For `a > 0`, `0 < β < 1`, `M > 0`, `0 < b < β^(1/a)`:
* `φ^ss = (β^(1/a) − b)/M` (`phiss`) is the unique positive steady state of (4.20)
  (`eq420_phiss`, `eq_phiss_of_fixed`), positive iff `b < β^(1/a)` (`phiss_pos_iff`);
* (4.21)–(4.22): `Γ` is strictly differentiable at `φ^ss` with
  `Γ'(φ^ss) = 1 − a (β^(1/a) − b)/β^(1/a)` (`slopeSS`, `hasStrictDerivAt_phiss`), and
  `Γ'(φ^ss) < 1` (`slope_lt_one`);
* for `a > 1` the slope is negative iff `a b/(a − 1) < β^(1/a)` (`slope_neg_iff`), and then the
  phase line bends backward: it is not monotone (`not_monotoneOn`);
* `|Γ'(φ^ss)| > 1` iff `a (β^(1/a) − b) > 2 β^(1/a)` (the condition of Fig. 4.6,
  `one_lt_abs_slope_iff`), and `|Γ'(φ^ss)| < 1` otherwise (`abs_slope_lt_one_iff`);
* as `b → 0`, `Γ'(φ^ss) → 1 − a` (`tendsto_slope`): for `a > 2` and `b` near `0`,
  `Γ'(φ^ss) < −1`; for `1 < a < 2` and `b` near `0`, `|Γ'(φ^ss)| < 1`
  (`eventually_slope_lt_neg_one`, `eventually_abs_slope_lt_one`);
* for `0 < b < β < 1`, `Γ'(φ^ss)` is strictly decreasing in `a` on `(1, ∞)`: the phase line
  becomes flatter at the steady state (in the book's plot) as `a` increases
  (`slopeSS_strictAntiOn`).

**Fig. 4.7** (`b = r = 0.1`, so `β = 10/11`, `σ = M = 1`): the phase line bends backward for
`a = 1.5, 2.2, 4`; `|Γ'(φ^ss)| < 1` for `a = 1.5` and `a = 2.2` (since `(a − 2) β^(1/a) ≤ a b`
there), and `|Γ'(φ^ss)| > 1` for `a = 4` (`fig47_a15`, `fig47_a22`, `fig47_a4`). Note that at
`a = 2.2` the steady state is locally unstable although `a > 2`: the book's "stable for `a > 2`"
holds only for `b` close to `0`, as the text says.
-/

namespace NosalRocheteau.MoneyInEquilibrium.Example420

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), Ch 4, (4.20), p. 72: the phase line of the example
(`σ = 1`): `Γ(x) = β x/(x M + b)^a` if `x M < 1 − b`, `Γ(x) = β x` otherwise. -/
noncomputable def eq420 (a β M b x : ℝ) : ℝ :=
  if x * M < 1 - b then β * x / (x * M + b) ^ a else β * x

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68, with `c(q) = q`: the phase line
`Γ(x) = β x [1 + σ (u'(q) − 1)]` with `q = min(x M, q*)`, for a marginal utility `du`. -/
noncomputable def phaseLine (du : ℝ → ℝ) (β σ M qstar x : ℝ) : ℝ :=
  β * x * (1 + σ * (du (min (x * M) qstar) - 1))

variable {a b : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: `u(q) = [(q + b)^(1−a) − b^(1−a)]/(1 − a)` has
derivative `(q + b)^(−a)` at every `q > −b` (`a ≠ 1`); in particular `u'(0) = b^(−a)` is
finite. -/
theorem hasDerivAt_u (ha : a ≠ 1) {q : ℝ} (hq : 0 < q + b) :
    HasDerivAt (Examples.correctedU a b) ((q + b) ^ (-a)) q := by
  have h1 : (1 : ℝ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have hd : HasDerivAt (fun y : ℝ => y + b) 1 q := (hasDerivAt_id q).add_const b
  have hp : HasDerivAt (fun y : ℝ => (y + b) ^ (1 - a)) (1 * (1 - a) * (q + b) ^ (1 - a - 1)) q :=
    hd.rpow_const (Or.inl hq.ne')
  have h := (hp.sub_const (b ^ (1 - a))).div_const (1 - a)
  exact h.congr_deriv (by rw [show (1 : ℝ) - a - 1 = -a by ring]; field_simp)

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: `u(0) = 0`. -/
theorem u_zero : Examples.correctedU a b 0 = 0 := by simp [Examples.correctedU]

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `a > 1`, `b > 0`, `u` is strictly increasing
on `[0, ∞)`. -/
theorem u_strictMonoOn (ha : 1 < a) (hb : 0 < b) :
    StrictMonoOn (Examples.correctedU a b) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (_ : 0 ≤ y) hxy
  have h := Real.rpow_lt_rpow_of_neg (by linarith : 0 < x + b) (by linarith : x + b < y + b)
    (by linarith : 1 - a < 0)
  unfold Examples.correctedU
  have key : ((x + b) ^ (1 - a) - b ^ (1 - a)) / (1 - a) - ((y + b) ^ (1 - a) - b ^ (1 - a)) /
      (1 - a) = ((x + b) ^ (1 - a) - (y + b) ^ (1 - a)) / (1 - a) := by ring
  have : ((x + b) ^ (1 - a) - (y + b) ^ (1 - a)) / (1 - a) < 0 :=
    div_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `a > 1`, `b > 0`, `u` is strictly concave on
`[0, ∞)` (`u'(q) = (q + b)^(−a)` is strictly decreasing). -/
theorem u_strictConcaveOn (ha : 1 < a) (hb : 0 < b) :
    StrictConcaveOn ℝ (Set.Ici 0) (Examples.correctedU a b) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) ?_ ?_
  · intro x (hx : 0 ≤ x)
    exact (hasDerivAt_u ha.ne' (by linarith : 0 < x + b)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro x (hx : 0 < x) y (_ : 0 < y) hxy
    rw [(hasDerivAt_u ha.ne' (by linarith : 0 < x + b)).deriv,
      (hasDerivAt_u ha.ne' (by linarith : 0 < y + b)).deriv]
    exact Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `a > 0`, `b > 0` and `q > −b`,
`u'(q) = c'(q) = 1` iff `q = q* = 1 − b`. -/
theorem deriv_u_eq_one_iff (ha : 1 < a) {q : ℝ} (hq : 0 < q + b) :
    deriv (Examples.correctedU a b) q = 1 ↔ q = 1 - b := by
  rw [(hasDerivAt_u ha.ne' hq).deriv]
  constructor
  · intro h
    have h2 := congrArg (fun y => y ^ (-a)⁻¹) h
    simp only [Real.one_rpow] at h2
    rw [Real.rpow_rpow_inv hq.le (by linarith)] at h2
    linarith
  · intro h
    rw [show q + b = 1 by linarith, Real.one_rpow]

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `a > 1`, `b > 0` the Inada condition fails:
`u(q)/q → b^(−a) < ∞`, so `u(q)/q` does not tend to `∞` as `q → 0⁺`. -/
theorem not_inada (ha : 1 < a) (hb : 0 < b) :
    ¬ Tendsto (fun q => Examples.correctedU a b q / q) (𝓝[>] 0) atTop := by
  have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_u ha.ne' (by linarith : 0 < 0 + b))
  have h' := h.mono_left (nhdsWithin_mono _ (fun x (hx : 0 < x) => hx.ne'))
  have he : slope (Examples.correctedU a b) 0 = fun q => Examples.correctedU a b q / q := by
    funext q
    rw [slope_def_field, u_zero, sub_zero, sub_zero]
  rw [he] at h'
  exact not_tendsto_atTop_of_tendsto_nhds h'

/-- Nosal and Rocheteau (2011), Ch 4, p. 72 (T4.10): the utility of example (4.20) is not the
utility of any `DMPrefs` (it violates the Inada condition `u'(0) = ∞`). -/
theorem not_dmPrefs (ha : 1 < a) (hb : 0 < b) : ¬ ∃ P : DMPrefs, P.u = Examples.correctedU a b := by
  rintro ⟨P, hP⟩
  have := P.u_inada
  rw [hP] at this
  exact not_inada ha hb this

/-- Nosal and Rocheteau (2011), Ch 4, (4.16) and (4.20), pp. 68 and 72: for `a > 1`,
`0 < b < 1`, `M > 0` and `x ≥ 0`, the (4.16) phase line with `c(q) = q`,
`u = Examples.correctedU a b`, `σ = 1` and `q* = 1 − b` is the printed (4.20). -/
theorem eq420_eq_phaseLine (ha : 1 < a) (hb : 0 < b) {β M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    eq420 a β M b x = phaseLine (deriv (Examples.correctedU a b)) β 1 M (1 - b) x := by
  have hxM : 0 ≤ x * M := mul_nonneg hx hM.le
  unfold eq420 phaseLine
  split_ifs with h
  · rw [min_eq_left h.le, (hasDerivAt_u ha.ne' (by linarith : 0 < x * M + b)).deriv,
      Real.rpow_neg (by linarith), div_eq_mul_inv]
    ring
  · rw [min_eq_right (not_lt.mp h), (deriv_u_eq_one_iff ha (by linarith)).mpr rfl]
    ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: the steady state `φ^ss = (β^(1/a) − b)/M` of (4.20). -/
noncomputable def phiss (a β M b : ℝ) : ℝ := (β ^ (1 / a) - b) / M

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `M > 0`, `φ^ss > 0` iff `b < β^(1/a)`. -/
theorem phiss_pos_iff {β M : ℝ} (hM : 0 < M) : 0 < phiss a β M b ↔ b < β ^ (1 / a) := by
  rw [phiss, div_pos_iff_of_pos_right hM, sub_pos]

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: `φ^ss M = β^(1/a) − b`. -/
theorem phiss_mul {β M : ℝ} (hM : 0 < M) : phiss a β M b * M = β ^ (1 / a) - b := by
  rw [phiss, div_mul_cancel₀ _ hM.ne']

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: `(β^(1/a))^a = β` for `β ≥ 0`, `a ≠ 0`. -/
theorem rpow_one_div_rpow {β : ℝ} (ha : a ≠ 0) (hβ : 0 ≤ β) : (β ^ (1 / a)) ^ a = β := by
  rw [← Real.rpow_mul hβ, one_div_mul_cancel ha, Real.rpow_one]

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `a > 0`, `0 < β < 1`, `β^(1/a) < 1`. -/
theorem rpow_one_div_lt_one {β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1) :
    β ^ (1 / a) < 1 :=
  Real.rpow_lt_one hβ0.le hβ1 (by positivity)

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `a ≥ 1`, `0 < β < 1`, `β ≤ β^(1/a)`. -/
theorem le_rpow_one_div {β : ℝ} (ha : 1 ≤ a) (hβ0 : 0 < β) (hβ1 : β < 1) :
    β ≤ β ^ (1 / a) := by
  have h := Real.rpow_le_rpow_of_exponent_ge hβ0 hβ1.le
    (show 1 / a ≤ 1 by rw [div_le_one (by linarith)]; exact ha)
  rwa [Real.rpow_one] at h

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: at `φ^ss`, the argument `φ^ss M` lies in the
nonlinear region `[0, 1 − b)`. -/
theorem phiss_mul_lt {β M : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) :
    phiss a β M b * M < 1 - b := by
  rw [phiss_mul hM]; linarith [rpow_one_div_lt_one ha hβ0 hβ1]

/-- Nosal and Rocheteau (2011), Ch 4, p. 72 (T4.10): for `a > 0`, `0 < β < 1`, `M > 0`,
`φ^ss = (β^(1/a) − b)/M` is a steady state of (4.20). -/
theorem eq420_phiss {β M : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) :
    eq420 a β M b (phiss a β M b) = phiss a β M b := by
  have hlt := phiss_mul_lt (b := b) ha hβ0 hβ1 hM
  unfold eq420
  simp only [hlt, ↓reduceIte]
  rw [phiss_mul hM, sub_add_cancel, rpow_one_div_rpow ha.ne' hβ0.le]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 72 (T4.10): for `a > 0`, `β < 1`, `M > 0`, `b ≥ 0`,
every positive steady state of (4.20) is `φ^ss`. -/
theorem eq_phiss_of_fixed {β M x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hβ1 : β < 1) (hM : 0 < M)
    (hx : 0 < x) (hfix : eq420 a β M b x = x) : x = phiss a β M b := by
  unfold eq420 at hfix
  split_ifs at hfix with h
  · have hy : 0 < x * M + b := by have := mul_pos hx hM; linarith
    have hp : (x * M + b) ^ a = β := by
      have hp0 := Real.rpow_pos_of_pos hy a
      field_simp at hfix
      nlinarith
    have h2 : x * M + b = β ^ (1 / a) := by
      rw [← hp, ← Real.rpow_mul hy.le, mul_one_div_cancel ha.ne', Real.rpow_one]
    rw [phiss, ← h2]
    field_simp
    ring
  · nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.22), p. 73: the slope of (4.20) at the steady state,
`Γ'(φ^ss) = 1 − a (β^(1/a) − b)/β^(1/a)`. -/
noncomputable def slopeSS (a β b : ℝ) : ℝ := 1 - a * (β ^ (1 / a) - b) / β ^ (1 / a)

/-- Nosal and Rocheteau (2011), Ch 4, (4.21)–(4.22), p. 73 (T4.10): for `a > 0`, `0 < β < 1`,
`M > 0`, the phase line (4.20) is strictly differentiable at `φ^ss` with derivative
`1 − a (β^(1/a) − b)/β^(1/a)`. -/
theorem hasStrictDerivAt_phiss {β M : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : 0 < M) : HasStrictDerivAt (eq420 a β M b) (slopeSS a β b) (phiss a β M b) := by
  set x0 := phiss a β M b with hx0
  set y := β ^ (1 / a) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hβ0 _
  have hx0M : x0 * M + b = y := by rw [hx0, phiss_mul hM]; ring
  have hlt : x0 * M < 1 - b := phiss_mul_lt ha hβ0 hβ1 hM
  have haff : HasStrictDerivAt (fun x : ℝ => x * M + b) M x0 :=
    ((hasStrictDerivAt_id x0).mul_const M).add_const b |>.congr_deriv (one_mul M)
  have hpow : HasStrictDerivAt (fun x : ℝ => (x * M + b) ^ (-a))
      (-a * (x0 * M + b) ^ (-a - 1) * M) x0 :=
    HasStrictDerivAt.comp (h₂ := fun z : ℝ => z ^ (-a)) x0
      (Real.hasStrictDerivAt_rpow_const_of_ne (by rw [hx0M]; exact hy0.ne') (-a)) haff
  have hF : HasStrictDerivAt (fun x : ℝ => β * x * (x * M + b) ^ (-a))
      (β * 1 * (x0 * M + b) ^ (-a) + β * x0 * (-a * (x0 * M + b) ^ (-a - 1) * M)) x0 :=
    ((hasStrictDerivAt_id x0).const_mul β).mul hpow
  have hev : eq420 a β M b =ᶠ[𝓝 x0] fun x : ℝ => β * x * (x * M + b) ^ (-a) := by
    have hc : ContinuousAt (fun x : ℝ => x * M + b) x0 := haff.hasStrictFDerivAt.continuousAt
    have hmem : Set.Ioo 0 1 ∈ 𝓝 (x0 * M + b) := by
      rw [hx0M]; exact Ioo_mem_nhds hy0 (rpow_one_div_lt_one ha hβ0 hβ1)
    filter_upwards [hc.preimage_mem_nhds hmem] with x hx
    have hx' : x * M < 1 - b := by have := hx.2; simp only at this; linarith
    unfold eq420
    simp only [hx', ↓reduceIte]
    rw [Real.rpow_neg hx.1.le, div_eq_mul_inv]
  refine (hF.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hya : y ^ a = β := rpow_one_div_rpow ha.ne' hβ0.le
  have h1 : y ^ (-a) = β⁻¹ := by rw [Real.rpow_neg hy0.le, hya]
  have h2 : y ^ (-a - 1) = β⁻¹ * y⁻¹ := by
    rw [Real.rpow_sub hy0, Real.rpow_one, h1, div_eq_mul_inv]
  have hxM : x0 * M = y - b := by linarith
  rw [hx0M, h1, h2, slopeSS]
  field_simp
  linear_combination (-(a * y)) * hxM

/-- Nosal and Rocheteau (2011), Ch 4, (4.22), p. 73: for `a > 0`, `0 < β`, `b < β^(1/a)`, the
slope at the steady state is `< 1`. -/
theorem slope_lt_one {β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hb : b < β ^ (1 / a)) :
    slopeSS a β b < 1 := by
  have hy0 : 0 < β ^ (1 / a) := Real.rpow_pos_of_pos hβ0 _
  have : 0 < a * (β ^ (1 / a) - b) / β ^ (1 / a) := div_pos (mul_pos ha (by linarith)) hy0
  rw [slopeSS]; linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.10): for `a > 1`, `β > 0`, the slope at the
steady state is negative iff `a b/(a − 1) < β^(1/a)`. -/
theorem slope_neg_iff {β : ℝ} (ha : 1 < a) (hβ0 : 0 < β) :
    slopeSS a β b < 0 ↔ a * b / (a - 1) < β ^ (1 / a) := by
  have hy0 : 0 < β ^ (1 / a) := Real.rpow_pos_of_pos hβ0 _
  have ha1 : 0 < a - 1 := by linarith
  rw [slopeSS, sub_neg, one_lt_div hy0, div_lt_iff₀ ha1]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 and Fig. 4.6 (T4.10): for `a > 0`, `β > 0`,
`b < β^(1/a)`, `|Γ'(φ^ss)| > 1` iff `a (β^(1/a) − b) > 2 β^(1/a)`. -/
theorem one_lt_abs_slope_iff {β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hb : b < β ^ (1 / a)) :
    1 < |slopeSS a β b| ↔ 2 * β ^ (1 / a) < a * (β ^ (1 / a) - b) := by
  have hy0 : 0 < β ^ (1 / a) := Real.rpow_pos_of_pos hβ0 _
  have hs := slope_lt_one ha hβ0 hb
  have he : slopeSS a β b < -1 ↔ 2 * β ^ (1 / a) < a * (β ^ (1 / a) - b) := by
    rw [slopeSS, show (1 : ℝ) - a * (β ^ (1 / a) - b) / β ^ (1 / a) < -1 ↔
      2 < a * (β ^ (1 / a) - b) / β ^ (1 / a) by constructor <;> intro h <;> linarith,
      lt_div_iff₀ hy0]
  rw [← he, lt_abs]
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · intro h; right; linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.10): for `a > 0`, `β > 0`, `b < β^(1/a)`,
`|Γ'(φ^ss)| < 1` iff `a (β^(1/a) − b) < 2 β^(1/a)`. -/
theorem abs_slope_lt_one_iff {β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hb : b < β ^ (1 / a)) :
    |slopeSS a β b| < 1 ↔ a * (β ^ (1 / a) - b) < 2 * β ^ (1 / a) := by
  have hy0 : 0 < β ^ (1 / a) := Real.rpow_pos_of_pos hβ0 _
  have hs := slope_lt_one ha hβ0 hb
  rw [abs_lt, slopeSS]
  constructor
  · rintro ⟨h, -⟩
    have : a * (β ^ (1 / a) - b) / β ^ (1 / a) < 2 := by linarith
    rwa [div_lt_iff₀ hy0] at this
  · intro h
    refine ⟨?_, by rw [← slopeSS]; exact hs⟩
    have : a * (β ^ (1 / a) - b) / β ^ (1 / a) < 2 := by rwa [div_lt_iff₀ hy0]
    linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73: as `b → 0`, `Γ'(φ^ss) → 1 − a` ("if `b` is close to
zero, then `∂φ_t/∂φ_{t+1} ≈ 1 − a`"), for `β > 0`. -/
theorem tendsto_slope {β : ℝ} (hβ0 : 0 < β) :
    Tendsto (fun b => slopeSS a β b) (𝓝 0) (𝓝 (1 - a)) := by
  have hy0 : β ^ (1 / a) ≠ 0 := (Real.rpow_pos_of_pos hβ0 _).ne'
  have hc : Continuous fun b : ℝ => slopeSS a β b := by
    unfold slopeSS; fun_prop (disch := exact hy0)
  have := hc.tendsto 0
  convert this using 2
  rw [slopeSS, sub_zero, mul_div_assoc, div_self hy0, mul_one]

/-- Nosal and Rocheteau (2011), Ch 4, p. 73: for `a > 2` and `b` close to `0`, `Γ'(φ^ss) < −1`
(the steady state is a "stable" spiral). -/
theorem eventually_slope_lt_neg_one {β : ℝ} (ha : 2 < a) (hβ0 : 0 < β) :
    ∀ᶠ b in 𝓝 0, slopeSS a β b < -1 :=
  (tendsto_slope (a := a) hβ0).eventually (gt_mem_nhds (by linarith))

/-- Nosal and Rocheteau (2011), Ch 4, p. 73: for `1 < a < 2` and `b` close to `0`,
`|Γ'(φ^ss)| < 1` (the steady state is an "unstable" spiral). -/
theorem eventually_abs_slope_lt_one {β : ℝ} (ha1 : 1 < a) (ha2 : a < 2) (hβ0 : 0 < β) :
    ∀ᶠ b in 𝓝 0, |slopeSS a β b| < 1 := by
  have h := tendsto_slope (a := a) hβ0
  filter_upwards [h.eventually (gt_mem_nhds (by linarith : 1 - a < 1)),
    h.eventually (lt_mem_nhds (by linarith : -1 < 1 - a))] with b h1 h2
  exact abs_lt.mpr ⟨h2, h1⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.10, "the phase line bends backwards"): for
`a > 0`, `0 < β < 1`, `M > 0`, `φ^ss > 0`, if `Γ'(φ^ss) < 0` then just above `φ^ss` the phase line
lies below `φ^ss`, so it is not monotone on `[0, ∞)`. -/
theorem not_monotoneOn {β M : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : 0 < M) (hneg : slopeSS a β b < 0) (hpos : 0 < phiss a β M b) :
    ¬ MonotoneOn (eq420 a β M b) (Set.Ici 0) := by
  intro hmono
  have h := hasDerivAt_iff_tendsto_slope.mp
    (hasStrictDerivAt_phiss (b := b) ha hβ0 hβ1 hM).hasDerivAt
  have h' : Tendsto (_root_.slope (eq420 a β M b) (phiss a β M b)) (𝓝[>] (phiss a β M b))
      (𝓝 (slopeSS a β b)) :=
    h.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt (Set.mem_Ioi.mp hx)))
  obtain ⟨x, hx, hs⟩ :=
    (eventually_mem_nhdsWithin.and (h'.eventually (gt_mem_nhds hneg))).exists
  rw [slope_def_field] at hs
  have hx' : phiss a β M b < x := hx
  have hle := hmono (Set.mem_Ici.mpr hpos.le) (Set.mem_Ici.mpr (hpos.le.trans hx'.le)) hx'.le
  have : 0 ≤ (eq420 a β M b x - eq420 a β M b (phiss a β M b)) / (x - phiss a β M b) :=
    div_nonneg (by linarith) (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 ("as `a` increases above one, the phase line bends
backward, and it becomes flatter at the steady state as `a` increases"): for `0 < b < β < 1`,
`a ↦ Γ'(φ^ss)` is strictly decreasing on `(1, ∞)`; where it is negative, `|Γ'(φ^ss)|` increases,
i.e. the plotted slope `1/Γ'(φ^ss)` in the `(φ_t, φ_{t+1})` plane flattens. -/
theorem slopeSS_strictAntiOn {β : ℝ} (hb : 0 < b) (hbβ : b < β) (hβ1 : β < 1) :
    StrictAntiOn (fun a => slopeSS a β b) (Set.Ioi 1) := by
  have hβ0 : 0 < β := hb.trans hbβ
  set g : ℝ → ℝ := fun a => 1 - a + a * b * β ^ (-a⁻¹) with hg
  have heq : Set.EqOn (fun a => slopeSS a β b) g (Set.Ioi 1) := by
    intro a (ha : 1 < a)
    have hy0 : 0 < β ^ a⁻¹ := Real.rpow_pos_of_pos hβ0 _
    simp only [hg, slopeSS]
    rw [Real.rpow_neg hβ0.le, one_div]
    field_simp
    ring
  have hderiv : ∀ a, 0 < a →
      HasDerivAt g (-1 + b * β ^ (-a⁻¹) * (1 + Real.log β / a)) a := by
    intro a ha
    have h1 : HasDerivAt (fun a : ℝ => -a⁻¹) (-(-(a ^ 2)⁻¹)) a :=
      (hasDerivAt_inv ha.ne').fun_neg
    have h2 := h1.const_rpow (a := β) hβ0
    have h3 := ((hasDerivAt_id' a).mul_const b).fun_mul h2
    have h4 := ((hasDerivAt_const a (1 : ℝ)).fun_sub (hasDerivAt_id' a)).fun_add h3
    refine h4.congr_deriv ?_
    field_simp
    ring
  have hlog : Real.log β < 0 := Real.log_neg hβ0 hβ1
  have hanti : StrictAntiOn g (Set.Ioi 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 1)
      (fun x (hx : 1 < x) => (hderiv x (by linarith)).continuousAt.continuousWithinAt)
      (fun x hx => ?_)
    rw [interior_Ioi] at hx
    have hx1 : 1 < x := hx
    rw [(hderiv x (by linarith)).deriv]
    have hE : 0 < β ^ (-x⁻¹) := Real.rpow_pos_of_pos hβ0 _
    have hy := le_rpow_one_div hx1.le hβ0 hβ1
    have hbE : b * β ^ (-x⁻¹) < 1 := by
      have key : b * β ^ (-x⁻¹) = b / β ^ (1 / x) := by
        rw [Real.rpow_neg hβ0.le, one_div, div_eq_mul_inv]
      rw [key, div_lt_one (Real.rpow_pos_of_pos hβ0 _)]
      linarith
    have ht : Real.log β / x < 0 := div_neg_of_neg_of_pos hlog (by linarith)
    have hbE0 : 0 < b * β ^ (-x⁻¹) := mul_pos hb hE
    rcases le_or_gt (1 + Real.log β / x) 0 with h | h
    · nlinarith
    · nlinarith
  exact hanti.congr heq.symm

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7: with `b = r = 0.1` (`β = 10/11`), the
steady state is positive for every `a ≥ 1`. -/
theorem fig47_phiss_pos (ha : 1 ≤ a) : (0.1 : ℝ) < (10 / 11 : ℝ) ^ (1 / a) := by
  have := le_rpow_one_div ha (by norm_num : (0 : ℝ) < 10 / 11) (by norm_num)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7 (top right, `a = 1.5`, `b = 0.1`,
`β = 10/11`): the phase line bends backward and `|Γ'(φ^ss)| < 1`. -/
theorem fig47_a15 :
    slopeSS 1.5 (10 / 11) 0.1 < 0 ∧ |slopeSS 1.5 (10 / 11) 0.1| < 1 := by
  have hy := le_rpow_one_div (a := 1.5) (by norm_num) (by norm_num : (0 : ℝ) < 10 / 11)
    (by norm_num)
  have hy1 := rpow_one_div_lt_one (a := 1.5) (by norm_num) (by norm_num : (0 : ℝ) < 10 / 11)
    (by norm_num)
  refine ⟨(slope_neg_iff (by norm_num) (by norm_num)).mpr ?_,
    (abs_slope_lt_one_iff (by norm_num) (by norm_num) ?_).mpr ?_⟩
  · norm_num at hy ⊢; linarith
  · norm_num at hy ⊢; linarith
  · norm_num at hy hy1 ⊢; linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7 (bottom left, `a = 2.2`, `b = 0.1`,
`β = 10/11`): the phase line bends backward and `|Γ'(φ^ss)| < 1` (locally unstable although
`a > 2`; `|Γ'| > 1` would need `β^(1/a) > a b/(a − 2) = 1.1`). -/
theorem fig47_a22 :
    slopeSS 2.2 (10 / 11) 0.1 < 0 ∧ |slopeSS 2.2 (10 / 11) 0.1| < 1 := by
  have hy := le_rpow_one_div (a := 2.2) (by norm_num) (by norm_num : (0 : ℝ) < 10 / 11)
    (by norm_num)
  have hy1 := rpow_one_div_lt_one (a := 2.2) (by norm_num) (by norm_num : (0 : ℝ) < 10 / 11)
    (by norm_num)
  refine ⟨(slope_neg_iff (by norm_num) (by norm_num)).mpr ?_,
    (abs_slope_lt_one_iff (by norm_num) (by norm_num) ?_).mpr ?_⟩
  · norm_num at hy ⊢; linarith
  · norm_num at hy ⊢; linarith
  · norm_num at hy hy1 ⊢; linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7 (bottom right, `a = 4`, `b = 0.1`,
`β = 10/11`): the phase line bends backward and `|Γ'(φ^ss)| > 1`. -/
theorem fig47_a4 :
    slopeSS 4 (10 / 11) 0.1 < 0 ∧ 1 < |slopeSS 4 (10 / 11) 0.1| := by
  have hy := le_rpow_one_div (a := 4) (by norm_num) (by norm_num : (0 : ℝ) < 10 / 11)
    (by norm_num)
  refine ⟨(slope_neg_iff (by norm_num) (by norm_num)).mpr ?_,
    (one_lt_abs_slope_iff (by norm_num) (by norm_num) ?_).mpr ?_⟩
  · norm_num at hy ⊢; linarith
  · norm_num at hy ⊢; linarith
  · norm_num at hy ⊢; linarith

end NosalRocheteau.MoneyInEquilibrium.Example420

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Local stability of the backward map `φ_t = Γ(φ_{t+1})`

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.2, p. 73, eq. (4.21) and Fig. 4.6 (T4.11);
part of the difference-equation toolkit C6 (`PhaseLine.IsPath`).

Let `Γ(x^ss) = x^ss` and let `Γ` have derivative `D` at `x^ss`.
* **`|D| > 1`: a continuum of equilibria converging to `x^ss`.** With a strict derivative,
  `Γ` has a local inverse `g` (`HasStrictDerivAt.localInverse`) with `|g'(x^ss)| = 1/|D| < 1`, so
  `g` is a contraction towards `x^ss` near it; for every `φ_0` within `δ` of `x^ss` the forward
  orbit `φ_{t+1} = g(φ_t)` solves `φ_t = Γ(φ_{t+1})`, stays within `δ` and converges to `x^ss`
  geometrically (`exists_path_tendsto`).
* **`|D| < 1`: paths leave.** There is `δ > 0` such that every path with `φ_0 ≠ x^ss` leaves the
  `δ`-neighbourhood of `x^ss` (`exists_leave`): `|φ_0 − x^ss| ≤ k^t |φ_t − x^ss|` with `k < 1`.
* **`D < 0`: fluctuations.** Near `x^ss`, `Γ(x) − x^ss` and `x − x^ss` have opposite signs
  (`eventually_sign_flip`), so a path near `x^ss` with `φ_0 ≠ x^ss` alternates around `x^ss`
  (`oscillates`): "along any one of these equilibrium paths the value of money fluctuates".

**Printed error (p. 73).** The solution of the linearised equation
`φ_{t+1} − φ^ss = (φ_t − φ^ss)/Γ'(φ^ss)` is printed
`φ_{t+1} = φ^ss + (1/Γ'(φ^ss))^t (φ_0 − φ^ss)`; it is
`φ_t = φ^ss + (1/Γ'(φ^ss))^t (φ_0 − φ^ss)` (`linear_path_eq`); the printed formula fails at
`t = 0` for `Γ(x) = 2x` (`printed_linear_solution_false`). The stability conclusions are
unaffected.

**Example (4.20)** (`σ = 1`, `c = q`, `a > 1`): if `a (β^(1/a) − b) > 2 β^(1/a)`, every `φ_0`
near `φ^ss` starts an equilibrium that converges to `φ^ss` while fluctuating around it
(`eq420_stable`), e.g. in Fig. 4.7 with `a = 4`, `b = r = 0.1` (`fig47_a4_stable`); if
`a (β^(1/a) − b) < 2 β^(1/a)`, all paths starting near but not at `φ^ss` leave a neighbourhood
of it (`eq420_unstable`), e.g. `a = 2.2` and `a = 1.5` in Fig. 4.7 (`fig47_a22_unstable`,
`fig47_a15_unstable`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.LocalStability

open Filter Topology NosalRocheteau.MoneyInEquilibrium.PhaseLine
open NosalRocheteau.MoneyInEquilibrium.Example420

variable {Γ : ℝ → ℝ} {D xss : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, (4.21), p. 73: the first-order Taylor approximation, as a
little-o bound: `|Γ(y) − Γ(x) − D (y − x)| ≤ ε |y − x|` for `y` near `x`. -/
theorem eventually_taylor (hD : HasDerivAt Γ D xss) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 xss, |Γ y - Γ xss - D * (y - xss)| ≤ ε * |y - xss| := by
  filter_upwards [hD.isLittleO.def hε] with y hy
  simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using hy

/-- Nosal and Rocheteau (2011), Ch 4, (4.21), p. 73: if `Γ(x^ss) = x^ss` and `|Γ'(x^ss)| < k`,
then `|Γ(y) − x^ss| ≤ k |y − x^ss|` near `x^ss`. -/
theorem eventually_abs_le (hD : HasDerivAt Γ D xss) (hss : Γ xss = xss) {k : ℝ} (hk : |D| < k) :
    ∀ᶠ y in 𝓝 xss, |Γ y - xss| ≤ k * |y - xss| := by
  filter_upwards [eventually_taylor hD (sub_pos.mpr hk)] with y hy
  rw [hss] at hy
  have h1 : |D * (y - xss)| = |D| * |y - xss| := abs_mul _ _
  calc |Γ y - xss| = |(Γ y - xss - D * (y - xss)) + D * (y - xss)| := by ring_nf
    _ ≤ |Γ y - xss - D * (y - xss)| + |D * (y - xss)| := abs_add_le _ _
    _ ≤ (k - |D|) * |y - xss| + |D| * |y - xss| := by rw [h1]; linarith
    _ = k * |y - xss| := by ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 and Fig. 4.6 (T4.11): if `Γ(x^ss) = x^ss` and `Γ`
has a strict derivative `D` with `|D| > 1` at `x^ss`, there is `δ > 0` such that every `φ_0`
within `δ` of `x^ss` starts a path of `φ_t = Γ(φ_{t+1})` that never gets farther from `x^ss`
than `φ_0` and converges to it: a continuum of equilibria converging to the steady state. -/
theorem exists_path_tendsto (hD : HasStrictDerivAt Γ D xss) (hss : Γ xss = xss) (h1 : 1 < |D|) :
    ∃ δ > 0, ∀ y, |y - xss| < δ → ∃ φ : ℕ → ℝ, φ 0 = y ∧ IsPath Γ φ ∧
      (∀ t, |φ t - xss| ≤ |y - xss|) ∧ Tendsto φ atTop (𝓝 xss) := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at h1; linarith
  set g := hD.localInverse Γ D xss hD0 with hgdef
  have hg : HasStrictDerivAt g D⁻¹ xss := by
    have := hD.to_localInverse hD0
    rwa [hss] at this
  have hright : ∀ᶠ y in 𝓝 xss, Γ (g y) = y := by
    have := hD.eventually_right_inverse hD0
    rwa [hss] at this
  have hgss : g xss = xss := by
    have := (hD.eventually_left_inverse hD0).self_of_nhds
    rwa [hss] at this
  have hDinv : |D⁻¹| < 1 := by
    rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h1
  set k := (|D⁻¹| + 1) / 2 with hk
  have hk1 : k < 1 := by rw [hk]; linarith
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hkD : |D⁻¹| < k := by rw [hk]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hright.and (eventually_abs_le hg.hasDerivAt hgss hkD))
  refine ⟨δ, hδ, fun y hy => ?_⟩
  set φ : ℕ → ℝ := fun n => g^[n] y with hφ
  have hbound : ∀ n, |φ n - xss| ≤ k ^ n * |y - xss| := by
    intro n
    induction n with
    | zero => simp [hφ]
    | succ n ih =>
      have hin : |φ n - xss| < δ := by
        have : k ^ n * |y - xss| ≤ |y - xss| :=
          mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hk0 hk1.le)
        linarith
      have hstep := (hball (by rwa [Real.dist_eq])).2
      have heq : φ (n + 1) = g (φ n) := by
        simp only [hφ]; rw [Function.iterate_succ_apply']
      rw [heq]
      calc |g (φ n) - xss| ≤ k * |φ n - xss| := hstep
        _ ≤ k * (k ^ n * |y - xss|) := mul_le_mul_of_nonneg_left ih hk0
        _ = k ^ (n + 1) * |y - xss| := by ring
  have hle : ∀ n, |φ n - xss| ≤ |y - xss| := fun n =>
    (hbound n).trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hk0 hk1.le))
  refine ⟨φ, rfl, fun t => ?_, hle, ?_⟩
  · have heq : φ (t + 1) = g (φ t) := by
      simp only [hφ]; rw [Function.iterate_succ_apply']
    rw [heq, (hball (by rw [Real.dist_eq]; exact (hle t).trans_lt hy)).1]
  · have hpow : Tendsto (fun n : ℕ => k ^ n * |y - xss|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const |y - xss|
    have h0 : Tendsto (fun n => φ n - xss) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hbound n) hpow
    simpa using h0.add_const xss

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.11): if `Γ(x^ss) = x^ss` and `Γ` has a
derivative `D` with `|D| < 1` at `x^ss`, there is `δ > 0` such that every path of
`φ_t = Γ(φ_{t+1})` with `φ_0 ≠ x^ss` leaves the `δ`-neighbourhood of `x^ss`. -/
theorem exists_leave (hD : HasDerivAt Γ D xss) (hss : Γ xss = xss) (h1 : |D| < 1) :
    ∃ δ > 0, ∀ φ : ℕ → ℝ, IsPath Γ φ → φ 0 ≠ xss → ∃ t, δ ≤ |φ t - xss| := by
  set k := (|D| + 1) / 2 with hk
  have hk1 : k < 1 := by rw [hk]; linarith
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hkD : |D| < k := by rw [hk]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_abs_le hD hss hkD)
  refine ⟨δ, hδ, fun φ hp hφ0 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hgrow : ∀ n, |φ 0 - xss| ≤ k ^ n * |φ n - xss| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : |φ n - xss| ≤ k * |φ (n + 1) - xss| := by
        rw [hp n]; exact hball (by rw [Real.dist_eq]; exact hcon (n + 1))
      calc |φ 0 - xss| ≤ k ^ n * |φ n - xss| := ih
        _ ≤ k ^ n * (k * |φ (n + 1) - xss|) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg hk0 n)
        _ = k ^ (n + 1) * |φ (n + 1) - xss| := by ring
  have hpos : 0 < |φ 0 - xss| := abs_pos.mpr (sub_ne_zero.mpr hφ0)
  have hpow : Tendsto (fun n : ℕ => k ^ n * δ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const δ
  obtain ⟨n, hn⟩ := (hpow.eventually (gt_mem_nhds hpos)).exists
  have := hgrow n
  have := mul_le_mul_of_nonneg_left (hcon n).le (pow_nonneg hk0 n)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.11): if `Γ(x^ss) = x^ss` and `Γ'(x^ss) = D < 0`,
then near `x^ss`, `Γ(x) − x^ss` and `x − x^ss` have opposite signs. -/
theorem eventually_sign_flip (hD : HasDerivAt Γ D xss) (hss : Γ xss = xss) (hneg : D < 0) :
    ∃ δ > 0, ∀ x, |x - xss| < δ → x ≠ xss → (Γ x - xss) * (x - xss) < 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_taylor hD (by linarith : 0 < -D / 2))
  refine ⟨δ, hδ, fun x hx hne => ?_⟩
  have h := hball (by rw [Real.dist_eq]; exact hx)
  rw [hss] at h
  have hsq : 0 < (x - xss) ^ 2 := by positivity
  have habs : |(Γ x - xss - D * (x - xss)) * (x - xss)| ≤ -D / 2 * (x - xss) ^ 2 := by
    rw [abs_mul, show (x - xss) ^ 2 = |x - xss| * |x - xss| by rw [← sq_abs, sq]]
    have := mul_le_mul_of_nonneg_right h (abs_nonneg (x - xss))
    linarith
  have := (abs_le.mp habs).2
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.11): a path whose next value equals the steady
state was already at the steady state; hence a path with `φ_0 ≠ x^ss` never reaches it. -/
theorem ne_xss_of_ne {φ : ℕ → ℝ} (hss : Γ xss = xss) (hp : IsPath Γ φ) (hφ0 : φ 0 ≠ xss)
    (t : ℕ) : φ t ≠ xss := by
  induction t with
  | zero => exact hφ0
  | succ n ih =>
    intro h
    exact ih (by rw [hp n, h, hss])

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.11): if `Γ'(x^ss) < 0`, a path that stays close
to `x^ss` with `φ_0 ≠ x^ss` alternates around `x^ss`: the value of money fluctuates. -/
theorem oscillates (hD : HasDerivAt Γ D xss) (hss : Γ xss = xss) (hneg : D < 0) :
    ∃ δ > 0, ∀ φ : ℕ → ℝ, IsPath Γ φ → φ 0 ≠ xss → (∀ t, |φ t - xss| < δ) →
      ∀ t, (φ t - xss) * (φ (t + 1) - xss) < 0 := by
  obtain ⟨δ, hδ, h⟩ := eventually_sign_flip hD hss hneg
  refine ⟨δ, hδ, fun φ hp hφ0 hin t => ?_⟩
  have := h (φ (t + 1)) (hin (t + 1)) (ne_xss_of_ne hss hp hφ0 (t + 1))
  rwa [← hp t] at this

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (corrected solution of the linearised equation):
if `Γ(x) = x^ss + D (x − x^ss)` with `D ≠ 0`, every path satisfies
`φ_t = x^ss + (1/D)^t (φ_0 − x^ss)`. -/
theorem linear_path_eq {φ : ℕ → ℝ} (hD : D ≠ 0)
    (hp : IsPath (fun x => xss + D * (x - xss)) φ) (t : ℕ) :
    φ t = xss + (1 / D) ^ t * (φ 0 - xss) := by
  induction t with
  | zero => simp
  | succ n ih =>
    have h := hp n
    simp only at h
    have : φ (n + 1) - xss = (φ n - xss) / D := by
      field_simp; linarith
    rw [pow_succ]
    calc φ (n + 1) = xss + (φ n - xss) / D := by linarith
      _ = xss + (1 / D) ^ n * (1 / D) * (φ 0 - xss) := by rw [ih]; field_simp; ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (printed error): the printed solution
`φ_{t+1} = φ^ss + (1/Γ'(φ^ss))^t (φ_0 − φ^ss)` of the linearised equation is false: for
`Γ(x) = 2x` (`φ^ss = 0`, `Γ' = 2`) the path `φ_t = (1/2)^t` has `φ_1 = 1/2`, while the printed
formula gives `φ_1 = (1/2)^0 φ_0 = 1`. -/
theorem printed_linear_solution_false :
    IsPath (fun x => 0 + 2 * (x - 0)) (fun t => (1 / 2 : ℝ) ^ t) ∧
      ¬ ∀ t : ℕ, (1 / 2 : ℝ) ^ (t + 1) = 0 + (1 / 2) ^ t * ((1 / 2 : ℝ) ^ 0 - 0) := by
  refine ⟨fun t => by simp only; rw [pow_succ]; ring, fun h => ?_⟩
  have := h 0
  norm_num at this

variable {a b β M : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 and Fig. 4.6 (T4.11 for (4.20)): for `a > 1`,
`0 < β < 1`, `M > 0`, `0 < b < β^(1/a)` and `a (β^(1/a) − b) > 2 β^(1/a)`, there is `δ > 0`
such that every `φ_0` within `δ` of `φ^ss` starts an equilibrium (a nonnegative solution of
(4.20)) that converges to `φ^ss` and fluctuates around it when `φ_0 ≠ φ^ss`. -/
theorem eq420_stable (ha : 1 < a) (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M)
    (hb : b < β ^ (1 / a)) (h2 : 2 * β ^ (1 / a) < a * (β ^ (1 / a) - b)) :
    ∃ δ > 0, ∀ y, |y - phiss a β M b| < δ → ∃ φ : ℕ → ℝ, φ 0 = y ∧ (∀ t, 0 ≤ φ t) ∧
      IsPath (eq420 a β M b) φ ∧ Tendsto φ atTop (𝓝 (phiss a β M b)) ∧
      (y ≠ phiss a β M b →
        ∀ t, (φ t - phiss a β M b) * (φ (t + 1) - phiss a β M b) < 0) := by
  have ha0 : 0 < a := by linarith
  have hD := hasStrictDerivAt_phiss (b := b) ha0 hβ0 hβ1 hM
  have hss := eq420_phiss (b := b) ha0 hβ0 hβ1 hM
  have hpos : 0 < phiss a β M b := (phiss_pos_iff hM).mpr hb
  have habs := (one_lt_abs_slope_iff ha0 hβ0 hb).mpr h2
  have hneg : slopeSS a β b < 0 := by
    have := slope_lt_one ha0 hβ0 hb
    rcases lt_abs.mp habs with h | h <;> linarith
  obtain ⟨δ1, hδ1, hpath⟩ := exists_path_tendsto hD hss habs
  obtain ⟨δ2, hδ2, hosc⟩ := oscillates hD.hasDerivAt hss hneg
  refine ⟨min δ1 (min δ2 (phiss a β M b)), lt_min hδ1 (lt_min hδ2 hpos), fun y hy => ?_⟩
  have hy1 : |y - phiss a β M b| < δ1 := hy.trans_le (min_le_left _ _)
  obtain ⟨φ, h0, hp, hin, htend⟩ := hpath y hy1
  have hle : ∀ t, |φ t - phiss a β M b| < min δ1 (min δ2 (phiss a β M b)) :=
    fun t => (hin t).trans_lt hy
  refine ⟨φ, h0, fun t => ?_, hp, htend, fun hne => ?_⟩
  · have := (abs_lt.mp ((hle t).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).1
    linarith
  · exact hosc φ hp (by rw [h0]; exact hne)
      (fun t => (hle t).trans_le ((min_le_right _ _).trans (min_le_left _ _)))

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.11 for (4.20)): for `a > 0`, `0 < β < 1`,
`M > 0`, `b < β^(1/a)` and `a (β^(1/a) − b) < 2 β^(1/a)`, there is `δ > 0` such that every
solution of (4.20) with `φ_0 ≠ φ^ss` leaves the `δ`-neighbourhood of `φ^ss`. -/
theorem eq420_unstable (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M)
    (hb : b < β ^ (1 / a)) (h2 : a * (β ^ (1 / a) - b) < 2 * β ^ (1 / a)) :
    ∃ δ > 0, ∀ φ : ℕ → ℝ, IsPath (eq420 a β M b) φ → φ 0 ≠ phiss a β M b →
      ∃ t, δ ≤ |φ t - phiss a β M b| :=
  exists_leave (hasStrictDerivAt_phiss ha hβ0 hβ1 hM).hasDerivAt (eq420_phiss ha hβ0 hβ1 hM)
    ((abs_slope_lt_one_iff ha hβ0 hb).mpr h2)

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7 (bottom right, `a = 4`, `b = r = 0.1`,
`β = 10/11`, `M = 1`): a continuum of equilibria converges to `φ^ss`, fluctuating around it. -/
theorem fig47_a4_stable :
    ∃ δ > 0, ∀ y, |y - phiss 4 (10 / 11) 1 0.1| < δ → ∃ φ : ℕ → ℝ, φ 0 = y ∧ (∀ t, 0 ≤ φ t) ∧
      IsPath (eq420 4 (10 / 11) 1 0.1) φ ∧ Tendsto φ atTop (𝓝 (phiss 4 (10 / 11) 1 0.1)) ∧
      (y ≠ phiss 4 (10 / 11) 1 0.1 →
        ∀ t, (φ t - phiss 4 (10 / 11) 1 0.1) * (φ (t + 1) - phiss 4 (10 / 11) 1 0.1) < 0) := by
  have hpos := fig47_phiss_pos (a := 4) (by norm_num)
  have habs := fig47_a4.2
  refine eq420_stable (by norm_num) (by norm_num) (by norm_num) one_pos hpos
    ((one_lt_abs_slope_iff (by norm_num) (by norm_num) hpos).mp habs)

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7 (bottom left, `a = 2.2`, `b = r = 0.1`,
`β = 10/11`, `M = 1`): every path starting near but not at `φ^ss` leaves a neighbourhood of it. -/
theorem fig47_a22_unstable :
    ∃ δ > 0, ∀ φ : ℕ → ℝ, IsPath (eq420 2.2 (10 / 11) 1 0.1) φ →
      φ 0 ≠ phiss 2.2 (10 / 11) 1 0.1 → ∃ t, δ ≤ |φ t - phiss 2.2 (10 / 11) 1 0.1| := by
  have hpos := fig47_phiss_pos (a := 2.2) (by norm_num)
  exact eq420_unstable (by norm_num) (by norm_num) (by norm_num) one_pos hpos
    ((abs_slope_lt_one_iff (by norm_num) (by norm_num) hpos).mp fig47_a22.2)

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7 (top right, `a = 1.5`, `b = r = 0.1`,
`β = 10/11`, `M = 1`): every path starting near but not at `φ^ss` leaves a neighbourhood of it. -/
theorem fig47_a15_unstable :
    ∃ δ > 0, ∀ φ : ℕ → ℝ, IsPath (eq420 1.5 (10 / 11) 1 0.1) φ →
      φ 0 ≠ phiss 1.5 (10 / 11) 1 0.1 → ∃ t, δ ≤ |φ t - phiss 1.5 (10 / 11) 1 0.1| := by
  have hpos := fig47_phiss_pos (a := 1.5) (by norm_num)
  exact eq420_unstable (by norm_num) (by norm_num) (by norm_num) one_pos hpos
    ((abs_slope_lt_one_iff (by norm_num) (by norm_num) hpos).mp fig47_a15.2)

end NosalRocheteau.MoneyInEquilibrium.LocalStability

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Two-period cycles of the backward map and the 2-cycle of example (4.20)

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.2, p. 74, Fig. 4.7 (bottom right) (T4.12).

**Toolkit.** A two-period cycle of `φ_t = Γ(φ_{t+1})` is a pair `(φ_L, φ_H)` with
`Γ(φ_H) = φ_L` and `Γ(φ_L) = φ_H` (`IsTwoCycle`): the intersection of the phase line with its
mirror image; the alternating sequence `φ_L, φ_H, φ_L, …` then solves the difference equation
(`isPath_alternating`).

**Example (4.20)** (`σ = 1`, `c = q`; `Example420.eq420`). Let `φ_L = (β^(2/a) − b)/M` and
`φ_H = φ_L/β` (`phiL`, `phiH`). If `φ_L > 0` and `φ_H M ≥ 1 − b > φ_L M`, then `(φ_L, φ_H)` is a
two-cycle (`eq420_twoCycle`): in the high state the phase line is linear, `Γ(φ_H) = β φ_H = φ_L`,
and `(φ_L M + b)^a = β²` gives `Γ(φ_L) = φ_L/β = φ_H`. It is the only two-cycle with
`H M ≥ 1 − b > L M` (`eq_of_twoCycle`). DM output is `q_L = φ_L M` and `q_H = q* = 1 − b`
(`qL_eq`, `qH_eq`), and buyers carry more than they need for `q*` in the high state when
`φ_H M > 1 − b`. Money held from the low state into the high state earns gross return
`φ_H/φ_L = 1 + r` (`phiH_div_phiL`).

**The book's instance** (`b = r = 0.1`, so `β = 10/11`, `a = 4`, `M = 1`): `φ_L = √(10/11) − 0.1`
and `φ_H = 1.1 φ_L` form a two-cycle (`fig47_twoCycle`), with
`0.8534 < φ_L < 0.8535` (`fig47_phiL_bounds`, book "`φ_L ≈ 0.85`", correct) and
`0.9387 < φ_H < 0.9389` (`fig47_phiH_bounds`). **Printed error (p. 74):** the book's
"`φ_H ≈ 0.95`" is wrong: `φ_H < 0.945`, so `φ_H ≈ 0.94` (`fig47_phiH_ne`). The quantities
`q_L ≈ 0.85` and `q_H = q* = 0.9` are correct.
-/

namespace NosalRocheteau.MoneyInEquilibrium.Cycles

open Filter Topology NosalRocheteau.Environment NosalRocheteau.MoneyInEquilibrium.PhaseLine
open NosalRocheteau.MoneyInEquilibrium.Example420

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: `(φ_L, φ_H)` is a two-period cycle of
`φ_t = Γ(φ_{t+1})`: `Γ(φ_H) = φ_L` and `Γ(φ_L) = φ_H`. -/
def IsTwoCycle (Γ : ℝ → ℝ) (φL φH : ℝ) : Prop := Γ φH = φL ∧ Γ φL = φH

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: the value of money alternating between `φ_L`
(even periods) and `φ_H` (odd periods). -/
noncomputable def alternating (φL φH : ℝ) (t : ℕ) : ℝ := if Even t then φL else φH

/-- Nosal and Rocheteau (2011), Ch 4, p. 74 (T4.12): a two-cycle gives a solution of
`φ_t = Γ(φ_{t+1})` alternating between `φ_L` and `φ_H`. -/
theorem isPath_alternating {Γ : ℝ → ℝ} {φL φH : ℝ} (h : IsTwoCycle Γ φL φH) :
    IsPath Γ (alternating φL φH) := by
  intro t
  unfold alternating
  rcases Nat.even_or_odd t with he | ho
  · have : ¬ Even (t + 1) := Nat.not_even_iff_odd.mpr he.add_one
    simp only [he, this, ↓reduceIte, h.1]
  · have he1 : Even (t + 1) := ho.add_one
    have : ¬ Even t := Nat.not_even_iff_odd.mpr ho
    simp only [he1, this, ↓reduceIte, h.2]

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: the low value of money of the two-cycle of (4.20),
`φ_L = (β^(2/a) − b)/M`. -/
noncomputable def phiL (a β M b : ℝ) : ℝ := (β ^ (2 / a) - b) / M

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: the high value of money, `φ_H = φ_L/β`. -/
noncomputable def phiH (a β M b : ℝ) : ℝ := phiL a β M b / β

variable {a b β M : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: `φ_L M + b = β^(2/a)`. -/
theorem phiL_mul_add (hM : 0 < M) : phiL a β M b * M + b = β ^ (2 / a) := by
  rw [phiL, div_mul_cancel₀ _ hM.ne']; ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: money held from the low into the high state earns
the gross return `φ_H/φ_L = 1/β = 1 + r`. -/
theorem phiH_div_phiL (hβ : 0 < β) (hL : 0 < phiL a β M b) :
    phiH a β M b / phiL a β M b = 1 + Env.rate β := by
  rw [phiH, Env.rate]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 74 (T4.12): for `a > 0`, `β > 0`, `M > 0`, if
`φ_L > 0` and `φ_H M ≥ 1 − b > φ_L M`, then `(φ_L, φ_H)` is a two-cycle of (4.20). -/
theorem eq420_twoCycle (ha : 0 < a) (hβ : 0 < β) (hM : 0 < M) (hL : 0 < phiL a β M b)
    (hHM : 1 - b ≤ phiH a β M b * M) (hLM : phiL a β M b * M < 1 - b) :
    IsTwoCycle (eq420 a β M b) (phiL a β M b) (phiH a β M b) := by
  have hH : ¬ phiH a β M b * M < 1 - b := not_lt.mpr hHM
  constructor
  · unfold eq420
    simp only [hH, ↓reduceIte]
    rw [phiH]
    field_simp
  · unfold eq420
    simp only [hLM, ↓reduceIte]
    rw [phiL_mul_add hM, ← Real.rpow_mul hβ.le, div_mul_cancel₀ _ ha.ne', phiH]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 74 (T4.12, uniqueness): for `a > 0`, `0 < β < 1`,
`M > 0`, every two-cycle `(L, H)` of (4.20) with `L > 0` and `H M ≥ 1 − b > L M` is
`(φ_L, φ_H)`. -/
theorem eq_of_twoCycle (ha : 0 < a) (hβ : 0 < β) (hM : 0 < M) {L H : ℝ} (hL : 0 < L)
    (hHM : 1 - b ≤ H * M) (hLM : L * M < 1 - b) (hb : 0 ≤ b)
    (h : IsTwoCycle (eq420 a β M b) L H) : L = phiL a β M b ∧ H = phiH a β M b := by
  obtain ⟨h1, h2⟩ := h
  unfold eq420 at h1 h2
  simp only [not_lt.mpr hHM, ↓reduceIte] at h1
  simp only [hLM, ↓reduceIte] at h2
  have hy : 0 < L * M + b := by have := mul_pos hL hM; linarith
  have hpow : (L * M + b) ^ a = β ^ 2 := by
    have hp0 := Real.rpow_pos_of_pos hy a
    rw [div_eq_iff hp0.ne'] at h2
    have e : L * (L * M + b) ^ a = L * β ^ 2 := by
      calc L * (L * M + b) ^ a = β * (H * (L * M + b) ^ a) := by rw [← h1]; ring
        _ = L * β ^ 2 := by rw [← h2]; ring
    exact mul_left_cancel₀ hL.ne' e
  have hLb : L * M + b = β ^ (2 / a) := by
    have e1 : L * M + b = ((L * M + b) ^ a) ^ (1 / a) := by
      rw [← Real.rpow_mul hy.le, mul_one_div_cancel ha.ne', Real.rpow_one]
    rw [e1, hpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    congr 1
    push_cast
    ring
  have hL' : L = phiL a β M b := by
    rw [phiL, ← hLb]; field_simp; ring
  refine ⟨hL', ?_⟩
  rw [phiH, ← hL', ← h1]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: DM output in the low state is `q_L = φ_L M` when
`φ_L M < q* = 1 − b`. -/
theorem qL_eq (hLM : phiL a β M b * M < 1 - b) :
    min (phiL a β M b * M) (1 - b) = phiL a β M b * M := min_eq_left hLM.le

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: DM output in the high state is `q_H = q* = 1 − b`
when `φ_H M ≥ 1 − b`. -/
theorem qH_eq (hHM : 1 - b ≤ phiH a β M b * M) : min (phiH a β M b * M) (1 - b) = 1 - b :=
  min_eq_right hHM

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: `0.9534 < √(10/11) < 0.9535`. -/
theorem sqrt_bounds : (0.9534 : ℝ) < Real.sqrt (10 / 11) ∧ Real.sqrt (10 / 11) < 0.9535 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: for `a = 4`, `β = 10/11`, `M = 1`, `b = 0.1`,
`φ_L = √(10/11) − 0.1`. -/
theorem fig47_phiL : phiL 4 (10 / 11) 1 0.1 = Real.sqrt (10 / 11) - 0.1 := by
  rw [phiL, div_one, Real.sqrt_eq_rpow]
  norm_num

/-- Nosal and Rocheteau (2011), Ch 4, p. 74, Fig. 4.7: `0.8534 < φ_L < 0.8535` (book:
`φ_L ≈ 0.85`). -/
theorem fig47_phiL_bounds :
    (0.8534 : ℝ) < phiL 4 (10 / 11) 1 0.1 ∧ phiL 4 (10 / 11) 1 0.1 < 0.8535 := by
  rw [fig47_phiL]
  obtain ⟨h1, h2⟩ := sqrt_bounds
  constructor <;> linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 74, Fig. 4.7: `0.9387 < φ_H < 0.9389`. -/
theorem fig47_phiH_bounds :
    (0.9387 : ℝ) < phiH 4 (10 / 11) 1 0.1 ∧ phiH 4 (10 / 11) 1 0.1 < 0.9389 := by
  rw [phiH, fig47_phiL]
  obtain ⟨h1, h2⟩ := sqrt_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 10 / 11)]; linarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 10 / 11)]; linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 74 (printed error): the book reports `φ_H ≈ 0.95`, but
`φ_H < 0.945`: to two decimals `φ_H ≈ 0.94`. -/
theorem fig47_phiH_ne : phiH 4 (10 / 11) 1 0.1 < 0.945 := by
  linarith [fig47_phiH_bounds.2]

/-- Nosal and Rocheteau (2011), Ch 4, p. 74, Fig. 4.7 (T4.12): for `b = r = 0.1`, `a = 4`,
`σ = M = 1`, `(φ_L, φ_H)` is a two-cycle of (4.20), with `φ_H M > 1 − b > φ_L M`, and output
alternates between `q_L = φ_L ∈ (0.8534, 0.8535)` and `q_H = q* = 0.9`. -/
theorem fig47_twoCycle :
    IsTwoCycle (eq420 4 (10 / 11) 1 0.1) (phiL 4 (10 / 11) 1 0.1) (phiH 4 (10 / 11) 1 0.1) ∧
      1 - 0.1 < phiH 4 (10 / 11) 1 0.1 * 1 ∧ phiL 4 (10 / 11) 1 0.1 * 1 < 1 - 0.1 ∧
      min (phiH 4 (10 / 11) 1 0.1 * 1) (1 - 0.1) = (0.9 : ℝ) := by
  obtain ⟨hL1, hL2⟩ := fig47_phiL_bounds
  obtain ⟨hH1, -⟩ := fig47_phiH_bounds
  have hHM : (1 : ℝ) - 0.1 < phiH 4 (10 / 11) 1 0.1 * 1 := by norm_num; linarith
  have hLM : phiL 4 (10 / 11) 1 0.1 * 1 < 1 - 0.1 := by norm_num; linarith
  refine ⟨eq420_twoCycle (by norm_num) (by norm_num) one_pos (by linarith) hHM.le hLM, hHM, hLM,
    ?_⟩
  rw [qH_eq hHM.le]; norm_num

end NosalRocheteau.MoneyInEquilibrium.Cycles

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The bargaining set with a liquidity constraint

Nosal and Rocheteau (2011), Chapter 4, Section 4.2.1 "Bargaining Set", pp. 77–79, eq. (4.25)
and Fig. 4.8.

A buyer holding money meets a seller holding none. An agreement is `(q, d)` with `q ≥ 0` and
`d ∈ [0, τ]`; with linear CM values the payoffs are `u^b = u(q) − φ d + u^b_0` and
`u^s = φ d − c(q) + u^s_0`. The bargaining set `S(τ)` (`bargainingSet`) collects these payoff
pairs.

**Pareto frontier (4.25).** For a required seller surplus `s = u^s − u^s_0 ≥ 0` and the real
spending limit `t = φ τ`, the Pareto program `max u(q) − φ d` subject to `φ d − c(q) ≥ s`,
`0 ≤ d ≤ τ`, `q ≥ 0` has value `frontierB t s`:
* if `t ≥ c(q*) + s`: the unique solution is `q = q*`, `φ d = c(q*) + s`, value
  `u(q*) − c(q*) − s` (`pareto_sat`);
* if `s ≤ t < c(q*) + s`: the unique solution is `q = c⁻¹(t − s)`, `d = τ`, value
  `u(c⁻¹(t − s)) − t` (`pareto_unsat`).
Both cases are `frontierB t s = S_TIOLI(t − s) − s` (`frontierB_eq_tS`), where `S_TIOLI` is the
take-it-or-leave-it surplus `TakeItOrLeaveIt.tS`. The book writes the frontier as `u^s` in terms
of `u^b`: on the second branch `u^s − u^s_0 = t − c(q)` with `u(q) = u^b − u^b_0 + t`, i.e.
`t − c(u⁻¹(u^b − u^b_0 + t))` (`frontier_eq_425`).

**Shape.** The frontier is linear (slope `−1`) where `q = q*` (`frontierB_of_sat`), strictly
concave where `q < q*` (`frontierB_strictConcaveOn`), concave and strictly decreasing overall
(`frontierB_concaveOn`, `frontierB_strictAntiOn`). The book states the curvature as
`d²u^s/(du^b)² = 0` resp. `< 0`; we state it for the buyer's frontier value as a function of the
seller's surplus (the graph of a strictly decreasing function is the same curve; concavity of a
strictly decreasing function and of its inverse are equivalent). With a spending limit
`φ τ < c(q*)`, every individually rational point of `S(τ)` has a match surplus below
`Δ* = u(q*) − c(q*)` (`surplus_lt_of_lt`).

**Monotonicity.** `S(τ₁) ⊆ S(τ₂)` for `τ₁ ≤ τ₂`, strictly for `τ₁ < τ₂` (`bargainingSet_mono`,
`bargainingSet_ssubset`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.BargainingSet

open NosalRocheteau.Environment.Prefs NosalRocheteau.MoneyInEquilibrium.Protocol
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.1, p. 77: the bargaining set `S(τ)` of payoff
pairs `(u(q) − φ d + u^b_0, φ d − c(q) + u^s_0)` with `q ≥ 0` and `d ∈ [0, τ]`. -/
def bargainingSet (φ τ ub0 us0 : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ q d, 0 ≤ q ∧ 0 ≤ d ∧ d ≤ τ ∧ p = (P.u q - φ * d + ub0, φ * d - P.c q + us0)}

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.1, p. 77: the constraints of the Pareto
program: `q ≥ 0`, `d ∈ [0, τ]` and seller surplus `φ d − c(q) ≥ s`. -/
def ParetoFeasible (φ τ s q d : ℝ) : Prop := 0 ≤ q ∧ 0 ≤ d ∧ d ≤ τ ∧ s ≤ φ * d - P.c q

open Classical in
/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78: the buyer's surplus on the Pareto frontier
for real spending limit `t = φ τ` and seller surplus `s`. -/
noncomputable def frontierB (t s : ℝ) : ℝ :=
  if P.c P.qstar + s ≤ t then P.surplus P.qstar - s else P.u (P.cinv (t - s)) - t

variable {P}

/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78: on the satiated region `t ≥ c(q*) + s` the
frontier is linear, `u^b − u^b_0 = u(q*) − c(q*) − s`. -/
theorem frontierB_of_sat {t s : ℝ} (h : P.c P.qstar + s ≤ t) :
    frontierB P t s = P.surplus P.qstar - s := by
  simp only [frontierB, h, ↓reduceIte]

/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78: off the satiated region the frontier is
`u(c⁻¹(t − s)) − t`. -/
theorem frontierB_of_unsat {t s : ℝ} (h : t < P.c P.qstar + s) :
    frontierB P t s = P.u (P.cinv (t - s)) - t := by
  simp only [frontierB, not_le.mpr h, ↓reduceIte]

/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78, and (4.12), p. 66: for `s ≤ t` the frontier
is the take-it-or-leave-it surplus of the spendable balance `t − s`, net of `s`. -/
theorem frontierB_eq_tS {t s : ℝ} (hs : s ≤ t) : frontierB P t s = tS P (t - s) - s := by
  by_cases h : P.c P.qstar + s ≤ t
  · rw [frontierB_of_sat h, tS_of_le (by linarith)]
  · rw [frontierB_of_unsat (not_le.mp h), tS_eq_g (by linarith) (by linarith), g]
    ring

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.1, p. 77: a feasible agreement gives the
buyer at most the frontier value. -/
theorem pareto_le {φ τ s q d : ℝ} (hf : ParetoFeasible P φ τ s q d) (hφ : 0 < φ) :
    P.u q - φ * d ≤ frontierB P (φ * τ) s := by
  obtain ⟨hq, hd, hdτ, hs⟩ := hf
  have hx : φ * d ≤ φ * τ := mul_le_mul_of_nonneg_left hdτ hφ.le
  have hcq := P.c_nonneg hq
  have hy0 : 0 ≤ φ * d - s := by linarith
  have hcy : P.c q ≤ φ * d - s := by linarith
  have hqle : q ≤ P.cinv (φ * d - s) := by
    rw [← P.cinv_c hq]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hcq) (Set.mem_Ici.mpr hy0) hcy
  have hu : P.u q ≤ P.u (P.cinv (φ * d - s)) :=
    P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg _)) hqle
  rw [frontierB_eq_tS (by linarith)]
  have hT : tS P (φ * d - s) ≤ tS P (φ * τ - s) := by
    rw [tS_demandShape.eq_min (φ * d - s), tS_demandShape.eq_min (φ * τ - s)]
    exact tS_strictMonoOn.monotoneOn ⟨le_min hy0 (zbar_pos P).le, min_le_right _ _⟩
      ⟨le_min (by linarith) (zbar_pos P).le, min_le_right _ _⟩ (min_le_min (by linarith) le_rfl)
  have hg : P.u (P.cinv (φ * d - s)) - (φ * d - s) ≤ tS P (φ * d - s) := by
    rcases le_or_gt (φ * d - s) (P.c P.qstar) with h | h
    · rw [tS_eq_g hy0 h, g]
    · rw [tS_of_le h.le]
      exact g_le hy0
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.1, p. 77 (first case): if
`φ τ ≥ c(q*) + s` the Pareto program is solved by `q = q*`, `φ d = c(q*) + s`, with buyer
surplus `u(q*) − c(q*) − s`, and this solution is unique. -/
theorem pareto_sat {φ τ s : ℝ} (hφ : 0 < φ) (hs : 0 ≤ s) (h : P.c P.qstar + s ≤ φ * τ) :
    ParetoFeasible P φ τ s P.qstar ((P.c P.qstar + s) / φ) ∧
      P.u P.qstar - φ * ((P.c P.qstar + s) / φ) = frontierB P (φ * τ) s ∧
      ∀ q d, ParetoFeasible P φ τ s q d →
        (P.u q - φ * d = frontierB P (φ * τ) s ↔ q = P.qstar ∧ φ * d = P.c P.qstar + s) := by
  have hc := zbar_pos P
  have hmul : φ * ((P.c P.qstar + s) / φ) = P.c P.qstar + s := by field_simp
  refine ⟨⟨P.qstar_pos.le, by positivity, ?_, by rw [hmul]; linarith⟩, ?_, ?_⟩
  · rw [div_le_iff₀ hφ]
    linarith
  · rw [hmul, frontierB_of_sat h, DMPrefs.surplus]
    ring
  · intro q d hf
    rw [frontierB_of_sat h]
    obtain ⟨hq, _, _, hsd⟩ := hf
    constructor
    · intro he
      have hqq : q = P.qstar := by
        by_contra hne
        have := P.surplus_lt_qstar hq hne
        unfold DMPrefs.surplus at this he
        linarith
      subst hqq
      refine ⟨rfl, ?_⟩
      unfold DMPrefs.surplus at he
      linarith
    · rintro ⟨rfl, hd⟩
      rw [hd, DMPrefs.surplus]
      ring

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.1, p. 77 (second case): if
`s ≤ φ τ < c(q*) + s` the Pareto program is solved by `q = c⁻¹(φ τ − s)`, `d = τ` (the buyer
spends all he may), with buyer surplus `u(c⁻¹(φ τ − s)) − φ τ`, and this solution is unique. -/
theorem pareto_unsat {φ τ s : ℝ} (hφ : 0 < φ) (hs : 0 ≤ s) (hst : s ≤ φ * τ)
    (h : φ * τ < P.c P.qstar + s) :
    ParetoFeasible P φ τ s (P.cinv (φ * τ - s)) τ ∧
      P.u (P.cinv (φ * τ - s)) - φ * τ = frontierB P (φ * τ) s ∧
      ∀ q d, ParetoFeasible P φ τ s q d →
        (P.u q - φ * d = frontierB P (φ * τ) s ↔ q = P.cinv (φ * τ - s) ∧ d = τ) := by
  have hτ : 0 ≤ τ := by
    by_contra hneg
    have : φ * τ < 0 := mul_neg_of_pos_of_neg hφ (not_le.mp hneg)
    linarith
  have hy0 : 0 ≤ φ * τ - s := by linarith
  refine ⟨⟨P.cinv_nonneg _, hτ, le_rfl, by rw [P.c_cinv hy0]; linarith⟩,
    (frontierB_of_unsat h).symm, fun q d hf => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨hq, hd, hdτ, hsd⟩ := hf
    rw [frontierB_of_unsat h] at he
    have hx : φ * d ≤ φ * τ := mul_le_mul_of_nonneg_left hdτ hφ.le
    have hcq := P.c_nonneg hq
    have hz0 : 0 ≤ φ * d - s := by linarith
    have hqle : q ≤ P.cinv (φ * d - s) := by
      rw [← P.cinv_c hq]
      exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hcq) (Set.mem_Ici.mpr hz0)
        (by linarith)
    have hu : P.u q ≤ P.u (P.cinv (φ * d - s)) :=
      P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg _)) hqle
    -- `g` is strictly increasing on `[0, c(q*)]`
    have hdeq : φ * d = φ * τ := by
      by_contra hne
      have hlt : φ * d - s < φ * τ - s := by
        have := lt_of_le_of_ne hx hne
        linarith
      have hgm := tS_strictMonoOn (P := P) ⟨hz0, by linarith⟩ ⟨hy0, by linarith⟩ hlt
      rw [tS_eq_g hz0 (by linarith), tS_eq_g hy0 (by linarith), g, g] at hgm
      linarith
    have hd' : d = τ := by
      have := mul_left_cancel₀ hφ.ne' hdeq
      exact this
    subst hd'
    refine ⟨?_, rfl⟩
    have hqq : P.u q = P.u (P.cinv (φ * d - s)) := by linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := P.u_strictMonoOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg _)) hlt
      linarith
    · linarith [hqle]
  · rintro ⟨rfl, rfl⟩
    exact (frontierB_of_unsat h).symm

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.1, p. 77: no agreement gives the seller a
surplus above the real spending limit, so the frontier is defined for `0 ≤ s ≤ φ τ`. -/
theorem not_paretoFeasible {φ τ s q d : ℝ} (hφ : 0 < φ) (hs : φ * τ < s) :
    ¬ ParetoFeasible P φ τ s q d := by
  rintro ⟨hq, _, hdτ, hsd⟩
  have hx : φ * d ≤ φ * τ := mul_le_mul_of_nonneg_left hdτ hφ.le
  have := P.c_nonneg hq
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78: for `0 ≤ s ≤ φ τ` the frontier value is the
maximum of the Pareto program. -/
theorem frontierB_isGreatest {φ τ s : ℝ} (hφ : 0 < φ) (hs : 0 ≤ s) (hst : s ≤ φ * τ) :
    IsGreatest {b | ∃ q d, ParetoFeasible P φ τ s q d ∧ b = P.u q - φ * d}
      (frontierB P (φ * τ) s) := by
  refine ⟨?_, fun b ⟨q, d, hf, hb⟩ => hb ▸ pareto_le hf hφ⟩
  by_cases h : P.c P.qstar + s ≤ φ * τ
  · obtain ⟨hf, he, _⟩ := pareto_sat hφ hs h
    exact ⟨_, _, hf, he.symm⟩
  · obtain ⟨hf, he, _⟩ := pareto_unsat hφ hs hst (not_le.mp h)
    exact ⟨_, _, hf, he.symm⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78, in the book's form `u^s` as a function of
`u^b`: with `b = u^b − u^b_0` the frontier value at seller surplus `s ≤ t`, either
`t ≥ c(q*) + s` and `s = u(q*) − c(q*) − b`, or `t < c(q*) + s` and `s = t − c(q)` where `q ≥ 0`
solves `u(q) = b + t` (`q = u⁻¹(b + t)`). -/
theorem frontier_eq_425 {t s : ℝ} (hst : s ≤ t) :
    (P.c P.qstar + s ≤ t ∧ s = P.surplus P.qstar - frontierB P t s) ∨
      (t < P.c P.qstar + s ∧ ∃ q, 0 ≤ q ∧ P.u q = frontierB P t s + t ∧ s = t - P.c q) := by
  by_cases h : P.c P.qstar + s ≤ t
  · left
    rw [frontierB_of_sat h]
    exact ⟨h, by ring⟩
  · right
    refine ⟨not_le.mp h, P.cinv (t - s), P.cinv_nonneg _, ?_, ?_⟩
    · rw [frontierB_of_unsat (not_le.mp h)]
      ring
    · rw [P.c_cinv (by linarith)]
      ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 78: on the satiated region the buyer and seller split
the maximal match surplus, `(u^b − u^b_0) + (u^s − u^s_0) = u(q*) − c(q*)`. -/
theorem frontierB_add_of_sat {t s : ℝ} (h : P.c P.qstar + s ≤ t) :
    frontierB P t s + s = P.surplus P.qstar := by
  rw [frontierB_of_sat h]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 78: where `q < q*` (`s ≥ t − c(q*)`) the frontier is
strictly concave. -/
theorem frontierB_strictConcaveOn (t : ℝ) :
    StrictConcaveOn ℝ (Set.Icc (t - P.c P.qstar) t) (frontierB P t) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hm := (convex_Icc (t - P.c P.qstar) t) hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hm ⊢
  rw [frontierB_eq_tS hx.2, frontierB_eq_tS hy.2, frontierB_eq_tS hm.2]
  have hx' : t - x ∈ Set.Icc 0 (P.c P.qstar) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : t - y ∈ Set.Icc 0 (P.c P.qstar) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hne : t - x ≠ t - y := fun h => hxy (by linarith)
  have hc := tS_strictConcaveOn.2 hx' hy' hne ha hb hab
  simp only [smul_eq_mul] at hc
  have he : a * (t - x) + b * (t - y) = t - (a * x + b * y) := by
    rw [← sub_eq_zero]
    have : a * (t - x) + b * (t - y) - (t - (a * x + b * y)) = (a + b - 1) * t := by ring
    rw [this, hab]
    ring
  rw [he] at hc
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 78, Fig. 4.8: the frontier is concave on all of
`s ≤ t` (the linear piece and the strictly concave piece join with slope `−1`). -/
theorem frontierB_concaveOn (t : ℝ) : ConcaveOn ℝ (Set.Iic t) (frontierB P t) := by
  refine ⟨convex_Iic t, fun x (hx : x ≤ t) y (hy : y ≤ t) a b ha hb hab => ?_⟩
  have hm : a * x + b * y ≤ t := by
    have := mul_le_mul_of_nonneg_left hx ha
    have := mul_le_mul_of_nonneg_left hy hb
    have : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
    linarith
  simp only [smul_eq_mul]
  rw [frontierB_eq_tS hx, frontierB_eq_tS hy, frontierB_eq_tS hm]
  have hc := (tS_concaveOn (P := P)).2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ t - x))
    (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ t - y)) ha hb hab
  simp only [smul_eq_mul] at hc
  have he : a * (t - x) + b * (t - y) = t - (a * x + b * y) := by
    rw [← sub_eq_zero]
    have : a * (t - x) + b * (t - y) - (t - (a * x + b * y)) = (a + b - 1) * t := by ring
    rw [this, hab]
    ring
  rw [he] at hc
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.8, p. 78: the frontier is strictly decreasing: a
larger seller surplus means a smaller buyer surplus. -/
theorem frontierB_strictAntiOn (t : ℝ) : StrictAntiOn (frontierB P t) (Set.Iic t) := by
  intro x (hx : x ≤ t) y (hy : y ≤ t) hxy
  rw [frontierB_eq_tS hx, frontierB_eq_tS hy]
  have hT : tS P (t - y) ≤ tS P (t - x) := by
    rw [tS_demandShape.eq_min (t - y), tS_demandShape.eq_min (t - x)]
    exact tS_strictMonoOn.monotoneOn ⟨le_min (by linarith) (zbar_pos P).le, min_le_right _ _⟩
      ⟨le_min (by linarith) (zbar_pos P).le, min_le_right _ _⟩ (min_le_min (by linarith) le_rfl)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 79: the bargaining set expands with the spending limit,
`S(τ₁) ⊆ S(τ₂)` for `τ₁ ≤ τ₂`. -/
theorem bargainingSet_mono {φ τ₁ τ₂ ub0 us0 : ℝ} (h : τ₁ ≤ τ₂) :
    bargainingSet P φ τ₁ ub0 us0 ⊆ bargainingSet P φ τ₂ ub0 us0 := by
  rintro p ⟨q, d, hq, hd, hdτ, rfl⟩
  exact ⟨q, d, hq, hd, hdτ.trans h, rfl⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 79, Fig. 4.8: `S(τ₁) ⊂ S(τ₂)` strictly for
`0 ≤ τ₁ < τ₂` (`φ > 0`): spending `τ₂` with `q = 0` gives the seller more than any agreement
in `S(τ₁)`. -/
theorem bargainingSet_ssubset {φ τ₁ τ₂ ub0 us0 : ℝ} (hφ : 0 < φ) (h0 : 0 ≤ τ₁) (h : τ₁ < τ₂) :
    bargainingSet P φ τ₁ ub0 us0 ⊂ bargainingSet P φ τ₂ ub0 us0 := by
  refine (Set.ssubset_iff_of_subset (bargainingSet_mono h.le)).mpr
    ⟨(P.u 0 - φ * τ₂ + ub0, φ * τ₂ - P.c 0 + us0), ⟨0, τ₂, le_rfl, by linarith, le_rfl, rfl⟩, ?_⟩
  rintro ⟨q, d, hq, _, hdτ, he⟩
  have h2 := congrArg Prod.snd he
  simp only at h2
  have hx : φ * d ≤ φ * τ₁ := mul_le_mul_of_nonneg_left hdτ hφ.le
  have hlt : φ * τ₁ < φ * τ₂ := mul_lt_mul_of_pos_left h hφ
  have := P.c_nonneg hq
  rw [P.c_zero] at h2
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, pp. 78–79, Fig. 4.8 (`S(τ₁)`): if `φ τ < c(q*)`, every
individually rational point of `S(τ)` (seller surplus `≥ 0`) has match surplus strictly below
`Δ* = u(q*) − c(q*)`: all its allocations have `q < q*`. -/
theorem surplus_lt_of_lt {φ τ ub0 us0 : ℝ} (hφ : 0 < φ) (h : φ * τ < P.c P.qstar) {p : ℝ × ℝ}
    (hp : p ∈ bargainingSet P φ τ ub0 us0) (hir : us0 ≤ p.2) :
    (p.1 - ub0) + (p.2 - us0) < P.surplus P.qstar := by
  obtain ⟨q, d, hq, _, hdτ, rfl⟩ := hp
  simp only at hir ⊢
  have hx : φ * d ≤ φ * τ := mul_le_mul_of_nonneg_left hdτ hφ.le
  have hcq : P.c q < P.c P.qstar := by linarith
  have hne : q ≠ P.qstar := fun he => by rw [he] at hcq; exact lt_irrefl _ hcq
  have := P.surplus_lt_qstar hq hne
  unfold DMPrefs.surplus at this ⊢
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78: the frontier point `(u^b_0 + frontierB,
u^s_0 + s)` belongs to `S(τ)`, for `0 ≤ s ≤ φ τ`. -/
theorem frontier_mem {φ τ s ub0 us0 : ℝ} (hφ : 0 < φ) (hs : 0 ≤ s) (hst : s ≤ φ * τ) :
    ∃ q d, ParetoFeasible P φ τ s q d ∧ s = φ * d - P.c q ∧
      (ub0 + frontierB P (φ * τ) s, us0 + s) ∈ bargainingSet P φ τ ub0 us0 := by
  by_cases h : P.c P.qstar + s ≤ φ * τ
  · obtain ⟨hf, he, _⟩ := pareto_sat hφ hs h
    have hmul : φ * ((P.c P.qstar + s) / φ) = P.c P.qstar + s := by field_simp
    refine ⟨_, _, hf, by rw [hmul]; ring, _, _, hf.1, hf.2.1, hf.2.2.1, ?_⟩
    rw [← he, hmul]
    ext <;> simp only <;> ring
  · obtain ⟨hf, he, _⟩ := pareto_unsat hφ hs hst (not_le.mp h)
    have hc : P.c (P.cinv (φ * τ - s)) = φ * τ - s := P.c_cinv (by linarith)
    refine ⟨_, _, hf, by rw [hc]; ring, _, _, hf.1, hf.2.1, hf.2.2.1, ?_⟩
    rw [← he, hc]
    ext <;> simp only <;> ring

end NosalRocheteau.MoneyInEquilibrium.BargainingSet

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The surplus function and the aggregate-liquidity problem of the portfolio lemma

Nosal and Rocheteau (2011), the shared money core used in Chapter 4 (money demand (4.13)–(4.14)),
Chapter 6 (interest on currency, (6.9)–(6.18), pp. 133–135), Chapter 10 (problems (10.4),
(10.8), (10.14), (10.20), (10.33), (10.38), pp. 255–273) and Chapter 11 (problems (11.5),
(11.12), (11.30)–(11.32), pp. 288–302).

Every portfolio problem of those chapters has the form `max_{x ≥ 0} −Σ c_k x_k + σ S(Σ g_k x_k)`
with a DM surplus `S` of the liquid wealth `Ω = Σ g_k x_k`. This module is the one-dimensional
part: the shape `SurplusShape` of `S` (strictly concave and nondecreasing on `[0, Ω*]`, constant
on `[Ω*, ∞)`, as the take-it-or-leave-it surplus `S(Ω) = u(c⁻¹(min Ω c(q*))) − min Ω c(q*)` of
p. 255 or the proportional surplus of (11.37)–(11.40)), and the reduced problem
`max_{Ω ≥ 0} −ρΩ + σ S(Ω)` (`reduced`) in which `ρ` is the lowest cost of liquidity.

Main results: concavity, monotonicity and continuity of a `SurplusShape` on `[0, ∞)`; the
super-gradient (KKT) form `ρ ∈ σ ∂S(Ω)` of optimality, and its one-sided-derivative and
differentiable forms (`σ S'(Ω) = ρ`, the book's "FOC holds at equality"), with no
differentiability needed for the statements of existence and uniqueness; existence for `ρ ≥ 0`
and nonexistence for `ρ < 0`; uniqueness for `ρ > 0`; the optimal aggregate lies in `[0, Ω*]`
and, when `S` has zero left derivative at `Ω*` (TIOLI, `u'(q*) = c'(q*)`), strictly below `Ω*`
unless `ρ = 0`; with `ρ = 0` the optimal set is exactly `[Ω*, ∞)` (the Friedman rule); the optimal
aggregate is antitone in `ρ` and monotone in `σ`.
-/

namespace NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus

open Filter Topology

variable (S : ℝ → ℝ) (Ωs : ℝ)

/-- Nosal and Rocheteau (2011), p. 255 (take-it-or-leave-it surplus `u[q(Ω)] − c[q(Ω)]` with
`q(Ω) = min(q*, c⁻¹(Ω))`) and pp. 306–307 ((11.37)–(11.40), proportional bargaining): the shape
of the buyer's DM surplus as a function of liquid wealth `Ω`. It is strictly concave and
nondecreasing on `[0, Ω*]`, continuous there, and constant from the satiation point `Ω* > 0`
on (`Ω* = c(q*)` under take-it-or-leave-it). -/
structure SurplusShape : Prop where
  sat_pos : 0 < Ωs
  strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 Ωs) S
  monotoneOn : MonotoneOn S (Set.Icc 0 Ωs)
  continuousOn : ContinuousOn S (Set.Icc 0 Ωs)
  const : ∀ Ω, Ωs ≤ Ω → S Ω = S Ωs

variable {S Ωs}

namespace SurplusShape

/-- Nosal and Rocheteau (2011), p. 255: on `[0, ∞)` the surplus depends on `Ω` only through the
liquid wealth actually spent, `min Ω Ω*` (`q(Ω) = min(q*, c⁻¹(Ω))`). -/
theorem eq_min (h : SurplusShape S Ωs) {Ω : ℝ} : S Ω = S (min Ω Ωs) := by
  rcases le_total Ω Ωs with hle | hle
  · rw [min_eq_left hle]
  · rw [min_eq_right hle, h.const Ω hle]

/-- Nosal and Rocheteau (2011), p. 255: `min Ω Ω*` lies in `[0, Ω*]` for `Ω ≥ 0`. -/
theorem min_mem_Icc (h : SurplusShape S Ωs) {Ω : ℝ} (hΩ : 0 ≤ Ω) : min Ω Ωs ∈ Set.Icc 0 Ωs :=
  ⟨le_min hΩ h.sat_pos.le, min_le_right _ _⟩

/-- Nosal and Rocheteau (2011), p. 255: the surplus is nondecreasing on `[0, ∞)` (more liquid
wealth never hurts the buyer under TIOLI). -/
theorem monotoneOn_Ici (h : SurplusShape S Ωs) : MonotoneOn S (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [h.eq_min (Ω := x), h.eq_min (Ω := y)]
  exact h.monotoneOn (h.min_mem_Icc hx) (h.min_mem_Icc hy) (min_le_min_right _ hxy)

/-- Nosal and Rocheteau (2011), p. 255: the satiated surplus `S(Ω*)` is the largest value of the
surplus on `[0, ∞)`. -/
theorem le_sat (h : SurplusShape S Ωs) {Ω : ℝ} (hΩ : 0 ≤ Ω) : S Ω ≤ S Ωs := by
  rw [h.eq_min (Ω := Ω)]
  exact h.monotoneOn (h.min_mem_Icc hΩ) ⟨h.sat_pos.le, le_rfl⟩ (min_le_right _ _)

/-- Nosal and Rocheteau (2011), p. 255 and p. 307: the surplus is strictly increasing below the
satiation point (strict concavity plus monotonicity). -/
theorem strictMonoOn (h : SurplusShape S Ωs) : StrictMonoOn S (Set.Icc 0 Ωs) := by
  intro x hx y hy hxy
  rcases (h.monotoneOn hx hy hxy.le).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Set.Icc 0 Ωs := by
    simp only [smul_eq_mul]
    constructor <;> nlinarith [hx.1, hy.2]
  have hc := h.strictConcaveOn.2 hx hy hxy.ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmy : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ≤ y := by
    simp only [smul_eq_mul]; linarith
  have := h.monotoneOn hm hy hmy
  simp only [smul_eq_mul] at hc this
  rw [heq] at hc
  linarith

/-- Nosal and Rocheteau (2011), p. 255 and pp. 306–307: the surplus is concave on `[0, ∞)`
(concave nondecreasing on `[0, Ω*]` composed with the concave `min · Ω*`). -/
theorem concaveOn_Ici (h : SurplusShape S Ωs) : ConcaveOn ℝ (Set.Ici 0) S := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hxy : 0 ≤ a * x + b * y := by positivity
  have hmx := h.min_mem_Icc hx
  have hmy := h.min_mem_Icc hy
  have hcomb : a * min x Ωs + b * min y Ωs ∈ Set.Icc 0 Ωs := by
    constructor
    · have := hmx.1; have := hmy.1; positivity
    · have h1 := mul_le_mul_of_nonneg_left hmx.2 ha
      have h2 := mul_le_mul_of_nonneg_left hmy.2 hb
      have h3 : a * Ωs + b * Ωs = Ωs := by rw [← add_mul, hab, one_mul]
      linarith
  have hle : a * min x Ωs + b * min y Ωs ≤ min (a * x + b * y) Ωs := by
    refine le_min ?_ hcomb.2
    have h1 := mul_le_mul_of_nonneg_left (min_le_left x Ωs) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_left y Ωs) hb
    linarith
  have hconc := h.strictConcaveOn.concaveOn.2 hmx hmy ha hb hab
  simp only [smul_eq_mul] at hconc
  have hmono := h.monotoneOn hcomb (h.min_mem_Icc hxy) hle
  rw [h.eq_min (Ω := x), h.eq_min (Ω := y), h.eq_min (Ω := a * x + b * y)]
  linarith

/-- Nosal and Rocheteau (2011), p. 255: the surplus is continuous on `[0, ∞)`. -/
theorem continuousOn_Ici (h : SurplusShape S Ωs) : ContinuousOn S (Set.Ici 0) := by
  have hc : ContinuousOn (fun Ω => S (min Ω Ωs)) (Set.Ici 0) :=
    h.continuousOn.comp (continuous_id.min continuous_const).continuousOn
      (fun _ hΩ => h.min_mem_Icc hΩ)
  exact hc.congr fun Ω _ => h.eq_min

/-- Nosal and Rocheteau (2011), p. 255 and (11.37)–(11.40), pp. 306–307: the take-it-or-leave-it
and proportional constructions. If `h` is strictly concave, nondecreasing and continuous on
`[0, Ω*]`, then `Ω ↦ h(min Ω Ω*)` has the `SurplusShape`. -/
theorem of_comp_min {h : ℝ → ℝ} (hpos : 0 < Ωs) (hc : StrictConcaveOn ℝ (Set.Icc 0 Ωs) h)
    (hm : MonotoneOn h (Set.Icc 0 Ωs)) (hcont : ContinuousOn h (Set.Icc 0 Ωs)) :
    SurplusShape (fun Ω => h (min Ω Ωs)) Ωs where
  sat_pos := hpos
  strictConcaveOn := hc.congr fun Ω hΩ => by simp only [min_eq_left hΩ.2]
  monotoneOn := hm.congr fun Ω hΩ => by simp only [min_eq_left hΩ.2]
  continuousOn := hcont.congr fun Ω hΩ => by simp only [min_eq_left hΩ.2]
  const Ω hΩ := by simp only [min_eq_right hΩ, min_self]

end SurplusShape

/-- Nosal and Rocheteau (2011), (4.13) p. 69, (10.4) p. 255, (10.20) p. 264, (11.31) p. 302:
the reduced objective `−ρΩ + σ S(Ω)` of the buyer who acquires liquid wealth `Ω` at the lowest
available cost `ρ` per unit of liquidity. -/
def reduced (ρ σ : ℝ) (S : ℝ → ℝ) (Ω : ℝ) : ℝ := -(ρ * Ω) + σ * S Ω

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255 in super-gradient form (no
differentiability): `Ω` maximises `−ρΩ + σS(Ω)` on `[0, ∞)` iff `ρ ∈ σ ∂S(Ω)`, i.e. the line of
slope `ρ` through `(Ω, σS(Ω))` lies above `σS` on `[0, ∞)`. -/
theorem isMaxOn_reduced_iff_supergradient {ρ σ Ω : ℝ} :
    IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω ↔
      ∀ Ω' : ℝ, 0 ≤ Ω' → σ * S Ω' ≤ σ * S Ω + ρ * (Ω' - Ω) := by
  rw [isMaxOn_iff]
  constructor
  · intro h Ω' hΩ'
    have := h Ω' hΩ'
    simp only [reduced] at this
    linarith
  · intro h Ω' hΩ'
    have := h Ω' hΩ'
    simp only [reduced]
    linarith

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255, necessity at the right: if `Ω ≥ 0`
maximises `−ρΩ + σS(Ω)` on `[0, ∞)` and `S` has right derivative `dR` at `Ω`, then
`σ dR ≤ ρ` (the "`≤ 0`" half of the Kuhn–Tucker condition). -/
theorem mul_rightDeriv_le_of_isMaxOn {ρ σ Ω dR : ℝ} (hΩ : 0 ≤ Ω)
    (hmax : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω) (hR : HasDerivWithinAt S dR (Set.Ioi Ω) Ω) :
    σ * dR ≤ ρ := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hR).const_mul σ
  have hset : Set.Ioi Ω \ {Ω} = Set.Ioi Ω := by
    ext y; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, h.ne'⟩
  rw [hset] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : Ω < y)
  have hm := (isMaxOn_iff.mp hmax) y (Set.mem_Ici.mpr (hΩ.trans hy.le))
  simp only [reduced] at hm
  rw [slope_def_field]
  have hpos : 0 < y - Ω := sub_pos.mpr hy
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  linarith

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255, necessity at the left: if `Ω > 0`
maximises `−ρΩ + σS(Ω)` on `[0, ∞)` and `S` has left derivative `dL` at `Ω`, then
`ρ ≤ σ dL` (the "`= 0` if held" half of the Kuhn–Tucker condition). -/
theorem le_mul_leftDeriv_of_isMaxOn {ρ σ Ω dL : ℝ} (hΩ : 0 < Ω)
    (hmax : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω) (hL : HasDerivWithinAt S dL (Set.Iio Ω) Ω) :
    ρ ≤ σ * dL := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hL).const_mul σ
  have hset : Set.Iio Ω \ {Ω} = Set.Iio Ω := by
    ext y; simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, h.ne⟩
  rw [hset] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hΩ] with y (hy : y < Ω) hy0
  have hm := (isMaxOn_iff.mp hmax) y (Set.mem_Ici.mpr hy0.1.le)
  simp only [reduced] at hm
  rw [slope_def_field]
  have hneg : y - Ω < 0 := sub_neg.mpr hy
  rw [← mul_div_assoc, le_div_iff_of_neg hneg]
  linarith

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255, sufficiency at an interior point: for a
concave `S` and `σ ≥ 0`, one-sided derivatives with `σ dR ≤ ρ ≤ σ dL` at `Ω > 0` make `Ω`
optimal (`ρ ∈ σ[dR, dL] = σ ∂S(Ω)`). -/
theorem isMaxOn_reduced_of_oneSided {ρ σ Ω dR dL : ℝ} (hS : ConcaveOn ℝ (Set.Ici 0) S)
    (hσ : 0 ≤ σ) (hΩ : 0 ≤ Ω) (hR : HasDerivWithinAt S dR (Set.Ioi Ω) Ω)
    (hL : 0 < Ω → HasDerivWithinAt S dL (Set.Iio Ω) Ω) (hdR : σ * dR ≤ ρ)
    (hdL : 0 < Ω → ρ ≤ σ * dL) : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω := by
  rw [isMaxOn_reduced_iff_supergradient]
  intro y hy
  rcases lt_trichotomy y Ω with hlt | heq | hgt
  · have hΩp : 0 < Ω := lt_of_le_of_lt hy hlt
    have hsl := hS.le_slope_of_hasDerivWithinAt_Iio (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hΩ)
      hlt (hL hΩp)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
    have h1 := mul_le_mul_of_nonneg_left hsl hσ
    have h2 := mul_le_mul_of_nonneg_right (hdL hΩp) (sub_pos.mpr hlt).le
    nlinarith
  · rw [heq]; simp
  · have hsl := hS.slope_le_of_hasDerivWithinAt_Ioi (Set.mem_Ici.mpr hΩ) (Set.mem_Ici.mpr hy)
      hgt hR
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl
    have h1 := mul_le_mul_of_nonneg_left hsl hσ
    have h2 := mul_le_mul_of_nonneg_right hdR (sub_pos.mpr hgt).le
    nlinarith

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255 (Kuhn–Tucker conditions, "necessary and
sufficient"): for concave `S`, `σ ≥ 0` and `Ω > 0` with one-sided derivatives `dR`, `dL`,
`Ω` is optimal iff `σ dR ≤ ρ ≤ σ dL`. -/
theorem isMaxOn_reduced_iff_oneSided {ρ σ Ω dR dL : ℝ} (hS : ConcaveOn ℝ (Set.Ici 0) S)
    (hσ : 0 ≤ σ) (hΩ : 0 < Ω) (hR : HasDerivWithinAt S dR (Set.Ioi Ω) Ω)
    (hL : HasDerivWithinAt S dL (Set.Iio Ω) Ω) :
    IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω ↔ σ * dR ≤ ρ ∧ ρ ≤ σ * dL :=
  ⟨fun h => ⟨mul_rightDeriv_le_of_isMaxOn hΩ.le h hR, le_mul_leftDeriv_of_isMaxOn hΩ h hL⟩,
    fun h => isMaxOn_reduced_of_oneSided hS hσ hΩ.le hR (fun _ => hL) h.1 (fun _ => h.2)⟩

/-- Nosal and Rocheteau (2011), (10.5) p. 255 at a corner: for concave `S` and `σ ≥ 0`, holding
no liquidity (`Ω = 0`) is optimal iff `σ dR ≤ ρ`, `dR` the right derivative at `0`. -/
theorem isMaxOn_reduced_zero_iff {ρ σ dR : ℝ} (hS : ConcaveOn ℝ (Set.Ici 0) S) (hσ : 0 ≤ σ)
    (hR : HasDerivWithinAt S dR (Set.Ioi 0) 0) :
    IsMaxOn (reduced ρ σ S) (Set.Ici 0) 0 ↔ σ * dR ≤ ρ :=
  ⟨fun h => mul_rightDeriv_le_of_isMaxOn le_rfl h hR,
    fun h => isMaxOn_reduced_of_oneSided (dL := 0) hS hσ le_rfl hR
      (fun h0 => absurd h0 (lt_irrefl 0)) h (fun h0 => absurd h0 (lt_irrefl 0))⟩

/-- Nosal and Rocheteau (2011), (4.14) p. 69, (10.7) p. 256, (10.36) p. 272: where `S` is
differentiable at an interior `Ω > 0` (`S'(Ω) = u'/c' − 1` under TIOLI), for concave `S` and
`σ ≥ 0`, `Ω` is optimal iff `σ S'(Ω) = ρ`. -/
theorem isMaxOn_reduced_iff_deriv {ρ σ Ω D : ℝ} (hS : ConcaveOn ℝ (Set.Ici 0) S) (hσ : 0 ≤ σ)
    (hΩ : 0 < Ω) (hD : HasDerivAt S D Ω) :
    IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω ↔ σ * D = ρ := by
  rw [isMaxOn_reduced_iff_oneSided hS hσ hΩ hD.hasDerivWithinAt hD.hasDerivWithinAt]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 h2
  · intro h; exact ⟨h.le, h.ge⟩

/-- Nosal and Rocheteau (2011), (10.4) p. 255: for a `SurplusShape` and `ρ ≥ 0` the reduced
problem has a solution, in `[0, Ω*]` (any `σ`). -/
theorem exists_isMaxOn_reduced (h : SurplusShape S Ωs) {ρ σ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ Ω ∈ Set.Icc 0 Ωs, IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω := by
  have hcont : ContinuousOn (reduced ρ σ S) (Set.Icc 0 Ωs) :=
    ((continuous_const.mul continuous_id).neg.continuousOn).add
      (continuousOn_const.mul h.continuousOn)
  obtain ⟨Ω, hΩ, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr h.sat_pos.le) hcont
  refine ⟨Ω, hΩ, isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => ?_⟩
  rcases le_total y Ωs with hle | hle
  · exact (isMaxOn_iff.mp hmax) y ⟨hy, hle⟩
  · have h1 := (isMaxOn_iff.mp hmax) Ωs ⟨h.sat_pos.le, le_rfl⟩
    refine le_trans ?_ h1
    simp only [reduced, h.const y hle]
    nlinarith

/-- Nosal and Rocheteau (2011), p. 255 ("the liquidity return is zero once `q = q*`"): with a
positive cost of liquidity `ρ > 0`, no optimal aggregate exceeds the satiation point `Ω*`. -/
theorem le_sat_of_isMaxOn (h : SurplusShape S Ωs) {ρ σ Ω : ℝ} (hρ : 0 < ρ)
    (hmax : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω) : Ω ≤ Ωs := by
  by_contra hlt
  push Not at hlt
  have h1 := (isMaxOn_iff.mp hmax) Ωs (Set.mem_Ici.mpr h.sat_pos.le)
  simp only [reduced, h.const Ω hlt.le] at h1
  nlinarith

/-- Nosal and Rocheteau (2011), (10.7) p. 256, (10.21) p. 264, (10.36) p. 272: for a
`SurplusShape`, `σ > 0` and `ρ > 0`, the optimal aggregate liquidity is unique (strict concavity
below `Ω*`). -/
theorem isMaxOn_reduced_unique (h : SurplusShape S Ωs) {ρ σ Ω₁ Ω₂ : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σ) (hΩ₁ : 0 ≤ Ω₁) (hΩ₂ : 0 ≤ Ω₂) (h₁ : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω₁)
    (h₂ : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω₂) : Ω₁ = Ω₂ := by
  by_contra hne
  have m₁ : Ω₁ ∈ Set.Icc 0 Ωs := ⟨hΩ₁, le_sat_of_isMaxOn h hρ h₁⟩
  have m₂ : Ω₂ ∈ Set.Icc 0 Ωs := ⟨hΩ₂, le_sat_of_isMaxOn h hρ h₂⟩
  have hc := h.strictConcaveOn.2 m₁ m₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hmid : 0 ≤ 1 / 2 * Ω₁ + 1 / 2 * Ω₂ := by positivity
  have a1 := (isMaxOn_iff.mp h₁) _ (Set.mem_Ici.mpr hmid)
  have a2 := (isMaxOn_iff.mp h₁) Ω₂ (Set.mem_Ici.mpr hΩ₂)
  have a3 := (isMaxOn_iff.mp h₂) Ω₁ (Set.mem_Ici.mpr hΩ₁)
  simp only [reduced] at a1 a2 a3
  nlinarith [mul_lt_mul_of_pos_left hc hσ]

/-- Nosal and Rocheteau (2011), (10.7) p. 256 and (4.14) p. 69: existence and uniqueness of the
optimal aggregate liquidity for `ρ > 0`, `σ > 0`. -/
theorem existsUnique_isMaxOn_reduced (h : SurplusShape S Ωs) {ρ σ : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σ) : ∃! Ω, 0 ≤ Ω ∧ IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω := by
  obtain ⟨Ω, hΩ, hmax⟩ := exists_isMaxOn_reduced (σ := σ) h hρ.le
  exact ⟨Ω, ⟨hΩ.1, hmax⟩, fun Ω' hΩ' => isMaxOn_reduced_unique h hρ hσ hΩ'.1 hΩ.1 hΩ'.2 hmax⟩

/-- Nosal and Rocheteau (2011), p. 132 (Friedman rule `i = 0`) and p. 255 (zero liquidity
return at `q*`): with zero cost of liquidity and `σ > 0`, an aggregate `Ω ≥ 0` is optimal iff it
reaches satiation, `Ω ≥ Ω*`. -/
theorem isMaxOn_reduced_zero_cost_iff (h : SurplusShape S Ωs) {σ Ω : ℝ} (hσ : 0 < σ)
    (hΩ : 0 ≤ Ω) : IsMaxOn (reduced 0 σ S) (Set.Ici 0) Ω ↔ Ωs ≤ Ω := by
  constructor
  · intro hmax
    by_contra hlt
    push Not at hlt
    have h1 := (isMaxOn_iff.mp hmax) Ωs (Set.mem_Ici.mpr h.sat_pos.le)
    have h2 := h.strictMonoOn ⟨hΩ, hlt.le⟩ ⟨h.sat_pos.le, le_rfl⟩ hlt
    simp only [reduced, zero_mul, neg_zero, zero_add] at h1
    nlinarith
  · intro hle
    refine isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => ?_
    simp only [reduced, zero_mul, neg_zero, zero_add, h.const Ω hle]
    exact mul_le_mul_of_nonneg_left (h.le_sat hy) hσ.le

/-- Nosal and Rocheteau (2011), p. 256 (`βR > 1`: "the buyer's problem has no solution"):
with a negative cost of liquidity, `σ ≥ 0` and `S` nondecreasing, the reduced problem has no
solution. -/
theorem not_isMaxOn_reduced_of_neg {ρ σ Ω : ℝ} (hS : MonotoneOn S (Set.Ici 0)) (hσ : 0 ≤ σ)
    (hρ : ρ < 0) (hΩ : 0 ≤ Ω) : ¬ IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω := by
  intro hmax
  have h1 := (isMaxOn_iff.mp hmax) (Ω + 1) (Set.mem_Ici.mpr (by linarith))
  have h2 := hS (Set.mem_Ici.mpr hΩ) (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ Ω + 1))
    (by linarith : Ω ≤ Ω + 1)
  simp only [reduced] at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hσ]

/-- Nosal and Rocheteau (2011), pp. 69–70 (`q` decreasing in `i`), p. 261 (Tobin effect), p. 302
(`ℓ'(i) < 0`): the optimal aggregate liquidity is antitone in the cost `ρ`. Revealed
preference; no assumption on `S`. -/
theorem le_of_isMaxOn_of_lt {ρ₁ ρ₂ σ Ω₁ Ω₂ : ℝ} (hρ : ρ₁ < ρ₂) (hΩ₁ : 0 ≤ Ω₁) (hΩ₂ : 0 ≤ Ω₂)
    (h₁ : IsMaxOn (reduced ρ₁ σ S) (Set.Ici 0) Ω₁) (h₂ : IsMaxOn (reduced ρ₂ σ S) (Set.Ici 0) Ω₂) :
    Ω₂ ≤ Ω₁ := by
  have a1 := (isMaxOn_iff.mp h₁) Ω₂ (Set.mem_Ici.mpr hΩ₂)
  have a2 := (isMaxOn_iff.mp h₂) Ω₁ (Set.mem_Ici.mpr hΩ₁)
  simp only [reduced] at a1 a2
  nlinarith

/-- Nosal and Rocheteau (2011), p. 302 (`ℓ(i)` decreasing in `i`): any selection `ρ ↦ Ω(ρ)` of
optimal aggregates is antitone. -/
theorem antitoneOn_of_isMaxOn {σ : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ ρ ∈ s, 0 ≤ f ρ ∧ IsMaxOn (reduced ρ σ S) (Set.Ici 0) (f ρ)) : AntitoneOn f s := by
  intro ρ₁ h₁ ρ₂ h₂ hle
  rcases hle.lt_or_eq with hlt | heq
  · exact le_of_isMaxOn_of_lt hlt (hf ρ₁ h₁).1 (hf ρ₂ h₂).1 (hf ρ₁ h₁).2 (hf ρ₂ h₂).2
  · rw [heq]

/-- Nosal and Rocheteau (2011), (11.8) p. 290 (`∂p/∂σ > 0` through more liquidity demand) and
(4.14): for `ρ > 0` and `0 ≤ σ₁ < σ₂` an optimal aggregate at `σ₁` is at most one at `σ₂`
(revealed preference; no assumption on `S`). -/
theorem le_of_isMaxOn_of_sigma_lt {ρ σ₁ σ₂ Ω₁ Ω₂ : ℝ} (hρ : 0 < ρ) (hσ₁ : 0 ≤ σ₁)
    (hσ : σ₁ < σ₂) (hΩ₁ : 0 ≤ Ω₁) (hΩ₂ : 0 ≤ Ω₂) (h₁ : IsMaxOn (reduced ρ σ₁ S) (Set.Ici 0) Ω₁)
    (h₂ : IsMaxOn (reduced ρ σ₂ S) (Set.Ici 0) Ω₂) : Ω₁ ≤ Ω₂ := by
  have a1 := (isMaxOn_iff.mp h₁) Ω₂ (Set.mem_Ici.mpr hΩ₂)
  have a2 := (isMaxOn_iff.mp h₂) Ω₁ (Set.mem_Ici.mpr hΩ₁)
  simp only [reduced] at a1 a2
  have hB : S Ω₁ ≤ S Ω₂ := by
    by_contra hB
    push Not at hB
    nlinarith [mul_lt_mul_of_pos_left (sub_pos.mpr hB) (sub_pos.mpr hσ)]
  by_contra hlt
  push Not at hlt
  nlinarith [mul_lt_mul_of_pos_left (sub_pos.mpr hlt) hρ, mul_nonneg hσ₁ (sub_nonneg.mpr hB)]

/-- Nosal and Rocheteau (2011), p. 255 ("when `q = q*`, the liquidity return for both assets is
zero"), (6.18) p. 135 and (10.7): if `S` has zero left derivative at `Ω*` (TIOLI:
`u'(q*)/c'(q*) − 1 = 0`) and `ρ > 0`, every optimal aggregate is strictly below `Ω*`. -/
theorem lt_sat_of_isMaxOn (h : SurplusShape S Ωs) (hL : HasDerivWithinAt S 0 (Set.Iio Ωs) Ωs)
    {ρ σ Ω : ℝ} (hρ : 0 < ρ) (hmax : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω) : Ω < Ωs := by
  rcases (le_sat_of_isMaxOn h hρ hmax).lt_or_eq with hlt | heq
  · exact hlt
  · subst heq
    have := le_mul_leftDeriv_of_isMaxOn h.sat_pos hmax hL
    linarith

/-- Nosal and Rocheteau (2011), (6.18) p. 135 (`q = q*` iff `γ = β(1 + i_m)`) and p. 132
(Friedman rule): if `S` has zero left derivative at `Ω*`, `σ > 0` and `ρ ≥ 0`, the satiation
point `Ω*` is optimal iff the cost of liquidity is zero. -/
theorem isMaxOn_reduced_sat_iff (h : SurplusShape S Ωs)
    (hL : HasDerivWithinAt S 0 (Set.Iio Ωs) Ωs) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 < σ) :
    IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ωs ↔ ρ = 0 := by
  constructor
  · intro hmax
    rcases hρ.lt_or_eq with hlt | heq
    · exact absurd (lt_sat_of_isMaxOn h hL hlt hmax) (lt_irrefl _)
    · exact heq.symm
  · rintro rfl
    exact (isMaxOn_reduced_zero_cost_iff h hσ h.sat_pos.le).mpr le_rfl

end NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Generalised Nash bargaining with a liquidity constraint

Nosal and Rocheteau (2011), Chapter 4, Section 4.2.2 "The Nash Solution", pp. 79–82,
eqs. (4.26)–(4.28) and (4.33).

**The payment schedule.** For buyer bargaining power `θ` let
`Θ(q) = θ u'(q)/(θ u'(q) + (1 − θ) c'(q))` (`Theta`) and
`z_θ(q) = (1 − Θ(q)) u(q) + Θ(q) c(q)` ((4.33), `zN`), which equals the printed form (4.28)
`[(1 − θ) c' u + θ u' c]/[θ u' + (1 − θ) c']` (`zN_eq_428`). The buyer's surplus is
`u − z_θ = Θ (u − c)` (`u_sub_zN`). Under `DMPrefs.Smooth`: `Θ(q*) = θ` (`Theta_qstar`), so
`z_θ(q*) = θ c(q*) + (1 − θ) u(q*)` is the unconstrained Nash payment `m*` (`zN_qstar`);
`Θ ∈ [0, 1]`, `Θ ≥ θ` on `(0, q*]`, and for `θ ∈ (0, 1)` `Θ` is strictly decreasing
(`Theta_strictAntiOn`; the book's "`Θ' < 0` for all `q`" needs `θ ∈ (0, 1)`: `Θ ≡ 1` for
`θ = 1` and `Θ ≡ 0` for `θ = 0`). `z_θ` is strictly increasing on `[0, q*]`
(`zN_strictMonoOn`, derivative-free). With second derivatives (`PhaseLine.C2Prefs`), `Θ` and
`z_θ` are differentiable with `Θ' = θ(1 − θ)(u''c' − u'c'')/(θu' + (1 − θ)c')² < 0` for
`θ ∈ (0, 1)` (`hasDerivAt_Theta`, `dTheta_eq`, `dTheta_neg`), `z_θ' > 0` on `(0, q*]`
(`dzN_pos`), and `z_θ'(q*) = u'(q*) − Θ'(q*)(u(q*) − c(q*)) > u'(q*)` for `θ < 1`
(`deriv_u_lt_dzN_qstar`): the buyer's surplus `u − z_θ` has negative derivative at `q*` and is
strictly larger just below `q*` than at `q*` (`nashSurplus_locally_decreasing`), and it is
strictly decreasing on `[q*, q̄]` (`nashSurplus_strictAntiOn`).

**The Nash solution with `d ≤ m` (4.26)–(4.28).** For `θ ∈ (0, 1]` the terms of trade
`q(z) = z_θ⁻¹(min(z, z_θ(q*)))`, `y(z) = z_θ(q(z))` form the `TradingProtocol` `nash`
(satiated at `z_θ(q*)`, monotone, continuous). For `θ ∈ (0, 1)` and every `z ≥ 0`, they maximise
the generalised Nash product `(u(q) − y)^θ (y − c(q))^(1−θ)` over the participation set with
`y ≤ z`, uniquely (`nash_isMaxOn`): if `z ≥ z_θ(q*)` the solution is the unconstrained
`(q*, m*)`; otherwise the constraint binds, `y = z`, and `z = z_θ(q)` (`nash_binds`). The proof
is a one-variable concavity argument along segments for the log Nash product (4.27) at the
first-order condition (4.28). For `θ = 1` the protocol is take-it-or-leave-it (`qN_one`,
`nashSb_one`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.NashLiquidity

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.Environment.Bargaining NosalRocheteau.MoneyInEquilibrium.Protocol
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.PhaseLine NosalRocheteau.MoneyInEquilibrium.Proportional
open NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 4, (4.33), p. 82: the buyer's effective share
`Θ(q) = θ u'(q)/(θ u'(q) + (1 − θ) c'(q))`. -/
noncomputable def Theta (θ q : ℝ) : ℝ :=
  θ * deriv P.u q / (θ * deriv P.u q + (1 - θ) * deriv P.c q)

/-- Nosal and Rocheteau (2011), Ch 4, (4.28) and (4.33), pp. 80–82: the Nash payment schedule
`z_θ(q) = (1 − Θ(q)) u(q) + Θ(q) c(q)`. -/
noncomputable def zN (θ q : ℝ) : ℝ := (1 - Theta P θ q) * P.u q + Theta P θ q * P.c q

variable {P} {θ : ℝ}

/-! ### Algebra of `Θ` and `z_θ` -/

/-- Nosal and Rocheteau (2011), Ch 4, (4.33), p. 82: the buyer's surplus is
`u(q) − z_θ(q) = Θ(q) (u(q) − c(q))`. -/
theorem u_sub_zN (θ q : ℝ) : P.u q - zN P θ q = Theta P θ q * P.surplus q := by
  unfold zN DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.33), p. 82: the seller's surplus is
`z_θ(q) − c(q) = (1 − Θ(q)) (u(q) − c(q))`. -/
theorem zN_sub_c (θ q : ℝ) : zN P θ q - P.c q = (1 - Theta P θ q) * P.surplus q := by
  unfold zN DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: `z_θ(0) = 0`. -/
theorem zN_zero (θ : ℝ) : zN P θ 0 = 0 := by simp [zN, P.u_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: with no bargaining power, `Θ = 0`. -/
theorem Theta_theta_zero (q : ℝ) : Theta P 0 q = 0 := by simp [Theta]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: with no bargaining power, `z_0(q) = u(q)`. -/
theorem zN_theta_zero (q : ℝ) : zN P 0 q = P.u q := by simp [zN, Theta_theta_zero]

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: the denominator `θ u' + (1 − θ) c'` is
positive for `θ ∈ [0, 1]` and `q > 0`. -/
theorem Theta_den_pos (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 < θ * deriv P.u q + (1 - θ) * deriv P.c q := by
  have hu := hS.deriv_u_pos hq
  have hc := hS.deriv_c_pos hq
  rcases h0.lt_or_eq with h | h
  · have := mul_pos h hu
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) hc.le
    linarith
  · subst h
    simpa using hc

/-- Nosal and Rocheteau (2011), Ch 4, (4.33), p. 82: `Θ = θR/(θR + 1 − θ)` with
`R = u'/c'`. -/
theorem Theta_eq_ratio (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    Theta P θ q = θ * ratio P q / (θ * ratio P q + (1 - θ)) := by
  have hc := (hS.deriv_c_pos hq).ne'
  unfold Theta ratio
  rw [show θ * (deriv P.u q / deriv P.c q) + (1 - θ) =
      (θ * deriv P.u q + (1 - θ) * deriv P.c q) / deriv P.c q by field_simp,
    mul_div_assoc', div_div_div_cancel_right₀ hc]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `θR + 1 − θ > 0` for `θ ∈ [0, 1]`, `q > 0`. -/
theorem ratio_den_pos (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 < θ * ratio P q + (1 - θ) := by
  have hc := hS.deriv_c_pos hq
  have hd := Theta_den_pos hS h0 h1 hq
  have : θ * ratio P q + (1 - θ) =
      (θ * deriv P.u q + (1 - θ) * deriv P.c q) / deriv P.c q := by
    unfold ratio
    field_simp
  rw [this]
  exact div_pos hd hc

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "it is easy to check that `Θ(q*) = θ`". -/
theorem Theta_qstar (hS : P.Smooth) : Theta P θ P.qstar = θ := by
  have hu := hS.deriv_u_pos P.qstar_pos
  unfold Theta
  rw [← hS.deriv_u_qstar, show θ * deriv P.u P.qstar + (1 - θ) * deriv P.u P.qstar =
    deriv P.u P.qstar by ring]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `z_θ(q*) = θ c(q*) + (1 − θ) u(q*)`, the
unconstrained Nash payment `φ m*` of p. 80. -/
theorem zN_qstar (hS : P.Smooth) : zN P θ P.qstar = nashPayment P θ := by
  unfold zN nashPayment
  rw [Theta_qstar hS]

/-- Nosal and Rocheteau (2011), Ch 4, (4.28)–(4.33), pp. 80–82: the printed form (4.28),
`z_θ(q) = [(1 − θ) c'(q) u(q) + θ u'(q) c(q)]/[θ u'(q) + (1 − θ) c'(q)]`. -/
theorem zN_eq_428 (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    zN P θ q = ((1 - θ) * deriv P.c q * P.u q + θ * deriv P.u q * P.c q) /
      (θ * deriv P.u q + (1 - θ) * deriv P.c q) := by
  have hd := (Theta_den_pos hS h0 h1 hq).ne'
  unfold zN Theta
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `0 ≤ Θ ≤ 1` for `θ ∈ [0, 1]`, `q > 0`. -/
theorem Theta_mem (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 ≤ Theta P θ q ∧ Theta P θ q ≤ 1 := by
  have hd := Theta_den_pos hS h0 h1 hq
  have hu := hS.deriv_u_pos hq
  have hc := hS.deriv_c_pos hq
  refine ⟨div_nonneg (mul_nonneg h0 hu.le) hd.le, (div_le_one hd).mpr ?_⟩
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) hc.le
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ > 0` for `θ ∈ (0, 1]`. -/
theorem Theta_pos (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 < Theta P θ q :=
  div_pos (mul_pos h0 (hS.deriv_u_pos hq)) (Theta_den_pos hS h0.le h1 hq)

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ < 1` for `θ ∈ [0, 1)`. -/
theorem Theta_lt_one (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ < 1) {q : ℝ} (hq : 0 < q) :
    Theta P θ q < 1 := by
  have hd := Theta_den_pos hS h0 h1.le hq
  refine (div_lt_one hd).mpr ?_
  have := mul_pos (by linarith : (0 : ℝ) < 1 - θ) (hS.deriv_c_pos hq)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: with all the bargaining power, `Θ = 1`. -/
theorem Theta_theta_one (hS : P.Smooth) {q : ℝ} (hq : 0 < q) : Theta P 1 q = 1 := by
  have hu := (hS.deriv_u_pos hq).ne'
  unfold Theta
  simp only [sub_self, zero_mul, add_zero, one_mul]
  exact div_self hu

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: "if `θ = 1`, then `z_θ(q) = c(q)`" (on `q ≥ 0`). -/
theorem zN_theta_one (hS : P.Smooth) {q : ℝ} (hq : 0 ≤ q) : zN P 1 q = P.c q := by
  rcases hq.lt_or_eq with h | h
  · unfold zN
    rw [Theta_theta_one hS h]
    ring
  · rw [← h, zN_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ` is nonincreasing on `(0, ∞)` for
`θ ∈ [0, 1]`. -/
theorem Theta_antitoneOn (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    AntitoneOn (Theta P θ) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [Theta_eq_ratio hS hx, Theta_eq_ratio hS hy,
    div_le_div_iff₀ (ratio_den_pos hS h0 h1 hy) (ratio_den_pos hS h0 h1 hx)]
  have hR : ratio P y ≤ ratio P x := (ratio_strictAntiOn hS).antitoneOn hx hy hxy
  have := mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - θ)
  nlinarith [mul_le_mul_of_nonneg_left hR this]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "`Θ' < 0`": for `θ ∈ (0, 1)`, `Θ` is strictly
decreasing on `(0, ∞)`. -/
theorem Theta_strictAntiOn (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) :
    StrictAntiOn (Theta P θ) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [Theta_eq_ratio hS hx, Theta_eq_ratio hS hy,
    div_lt_div_iff₀ (ratio_den_pos hS h0.le h1.le hy) (ratio_den_pos hS h0.le h1.le hx)]
  have hR : ratio P y < ratio P x := ratio_strictAntiOn hS hx hy hxy
  have := mul_pos h0 (by linarith : (0 : ℝ) < 1 - θ)
  nlinarith [mul_lt_mul_of_pos_left hR this]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ(q) ≥ θ` for `0 < q ≤ q*` (as `u' ≥ c'`
there). -/
theorem theta_le_Theta (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q)
    (hqs : q ≤ P.qstar) : θ ≤ Theta P θ q := by
  have hR : 1 ≤ ratio P q := by
    rcases hqs.lt_or_eq with h | h
    · exact (one_lt_ratio hS hq h).le
    · rw [h, SteadyState.ratio_qstar hS]
  rw [Theta_eq_ratio hS hq, le_div_iff₀ (ratio_den_pos hS h0 h1 hq)]
  have := mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - θ)
  nlinarith [mul_le_mul_of_nonneg_left hR this]

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: on `[0, q*]`, `c(q) ≤ z_θ(q) ≤ u(q)`: both
participate. -/
theorem c_le_zN_le_u (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 ≤ q)
    (hqs : q ≤ P.qstar) : P.c q ≤ zN P θ q ∧ zN P θ q ≤ P.u q := by
  have hS0 : 0 ≤ P.surplus q := by
    unfold DMPrefs.surplus
    linarith [c_le_u_of_le_qstar hq hqs]
  rcases hq.lt_or_eq with h | h
  · have hm := Theta_mem hS h0 h1 h
    constructor
    · have := zN_sub_c θ q (P := P)
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Theta P θ q) hS0]
    · have := u_sub_zN θ q (P := P)
      nlinarith [mul_nonneg hm.1 hS0]
  · rw [← h, zN_zero, P.u_zero, P.c_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: for `θ ∈ (0, 1]`, `z_θ` is strictly
increasing on `[0, q*]` (derivative-free: `z_θ(y) − z_θ(x) = (1 − Θ(x))(u(y) − u(x)) +
Θ(x)(c(y) − c(x)) + (Θ(x) − Θ(y))(u(y) − c(y))`). -/
theorem zN_strictMonoOn (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictMonoOn (zN P θ) (Set.Icc 0 P.qstar) := by
  intro x hx y hy hxy
  have hy0 : 0 < y := hx.1.trans_lt hxy
  have hmy := Theta_mem hS h0.le h1 hy0
  have hpy := Theta_pos hS h0 h1 hy0
  rcases hx.1.lt_or_eq with hx0 | hx0
  · have hmx := Theta_mem hS h0.le h1 hx0
    have hpx := Theta_pos hS h0 h1 hx0
    have hΘ : Theta P θ y ≤ Theta P θ x := Theta_antitoneOn hS h0.le h1 hx0 hy0 hxy.le
    have hu := P.u_strictMonoOn (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy
    have hc := P.c_strictMonoOn (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy
    have hS0 : 0 ≤ P.u y - P.c y := by linarith [c_le_u_of_le_qstar hy.1 hy.2]
    have e : zN P θ y - zN P θ x = (1 - Theta P θ x) * (P.u y - P.u x) +
        Theta P θ x * (P.c y - P.c x) + (Theta P θ x - Theta P θ y) * (P.u y - P.c y) := by
      unfold zN
      ring
    have t1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Theta P θ x)
      (by linarith : (0 : ℝ) ≤ P.u y - P.u x)
    have t2 := mul_pos hpx (by linarith : (0 : ℝ) < P.c y - P.c x)
    have t3 := mul_nonneg (by linarith : (0 : ℝ) ≤ Theta P θ x - Theta P θ y) hS0
    linarith
  · rw [← hx0, zN_zero]
    unfold zN
    have := P.u_pos hy0
    have := P.c_pos hy0
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Theta P θ y) (P.u_pos hy0).le,
      mul_pos hpy (P.c_pos hy0)]

/-! ### Calculus of `Θ` and `z_θ` (second derivatives) -/

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ` is continuous at `q > 0` (second-derivative
mixin `C2Prefs`). -/
theorem Theta_continuousAt (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) : ContinuousAt (Theta P θ) q := by
  have hu := (hC.hasDerivAt_deriv_u q hq).continuousAt
  have hc := (hC.hasDerivAt_deriv_c q hq).continuousAt
  exact (continuousAt_const.mul hu).div
    ((continuousAt_const.mul hu).add (continuousAt_const.mul hc)) (Theta_den_pos hS h0 h1 hq).ne'

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: `z_θ` is continuous on `[0, q*]`. -/
theorem zN_continuousOn (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ContinuousOn (zN P θ) (Set.Icc 0 P.qstar) := by
  intro q hq
  rcases hq.1.lt_or_eq with hpos | h0q
  · have hu : ContinuousAt P.u q := P.u_continuousOn.continuousAt (Ici_mem_nhds hpos)
    have hc : ContinuousAt P.c q := P.c_continuousOn.continuousAt (Ici_mem_nhds hpos)
    have hT := Theta_continuousAt hS hC h0 h1 hpos
    exact (((continuousAt_const.sub hT).mul hu).add (hT.mul hc)).continuousWithinAt
  · subst h0q
    have hsub : Set.Icc 0 P.qstar ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
    have hu : Tendsto P.u (𝓝[Set.Icc 0 P.qstar] 0) (𝓝 0) := by
      have := (P.u_continuousOn 0 (Set.mem_Ici.mpr le_rfl)).mono hsub
      rw [ContinuousWithinAt, P.u_zero] at this
      exact this
    have hc : Tendsto P.c (𝓝[Set.Icc 0 P.qstar] 0) (𝓝 0) := by
      have := (P.c_continuousOn 0 (Set.mem_Ici.mpr le_rfl)).mono hsub
      rw [ContinuousWithinAt, P.c_zero] at this
      exact this
    rw [ContinuousWithinAt, zN_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc hu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (c_le_zN_le_u hS h0 h1 hx.1 hx.2).1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (c_le_zN_le_u hS h0 h1 hx.1 hx.2).2

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: the derivative of `Θ` (quotient rule). -/
noncomputable def dTheta (P : DMPrefs) (hC : C2Prefs P) (θ q : ℝ) : ℝ :=
  (θ * hC.u2 q * (θ * deriv P.u q + (1 - θ) * deriv P.c q) -
    θ * deriv P.u q * (θ * hC.u2 q + (1 - θ) * hC.c2 q)) /
      (θ * deriv P.u q + (1 - θ) * deriv P.c q) ^ 2

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ` is differentiable at `q > 0` with derivative
`dTheta`. -/
theorem hasDerivAt_Theta (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) : HasDerivAt (Theta P θ) (dTheta P hC θ q) q := by
  have hu := hC.hasDerivAt_deriv_u q hq
  have hc := hC.hasDerivAt_deriv_c q hq
  exact (hu.const_mul θ).div ((hu.const_mul θ).add (hc.const_mul (1 - θ)))
    (Theta_den_pos hS h0 h1 hq).ne'

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ'(q) = θ(1 − θ)(u''c' − u'c'')/(θu' + (1 − θ)c')²`.
-/
theorem dTheta_eq (hC : C2Prefs P) (θ q : ℝ) :
    dTheta P hC θ q = θ * (1 - θ) * (hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q) /
      (θ * deriv P.u q + (1 - θ) * deriv P.c q) ^ 2 := by
  unfold dTheta
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ' ≤ 0` for `θ ∈ [0, 1]`. -/
theorem dTheta_nonpos (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) : dTheta P hC θ q ≤ 0 := by
  rw [dTheta_eq]
  have hnum : hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q < 0 := by
    have := mul_neg_of_neg_of_pos (hC.u2_neg q hq) (hS.deriv_c_pos hq)
    have := mul_nonneg (hS.deriv_u_pos hq).le (hC.c2_nonneg hS hq)
    linarith
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 (by linarith)) hnum.le

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "`Θ'(q) < 0` for all `q`", for `θ ∈ (0, 1)`. -/
theorem dTheta_neg (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) {q : ℝ}
    (hq : 0 < q) : dTheta P hC θ q < 0 := by
  rw [dTheta_eq]
  have hnum : hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q < 0 := by
    have := mul_neg_of_neg_of_pos (hC.u2_neg q hq) (hS.deriv_c_pos hq)
    have := mul_nonneg (hS.deriv_u_pos hq).le (hC.c2_nonneg hS hq)
    linarith
  have hd := Theta_den_pos hS h0.le h1.le hq
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos h0 (by linarith)) hnum)
    (by positivity)

/-- Nosal and Rocheteau (2011), Ch 4, (4.32)–(4.33), pp. 81–82: the derivative of `z_θ`,
`u' − Θ'(u − c) − Θ(u' − c')`. -/
noncomputable def dzN (P : DMPrefs) (hC : C2Prefs P) (θ q : ℝ) : ℝ :=
  deriv P.u q - (dTheta P hC θ q * P.surplus q + Theta P θ q * (deriv P.u q - deriv P.c q))

/-- Nosal and Rocheteau (2011), Ch 4, (4.32), p. 81: `z_θ` is differentiable at `q > 0` with
derivative `dzN`. -/
theorem hasDerivAt_zN (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) : HasDerivAt (zN P θ) (dzN P hC θ q) q := by
  have hu := (hS.u_differentiableAt q hq).hasDerivAt
  have hc := (hS.c_differentiableAt q hq).hasDerivAt
  have hsur : HasDerivAt P.surplus (deriv P.u q - deriv P.c q) q := hu.sub hc
  have h := hu.sub ((hasDerivAt_Theta hS hC h0 h1 hq).mul hsur)
  have he : zN P θ = fun x => P.u x - Theta P θ x * P.surplus x :=
    funext fun x => by rw [← u_sub_zN]; ring
  rw [he]
  exact h

/-- Nosal and Rocheteau (2011), Ch 4, (4.32), p. 81: `z_θ'(q) > 0` on `(0, q*]` for
`θ ∈ [0, 1]`. -/
theorem dzN_pos (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) (hqs : q ≤ P.qstar) : 0 < dzN P hC θ q := by
  have hm := Theta_mem hS h0 h1 hq
  have hu := hS.deriv_u_pos hq
  have hc := hS.deriv_c_pos hq
  have hd := dTheta_nonpos hS hC h0 h1 hq
  have hS0 : 0 ≤ P.surplus q := by
    unfold DMPrefs.surplus
    linarith [c_le_u_of_le_qstar hq.le hqs]
  unfold dzN
  have t1 := mul_nonpos_of_nonpos_of_nonneg hd hS0
  have t2 : 0 < (1 - Theta P θ q) * deriv P.u q + Theta P θ q * deriv P.c q := by
    rcases hm.1.lt_or_eq with h | h
    · have := mul_pos h hc
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Theta P θ q) hu.le
      linarith
    · rw [← h]
      simpa using hu
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `z_θ'(q*) = u'(q*) − Θ'(q*)(u(q*) − c(q*))`. -/
theorem dzN_qstar (hS : P.Smooth) (hC : C2Prefs P) (θ : ℝ) :
    dzN P hC θ P.qstar = deriv P.u P.qstar - dTheta P hC θ P.qstar * P.surplus P.qstar := by
  unfold dzN
  rw [hS.deriv_u_qstar]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "`z_θ'(q*) > u'(q*)`" for `θ ∈ (0, 1)`. -/
theorem deriv_u_lt_dzN_qstar (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) :
    deriv P.u P.qstar < dzN P hC θ P.qstar := by
  rw [dzN_qstar hS hC]
  have := mul_neg_of_neg_of_pos (dTheta_neg hS hC h0 h1 P.qstar_pos) P.surplus_qstar_pos
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: the buyer's surplus `u − z_θ` has derivative
`Θ'(q*)(u(q*) − c(q*)) < 0` at `q*` (for `θ ∈ (0, 1)`). -/
theorem hasDerivAt_nashSurplus_qstar (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : HasDerivAt (fun q => P.u q - zN P θ q)
      (dTheta P hC θ P.qstar * P.surplus P.qstar) P.qstar := by
  have h := ((hS.u_differentiableAt _ P.qstar_pos).hasDerivAt).sub
    (hasDerivAt_zN hS hC h0 h1 P.qstar_pos)
  rw [dzN_qstar hS hC] at h
  convert h using 1
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 82 (local sign of a derivative): if `F'(x) = D < 0`,
then for some `ε > 0`, `F(y) > F(x)` on `(x − ε, x)` and `F(y) < F(x)` on `(x, x + ε)`. -/
theorem locally_decreasing_of_hasDerivAt_neg {F : ℝ → ℝ} {D x : ℝ} (hF : HasDerivAt F D x)
    (hD : D < 0) : ∃ ε > 0, (∀ y ∈ Set.Ioo (x - ε) x, F x < F y) ∧
      (∀ y ∈ Set.Ioo x (x + ε), F y < F x) := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hF
  have hev : ∀ᶠ y in 𝓝[≠] x, slope F x y < 0 := ht.eventually (Iio_mem_nhds hD)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, h⟩ := hev
  refine ⟨ε, hε, fun y hy => ?_, fun y hy => ?_⟩
  · have hd : dist y x < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    have hs := h hd (show y ∈ ({x} : Set ℝ)ᶜ from fun h' => by
      rw [Set.mem_singleton_iff] at h'; linarith [hy.2])
    rw [slope_def_field] at hs
    have := (div_neg_iff.mp hs)
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith [hy.2]
  · have hd : dist y x < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    have hs := h hd (show y ∈ ({x} : Set ℝ)ᶜ from fun h' => by
      rw [Set.mem_singleton_iff] at h'; linarith [hy.1])
    rw [slope_def_field] at hs
    have := (div_neg_iff.mp hs)
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith [hy.1]
    · linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "as `q` approaches `q*`, the buyer's surplus,
`u(q) − z_θ(q)`, falls": for `θ ∈ (0, 1)` the buyer's surplus is larger just below `q*` and
smaller just above `q*` than at `q*`. -/
theorem nashSurplus_locally_decreasing (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ)
    (h1 : θ < 1) : ∃ ε > 0,
      (∀ q ∈ Set.Ioo (P.qstar - ε) P.qstar,
        P.u P.qstar - zN P θ P.qstar < P.u q - zN P θ q) ∧
      (∀ q ∈ Set.Ioo P.qstar (P.qstar + ε), P.u q - zN P θ q < P.u P.qstar - zN P θ P.qstar) :=
  locally_decreasing_of_hasDerivAt_neg (hasDerivAt_nashSurplus_qstar hS hC h0.le h1.le)
    (mul_neg_of_neg_of_pos (dTheta_neg hS hC h0 h1 P.qstar_pos) P.surplus_qstar_pos)

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: for `θ ∈ (0, 1)` the buyer's Nash surplus
`Θ (u − c)` is strictly decreasing on `[q*, q̄]` (derivative-free). -/
theorem nashSurplus_strictAntiOn (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) :
    StrictAntiOn (fun q => P.u q - zN P θ q) (Set.Icc P.qstar P.qbar) := by
  intro x hx y hy hxy
  simp only [u_sub_zN]
  have hx0 : 0 < x := P.qstar_pos.trans_le hx.1
  have hy0 : 0 < y := hx0.trans hxy
  have hΘ := Theta_strictAntiOn hS h0 h1 hx0 hy0 hxy
  have hpy := Theta_pos hS h0 h1.le hy0
  have hSx : 0 < P.surplus x := P.surplus_pos hx0 (hxy.trans_le hy.2)
  have hSy : 0 ≤ P.surplus y := by
    rcases hy.2.lt_or_eq with h | h
    · exact (P.surplus_pos hy0 h).le
    · rw [h, P.surplus_qbar]
  have hSxy : P.surplus y ≤ P.surplus x :=
    P.surplus_strictAntiOn.antitoneOn hx.1 (hx.1.trans hxy.le) hxy.le
  have := mul_le_mul_of_nonneg_left hSxy hpy.le
  have := mul_lt_mul_of_pos_right hΘ hSx
  linarith

/-! ### The Nash solution as a trading protocol -/

variable (P) in
/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: the Nash quantity bought with real
balances `z`: `q*` if `z ≥ z_θ(q*)`, `z_θ⁻¹(z)` otherwise. -/
noncomputable def qN (θ z : ℝ) : ℝ := invQ (zN P θ) P.qstar z

variable (P) in
/-- Nosal and Rocheteau (2011), Ch 4, (4.29)–(4.30), p. 81: the buyer's surplus under Nash
bargaining, `u(q(z)) − z_θ(q(z))`. -/
noncomputable def nashSb (θ z : ℝ) : ℝ := P.u (qN P θ z) - zN P θ (qN P θ z)

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: `0 ≤ q(z) ≤ q*`. -/
theorem qN_mem (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) (z : ℝ) :
    qN P θ z ∈ Set.Icc 0 P.qstar :=
  invQ_mem P.qstar_pos (zN_continuousOn hS hC h0.le h1) (zN_zero θ) z

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: the payment is
`z_θ(q(z)) = min(z, z_θ(q*))` for `z ≥ 0`. -/
theorem zN_qN (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    zN P θ (qN P θ z) = min z (zN P θ P.qstar) := by
  have hpos : 0 < zN P θ P.qstar := by
    have := zN_strictMonoOn hS h0 h1 ⟨le_rfl, P.qstar_pos.le⟩ ⟨P.qstar_pos.le, le_rfl⟩
      P.qstar_pos
    rwa [zN_zero] at this
  rw [qN, f_invQ P.qstar_pos (zN_strictMonoOn hS h0 h1) (zN_continuousOn hS hC h0.le h1)
    (zN_zero θ), max_eq_right (le_min hz hpos.le)]

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: `q(z) = q*` for `z ≥ z_θ(q*) = φ m*`. -/
theorem qN_of_le (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : zN P θ P.qstar ≤ z) : qN P θ z = P.qstar :=
  invQ_of_le P.qstar_pos (zN_strictMonoOn hS h0 h1) (zN_zero θ) hz

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: `q(z_θ(q)) = q` for `q ∈ [0, q*]`. -/
theorem qN_zN (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : q ∈ Set.Icc 0 P.qstar) : qN P θ (zN P θ q) = q :=
  invQ_f P.qstar_pos (zN_strictMonoOn hS h0 h1) (zN_continuousOn hS hC h0.le h1) (zN_zero θ) hq

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: `q(z)` is nondecreasing and continuous. -/
theorem qN_monotone_continuous (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    Monotone (qN P θ) ∧ Continuous (qN P θ) :=
  ⟨invQ_monotone P.qstar_pos (zN_strictMonoOn hS h0 h1) (zN_continuousOn hS hC h0.le h1)
      (zN_zero θ),
    invQ_continuous P.qstar_pos (zN_strictMonoOn hS h0 h1) (zN_continuousOn hS hC h0.le h1)
      (zN_zero θ)⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: `q(z)` is strictly increasing on
`[0, z_θ(q*)]`. -/
theorem qN_strictMonoOn (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictMonoOn (qN P θ) (Set.Icc 0 (zN P θ P.qstar)) :=
  invQ_strictMonoOn P.qstar_pos (zN_strictMonoOn hS h0 h1) (zN_continuousOn hS hC h0.le h1)
    (zN_zero θ)

/-- Nosal and Rocheteau (2011), Ch 4, (4.26)–(4.28), pp. 79–80: generalised Nash bargaining with
the liquidity constraint as a `TradingProtocol`, for every `θ ∈ (0, 1]`. -/
noncomputable def nash (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    TradingProtocol P where
  q := qN P θ
  d z := zN P θ (qN P θ z)
  q_nonneg z _ := (qN_mem hS hC h0 h1 z).1
  d_le _ hz := by rw [zN_qN hS hC h0 h1 hz]; exact min_le_left _ _
  seller_ir z _ := (c_le_zN_le_u hS h0.le h1 (qN_mem hS hC h0 h1 z).1 (qN_mem hS hC h0 h1 z).2).1
  buyer_ir z _ := (c_le_zN_le_u hS h0.le h1 (qN_mem hS hC h0 h1 z).1 (qN_mem hS hC h0 h1 z).2).2

/-- Nosal and Rocheteau (2011), Ch 4, (4.30), p. 81: the buyer's surplus of `nash` is
`nashSb`. -/
theorem nash_Sb (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) (z : ℝ) :
    (nash hS hC h0 h1).Sb z = nashSb P θ z := rfl

/-- Nosal and Rocheteau (2011), Ch 4, (4.33), p. 82: the Nash buyer surplus is
`Θ(q(z)) (u − c)(q(z))`. -/
theorem nashSb_eq (θ z : ℝ) : nashSb P θ z = Theta P θ (qN P θ z) * P.surplus (qN P θ z) :=
  u_sub_zN θ _

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: the Nash protocol is satiated at
`z_θ(q*) = φ m*`. -/
theorem nash_satiates (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    (nash hS hC h0 h1).SatiatesAt (zN P θ P.qstar) := fun z hz => by
  change qN P θ z = P.qstar ∧ zN P θ (qN P θ z) = zN P θ (qN P θ (zN P θ P.qstar))
  rw [qN_of_le hS h0 h1 hz, qN_of_le hS h0 h1 le_rfl]
  exact ⟨rfl, rfl⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: the Nash terms of trade are monotone and
continuous in real balances. -/
theorem nash_qMonotone_termsContinuous (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ)
    (h1 : θ ≤ 1) : (nash hS hC h0 h1).QMonotone ∧ (nash hS hC h0 h1).TermsContinuous := by
  obtain ⟨hm, hc⟩ := qN_monotone_continuous hS hC h0 h1
  refine ⟨hm.monotoneOn _, hc.continuousOn, ?_⟩
  exact (zN_continuousOn hS hC h0.le h1).comp hc.continuousOn fun z _ => qN_mem hS hC h0 h1 z

/-- Nosal and Rocheteau (2011), Ch 4, p. 81 and Ch 2, p. 36: for `θ = 1` the Nash quantity is
the take-it-or-leave-it quantity. -/
theorem qN_one (hS : P.Smooth) (hC : C2Prefs P) {z : ℝ} (hz : 0 ≤ z) : qN P 1 z = tq P z := by
  have hm := qN_mem hS hC one_pos le_rfl z
  have hzq : zN P 1 P.qstar = P.c P.qstar := zN_theta_one hS P.qstar_pos.le
  rcases le_or_gt (P.c P.qstar) z with h | h
  · rw [qN_of_le hS one_pos le_rfl (by rw [hzq]; exact h), tq_of_le h]
  · rw [tq_of_lt h]
    have hc := zN_qN hS hC one_pos le_rfl hz
    rw [hzq, min_eq_left h.le, zN_theta_one hS hm.1] at hc
    rw [← P.cinv_c hm.1, hc]

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: for `θ = 1` the Nash surplus is the
take-it-or-leave-it surplus `TakeItOrLeaveIt.tS` on `[0, ∞)`. -/
theorem nashSb_one (hS : P.Smooth) (hC : C2Prefs P) {z : ℝ} (hz : 0 ≤ z) :
    nashSb P 1 z = tS P z := by
  rw [nashSb, qN_one hS hC hz, zN_theta_one hS (tq_nonneg z)]
  rfl

/-! ### The Nash bargaining problem with `d ≤ m` (4.26)–(4.27) -/

variable (P) in
/-- Nosal and Rocheteau (2011), Ch 4, (4.26), p. 79: the constraints of the Nash problem with real
balances `z`: participation of both (`IRFeasible`) and the liquidity constraint `y ≤ z`. -/
def NashFeasible (z q y : ℝ) : Prop := IRFeasible P q y ∧ y ≤ z

variable (P) in
/-- Nosal and Rocheteau (2011), Ch 4, (4.27), p. 80: the log Nash product
`θ ln(u(q) − y) + (1 − θ) ln(y − c(q))`. -/
noncomputable def logNash (θ q y : ℝ) : ℝ :=
  θ * Real.log (P.u q - y) + (1 - θ) * Real.log (y - P.c q)

/-- Nosal and Rocheteau (2011), Ch 4, (4.26)–(4.27), p. 80: where both surpluses are positive the
Nash product is `exp` of the log Nash product. -/
theorem nashProduct_eq_exp {q y : ℝ} (ha : 0 < P.u q - y) (hb : 0 < y - P.c q) :
    nashProduct P θ q y = Real.exp (logNash P θ q y) := by
  unfold nashProduct logNash
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add]
  ring_nf

/-- Nosal and Rocheteau (2011), Ch 4, (4.27)–(4.28), p. 80: the first-order condition in `q`
of (4.27) holds at `y = z_θ(q)`: `θ u'(q)(z − c(q)) = (1 − θ) c'(q)(u(q) − z)`. -/
theorem foc_428 (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    θ * deriv P.u q * (zN P θ q - P.c q) = (1 - θ) * deriv P.c q * (P.u q - zN P θ q) := by
  rw [u_sub_zN, zN_sub_c]
  have hd := (Theta_den_pos hS h0 h1 hq).ne'
  unfold Theta
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.26)–(4.28), p. 80 (the key step): for `θ ∈ (0, 1)`,
`0 < q₀ < q*` and `z = z_θ(q₀)`, every `(q, y)` with positive surpluses and `y ≤ z` has a log
Nash product at most that of `(q₀, z)`. Proof: along the segment from `(q₀, z)` to `(q, y)` the
log Nash product is above its chord (concavity of `u`, `−c`, `log`), and its derivative at
`(q₀, z)` is `(y − z)((1 − θ)/(z − c) − θ/(u − z)) ≤ 0` by (4.28) and `Θ(q₀) ≥ θ`. -/
theorem logNash_le (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hqs : q₀ < P.qstar) {q y : ℝ} (hq : 0 ≤ q) (ha : 0 < P.u q - y) (hb : 0 < y - P.c q)
    (hy : y ≤ zN P θ q₀) : logNash P θ q y ≤ logNash P θ q₀ (zN P θ q₀) := by
  set z := zN P θ q₀ with hz
  have hS0 : 0 < P.surplus q₀ := P.surplus_pos hq₀ (hqs.trans P.qstar_lt_qbar)
  have hΘ0 := Theta_pos hS h0 h1.le hq₀
  have hΘ1 := Theta_lt_one hS h0.le h1 hq₀
  have ha0 : 0 < P.u q₀ - z := by rw [hz, u_sub_zN]; positivity
  have hb0 : 0 < z - P.c q₀ := by
    rw [hz, zN_sub_c]
    exact mul_pos (by linarith) hS0
  set g : ℝ → ℝ := fun t => logNash P θ (q₀ + t * (q - q₀)) (z + t * (y - z)) with hg
  have hg0 : g 0 = logNash P θ q₀ z := by
    change logNash P θ (q₀ + 0 * (q - q₀)) (z + 0 * (y - z)) = _
    simp only [zero_mul, add_zero]
  have hg1 : g 1 = logNash P θ q y := by
    change logNash P θ (q₀ + 1 * (q - q₀)) (z + 1 * (y - z)) = _
    simp only [one_mul, add_sub_cancel]
  -- the chord inequality
  have hchord : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (1 - t) * g 0 + t * g 1 ≤ g t := by
    intro t ht
    have ht0 : 0 ≤ 1 - t := by linarith [ht.2]
    have hqt : q₀ + t * (q - q₀) = (1 - t) * q₀ + t * q := by ring
    have hyt : z + t * (y - z) = (1 - t) * z + t * y := by ring
    have hu := P.u_strictConcaveOn.concaveOn.2 (Set.mem_Ici.mpr hq₀.le) (Set.mem_Ici.mpr hq)
      ht0 ht.1.le (by ring)
    have hc := P.c_convexOn.2 (Set.mem_Ici.mpr hq₀.le) (Set.mem_Ici.mpr hq) ht0 ht.1.le
      (by ring)
    simp only [smul_eq_mul] at hu hc
    have hA : (1 - t) * (P.u q₀ - z) + t * (P.u q - y) ≤
        P.u (q₀ + t * (q - q₀)) - (z + t * (y - z)) := by rw [hqt, hyt]; linarith
    have hB : (1 - t) * (z - P.c q₀) + t * (y - P.c q) ≤
        z + t * (y - z) - P.c (q₀ + t * (q - q₀)) := by rw [hqt, hyt]; linarith
    have hApos : 0 < (1 - t) * (P.u q₀ - z) + t * (P.u q - y) := by
      have := mul_pos ht.1 ha
      have := mul_nonneg ht0 ha0.le
      linarith
    have hBpos : 0 < (1 - t) * (z - P.c q₀) + t * (y - P.c q) := by
      have := mul_pos ht.1 hb
      have := mul_nonneg ht0 hb0.le
      linarith
    have hlA := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr ha0) (Set.mem_Ioi.mpr ha)
      ht0 ht.1.le (by ring)
    have hlB := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hb0) (Set.mem_Ioi.mpr hb)
      ht0 ht.1.le (by ring)
    simp only [smul_eq_mul] at hlA hlB
    have hlA' := hlA.trans (Real.log_le_log hApos hA)
    have hlB' := hlB.trans (Real.log_le_log hBpos hB)
    rw [hg0, hg1]
    change (1 - t) * logNash P θ q₀ z + t * logNash P θ q y ≤
      logNash P θ (q₀ + t * (q - q₀)) (z + t * (y - z))
    unfold logNash
    nlinarith [mul_le_mul_of_nonneg_left hlA' h0.le,
      mul_le_mul_of_nonneg_left hlB' (by linarith : (0 : ℝ) ≤ 1 - θ)]
  -- the derivative at `t = 0`
  have hφ : HasDerivAt (fun t : ℝ => q₀ + t * (q - q₀)) (q - q₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (q - q₀)).const_add q₀
  have hψ : HasDerivAt (fun t : ℝ => z + t * (y - z)) (y - z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - z)).const_add z
  have hu' : HasDerivAt P.u (deriv P.u q₀) ((fun t : ℝ => q₀ + t * (q - q₀)) 0) := by
    simp only [zero_mul, add_zero]
    exact (hS.u_differentiableAt q₀ hq₀).hasDerivAt
  have hc' : HasDerivAt P.c (deriv P.c q₀) ((fun t : ℝ => q₀ + t * (q - q₀)) 0) := by
    simp only [zero_mul, add_zero]
    exact (hS.c_differentiableAt q₀ hq₀).hasDerivAt
  have hA' := (hu'.comp 0 hφ).sub hψ
  have hB' := hψ.sub (hc'.comp 0 hφ)
  have hlA := hA'.log (by
    simp only [Pi.sub_apply, Function.comp_apply, zero_mul, add_zero]; exact ha0.ne')
  have hlB := hB'.log (by
    simp only [Pi.sub_apply, Function.comp_apply, zero_mul, add_zero]; exact hb0.ne')
  have hgd := (hlA.const_mul θ).add (hlB.const_mul (1 - θ))
  simp only [Pi.sub_apply, Function.comp_apply, zero_mul, add_zero] at hgd
  set D := θ * ((deriv P.u q₀ * (q - q₀) - (y - z)) / (P.u q₀ - z)) +
    (1 - θ) * ((y - z - deriv P.c q₀ * (q - q₀)) / (z - P.c q₀)) with hD
  -- the derivative is nonpositive
  have hfoc := foc_428 hS h0.le h1.le hq₀
  rw [← hz] at hfoc
  have hwedge : θ * (z - P.c q₀) ≤ (1 - θ) * (P.u q₀ - z) := by
    rw [hz, u_sub_zN, zN_sub_c]
    have := theta_le_Theta hS h0.le h1.le hq₀ hqs.le
    nlinarith [mul_le_mul_of_nonneg_right this hS0.le]
  have hDle : D ≤ 0 := by
    have e : D = ((q - q₀) * (θ * deriv P.u q₀ * (z - P.c q₀) -
        (1 - θ) * deriv P.c q₀ * (P.u q₀ - z)) +
        (y - z) * ((1 - θ) * (P.u q₀ - z) - θ * (z - P.c q₀))) /
          ((P.u q₀ - z) * (z - P.c q₀)) := by
      rw [hD]
      field_simp
      ring
    rw [e, hfoc, sub_self, mul_zero, zero_add]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_pos ha0 hb0).le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  -- conclude from the chord inequality and the derivative
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hgd).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => ht.ne'))
  have hge : g 1 - g 0 ≤ D := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hc := hchord t ⟨ht.1, ht.2.le⟩
    rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
    change (g 1 - g 0) * t ≤ g t - g 0
    linarith
  rw [← hg1, ← hg0]
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.26)–(4.28), p. 80: strict version of `logNash_le`:
equality only at `(q₀, z_θ(q₀))` (strict concavity of `u` and `log`). -/
theorem logNash_lt (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hqs : q₀ < P.qstar) {q y : ℝ} (hq : 0 ≤ q) (ha : 0 < P.u q - y) (hb : 0 < y - P.c q)
    (hy : y ≤ zN P θ q₀) (hne : q ≠ q₀ ∨ y ≠ zN P θ q₀) :
    logNash P θ q y < logNash P θ q₀ (zN P θ q₀) := by
  set z := zN P θ q₀ with hz
  have hS0 : 0 < P.surplus q₀ := P.surplus_pos hq₀ (hqs.trans P.qstar_lt_qbar)
  have ha0 : 0 < P.u q₀ - z := by
    rw [hz, u_sub_zN]
    exact mul_pos (Theta_pos hS h0 h1.le hq₀) hS0
  have hb0 : 0 < z - P.c q₀ := by
    rw [hz, zN_sub_c]
    exact mul_pos (by linarith [Theta_lt_one hS h0.le h1 hq₀]) hS0
  have hu := P.u_strictConcaveOn.concaveOn.2 (Set.mem_Ici.mpr hq₀.le) (Set.mem_Ici.mpr hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hc := P.c_convexOn.2 (Set.mem_Ici.mpr hq₀.le) (Set.mem_Ici.mpr hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hu hc
  have hqm : 0 ≤ (1 / 2 * q₀ + 1 / 2 * q) := by positivity
  have hAm : (1 / 2) * (P.u q₀ - z) + (1 / 2) * (P.u q - y) ≤
      P.u (1 / 2 * q₀ + 1 / 2 * q) - (1 / 2 * z + 1 / 2 * y) := by linarith
  have hBm : (1 / 2) * (z - P.c q₀) + (1 / 2) * (y - P.c q) ≤
      (1 / 2 * z + 1 / 2 * y) - P.c (1 / 2 * q₀ + 1 / 2 * q) := by linarith
  have hAmp : 0 < (1 / 2) * (P.u q₀ - z) + (1 / 2) * (P.u q - y) := by positivity
  have hBmp : 0 < (1 / 2) * (z - P.c q₀) + (1 / 2) * (y - P.c q) := by positivity
  have hweak := logNash_le hS h0 h1 hq₀ hqs hqm (by linarith) (by linarith)
    (by linarith : (1 / 2 * z + 1 / 2 * y) ≤ z)
  rw [← hz] at hweak
  -- the strict midpoint inequality for the `θ ln (u − y)` term
  have hstrict : (1 / 2) * Real.log (P.u q₀ - z) + (1 / 2) * Real.log (P.u q - y) <
      Real.log (P.u (1 / 2 * q₀ + 1 / 2 * q) - (1 / 2 * z + 1 / 2 * y)) := by
    by_cases hqq : q = q₀
    · have hyne : y ≠ z := by
        rcases hne with h | h
        · exact absurd hqq h
        · exact h
      have hane : P.u q₀ - z ≠ P.u q - y := by
        rw [hqq]
        intro h
        exact hyne (by linarith)
      have hl := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr ha0) (Set.mem_Ioi.mpr ha) hane
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hl
      exact hl.trans_le (Real.log_le_log hAmp hAm)
    · have hus := P.u_strictConcaveOn.2 (Set.mem_Ici.mpr hq₀.le) (Set.mem_Ici.mpr hq)
        (Ne.symm hqq) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul] at hus
      have hlt : (1 / 2) * (P.u q₀ - z) + (1 / 2) * (P.u q - y) <
          P.u (1 / 2 * q₀ + 1 / 2 * q) - (1 / 2 * z + 1 / 2 * y) := by linarith
      have hl := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr ha0) (Set.mem_Ioi.mpr ha)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hl
      exact hl.trans_lt (Real.log_lt_log hAmp hlt)
  have hlB := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hb0) (Set.mem_Ioi.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlB
  have hlB' := hlB.trans (Real.log_le_log hBmp hBm)
  unfold logNash at hweak ⊢
  nlinarith [mul_lt_mul_of_pos_left hstrict h0,
    mul_le_mul_of_nonneg_left hlB' (by linarith : (0 : ℝ) ≤ 1 - θ)]

/-- Nosal and Rocheteau (2011), Ch 4, (4.26)–(4.28), pp. 79–80 (T4.15): for `θ ∈ (0, 1)` and real
balances `z ≥ 0`, `(q(z), z_θ(q(z)))` is feasible and maximises the generalised Nash product over
the participation set with `y ≤ z`, and it is the unique maximiser. -/
theorem nash_isMaxOn (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) {z : ℝ}
    (hz : 0 ≤ z) :
    NashFeasible P z (qN P θ z) (zN P θ (qN P θ z)) ∧
      ∀ q y, NashFeasible P z q y →
        nashProduct P θ q y ≤ nashProduct P θ (qN P θ z) (zN P θ (qN P θ z)) ∧
        (nashProduct P θ q y = nashProduct P θ (qN P θ z) (zN P θ (qN P θ z)) →
          q = qN P θ z ∧ y = zN P θ (qN P θ z)) := by
  have hm := qN_mem hS hC h0 h1.le z
  have hcu := c_le_zN_le_u hS h0.le h1.le hm.1 hm.2
  have hfeas : NashFeasible P z (qN P θ z) (zN P θ (qN P θ z)) :=
    ⟨⟨hm.1, hcu.2, hcu.1⟩, by rw [zN_qN hS hC h0 h1.le hz]; exact min_le_left _ _⟩
  refine ⟨hfeas, fun q y hf => ?_⟩
  obtain ⟨⟨hq, hyu, hcy⟩, hyz⟩ := hf
  rcases le_or_gt (zN P θ P.qstar) z with hzb | hzb
  · -- the liquidity constraint is slack: the unconstrained solution `(q*, m*)`
    rw [qN_of_le hS h0 h1.le hzb, zN_qstar hS]
    exact ⟨nashProduct_le P h0.le h1.le ⟨hq, hyu, hcy⟩,
      fun he => (nashProduct_eq_max_iff P h0.le h1.le ⟨hq, hyu, hcy⟩).mp he⟩
  rcases hz.lt_or_eq with hzpos | hz0
  · -- the liquidity constraint binds
    have hzq : zN P θ (qN P θ z) = z := by rw [zN_qN hS hC h0 h1.le hz, min_eq_left hzb.le]
    have hq0 : 0 < qN P θ z := by
      rcases hm.1.lt_or_eq with h | h
      · exact h
      · rw [← h, zN_zero] at hzq
        linarith
    have hqs : qN P θ z < P.qstar := by
      rcases hm.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hzq
        linarith
    rw [hzq]
    have hpos := hzq ▸ (show 0 < P.u (qN P θ z) - zN P θ (qN P θ z) by
      rw [u_sub_zN]
      exact mul_pos (Theta_pos hS h0 h1.le hq0) (P.surplus_pos hq0 (hqs.trans P.qstar_lt_qbar)))
    have hpos' : 0 < z - P.c (qN P θ z) := by
      have e : z - P.c (qN P θ z) = zN P θ (qN P θ z) - P.c (qN P θ z) := by rw [hzq]
      rw [e, zN_sub_c]
      exact mul_pos (by linarith [Theta_lt_one hS h0.le h1 hq0])
        (P.surplus_pos hq0 (hqs.trans P.qstar_lt_qbar))
    rw [nashProduct_eq_exp hpos hpos']
    have hyz' : y ≤ zN P θ (qN P θ z) := by rw [hzq]; exact hyz
    rcases (sub_nonneg.mpr hyu).lt_or_eq with ha | ha
    · rcases (sub_nonneg.mpr hcy).lt_or_eq with hb | hb
      · rw [nashProduct_eq_exp ha hb]
        have hle := logNash_le hS h0 h1 hq0 hqs hq ha hb hyz'
        rw [hzq] at hle
        refine ⟨Real.exp_le_exp.mpr hle, fun he => ?_⟩
        by_contra hne
        have hne' : q ≠ qN P θ z ∨ y ≠ zN P θ (qN P θ z) := by
          rw [hzq]
          by_cases hqq : q = qN P θ z
          · exact Or.inr fun hy' => hne ⟨hqq, hy'⟩
          · exact Or.inl hqq
        have hlt := logNash_lt hS h0 h1 hq0 hqs hq ha hb hyz' hne'
        rw [hzq] at hlt
        exact absurd (Real.exp_injective he) (ne_of_lt hlt)
      · have h0' : nashProduct P θ q y = 0 := by
          unfold nashProduct
          rw [← hb, Real.zero_rpow (by linarith), mul_zero]
        rw [h0']
        exact ⟨(Real.exp_pos _).le, fun he => absurd he.symm (Real.exp_pos _).ne'⟩
    · have h0' : nashProduct P θ q y = 0 := by
        unfold nashProduct
        rw [← ha, Real.zero_rpow h0.ne', zero_mul]
      rw [h0']
      exact ⟨(Real.exp_pos _).le, fun he => absurd he.symm (Real.exp_pos _).ne'⟩
  · -- `z = 0`: the only feasible agreement is no trade
    subst hz0
    have hy0 : y = 0 := le_antisymm hyz ((P.c_nonneg hq).trans hcy)
    have hq0 : q = 0 := by
      by_contra hne
      have := P.c_pos (lt_of_le_of_ne hq (Ne.symm hne))
      linarith
    have hqN : qN P θ 0 = 0 := by simp only [qN, invQ, le_refl, ↓reduceIte]
    rw [hqN, zN_zero, hq0, hy0]
    exact ⟨le_rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: "if `m < m*`, then the constraint `d ≤ m` binds,
meaning `d = m`", and then `φ m = z_θ(q)` (4.28); if `m ≥ m*` the solution is `(q*, m*)`. -/
theorem nash_binds (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : 0 ≤ z) :
    (z < zN P θ P.qstar → zN P θ (qN P θ z) = z) ∧
      (zN P θ P.qstar ≤ z → qN P θ z = P.qstar ∧ zN P θ (qN P θ z) = nashPayment P θ) := by
  refine ⟨fun h => by rw [zN_qN hS hC h0 h1 hz, min_eq_left h.le], fun h => ?_⟩
  rw [qN_of_le hS h0 h1 h, zN_qstar hS]
  exact ⟨rfl, rfl⟩

end NosalRocheteau.MoneyInEquilibrium.NashLiquidity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Money demand under generalised Nash bargaining: nonmonotonicity

Nosal and Rocheteau (2011), Chapter 4, Section 4.2.2, pp. 80–82, eqs. (4.29)–(4.33).

The buyer's money choice (4.30) is `max_{z ≥ 0} −r z + σ S_b(z)` with the Nash buyer surplus
`S_b = NashLiquidity.nashSb`; in terms of `q` it is (4.31)
`max_{q ∈ [0, q*]} −r z_θ(q) + σ (u(q) − z_θ(q))` (`nashObj`).

* **Existence** by compactness: (4.31) has a maximiser on `[0, q*]` for every `θ ∈ [0, 1]`,
  `σ`, `r` (`nashObj_exists`), and (4.30) has one for `r ≥ 0` (`exists_isMaxOn_demand`).
  For `r > 0`, `z` solves (4.30) iff `z ≤ z_θ(q*)` and `q(z)` solves (4.31)
  (`isMaxOn_demand_iff`).
* **(4.32)**: an interior maximiser satisfies `u'(q)/z_θ'(q) = 1 + r/σ` (`foc_432`). For
  `θ = 1`, (4.32) is the steady-state condition (4.17), `u'/c' = 1 + r/σ`, and its unique root
  is `SteadyState.qss` (`foc_one_iff`). **Printed error 1 (p. 81):** the book says the solution
  of (4.32) "coincides with (4.16)"; (4.16) is the nonstationary difference equation, the
  intended reference is the steady-state condition (4.17).
* **Nonmonotonicity**: for `θ ∈ (0, 1)`, every `σ > 0` and every `r ≥ 0` (including `r = 0`),
  every maximiser of (4.31) has `q < q*` (`isMaxOn_lt_qstar`) and every solution of (4.30) has
  `z < z_θ(q*)` (`demand_lt_zbar`); maximisers at `r > 0` lie below any maximiser at `r = 0`
  (`le_of_isMaxOn_zero`), so `q` stays bounded away from `q*` as `r → 0`
  (`nash_bounded_away`). The Nash buyer surplus is not monotone (`nashSb_not_monotone`), hence
  neither concave on `[0, ∞)` (`nashSb_not_concaveOn`) nor a `PortfolioSurplus.SurplusShape`
  (`nashSb_not_surplusShape`). So the book does not (and we do not) claim that the Nash money
  demand is unique; what is unique is the bargaining outcome for given real balances
  (`NashLiquidity.nash_isMaxOn`).
* **`θ = 0`**: `z_0 = u` and for `r > 0` the unique solution of (4.31) is `q = 0`
  (`theta_zero_isMaxOn_iff`); for `r = 0` every `q` solves (4.31) (`theta_zero_r_zero`), so the
  book's "`q = 0`" needs the standing assumption `r > 0`.
* **Example** `u = 2√q`, `c = q`, `θ = 1/2`: `Θ(q) = 1/(1 + √q)`, `z_θ(q) = 3q/(1 + √q)`
  (`sqrtLinear_zN_half`), and `S_b(147/170) = 91/170 > 1/2 = S_b(3/2) = S_b(z_θ(q*))`
  (`sqrtLinear_nonmonotone`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.NashDemand

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.PhaseLine NosalRocheteau.MoneyInEquilibrium.NashLiquidity
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus

/-- Nosal and Rocheteau (2011), Ch 4, (4.31), p. 81: the buyer's objective in terms of `q`,
`−r z_θ(q) + σ (u(q) − z_θ(q))`. -/
noncomputable def nashObj (P : DMPrefs) (θ σ r q : ℝ) : ℝ :=
  -r * zN P θ q + σ * (P.u q - zN P θ q)

variable {P : DMPrefs} {θ σ r : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: "it is continuous and the choice of `q` is in the
compact set `[0, q*]`. Therefore a solution exists" — for every `θ ∈ [0, 1]`, `σ`, `r`. -/
theorem nashObj_exists (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (σ r : ℝ) :
    ∃ q ∈ Set.Icc 0 P.qstar, IsMaxOn (nashObj P θ σ r) (Set.Icc 0 P.qstar) q := by
  have hz := zN_continuousOn hS hC h0 h1
  have hu : ContinuousOn P.u (Set.Icc 0 P.qstar) := P.u_continuousOn.mono Set.Icc_subset_Ici_self
  exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr P.qstar_pos.le)
    ((continuousOn_const.mul hz).add (continuousOn_const.mul (hu.sub hz)))

/-- Nosal and Rocheteau (2011), Ch 4, (4.30)–(4.31), p. 81: on `[0, z_θ(q*)]` the objective
(4.30) in real balances is (4.31) at `q(z)`. -/
theorem demandObj_eq_nashObj (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : 0 ≤ z) (hzb : z ≤ zN P θ P.qstar) :
    demandObj (nashSb P θ) σ r z = nashObj P θ σ r (qN P θ z) := by
  have he : zN P θ (qN P θ z) = z := by rw [zN_qN hS hC h0 h1 hz, min_eq_left hzb]
  unfold demandObj nashObj nashSb
  rw [he]

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: the Nash surplus is constant beyond `z_θ(q*)`. -/
theorem nashSb_of_le (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : zN P θ P.qstar ≤ z) : nashSb P θ z = nashSb P θ (zN P θ P.qstar) := by
  unfold nashSb
  rw [qN_of_le hS h0 h1 hz, qN_of_le hS h0 h1 le_rfl]

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: "provided that `r > 0` [here `r ≥ 0`], the buyer
will never accumulate more balances than he would spend": `z` does no better than
`min(z, z_θ(q*))`. -/
theorem demandObj_le_min (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) (hr : 0 ≤ r) {z : ℝ} :
    demandObj (nashSb P θ) σ r z ≤ demandObj (nashSb P θ) σ r (min z (zN P θ P.qstar)) := by
  rcases le_total z (zN P θ P.qstar) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    unfold demandObj
    rw [nashSb_of_le hS h0 h1 h]
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.30), p. 81: for `r ≥ 0` the money-demand problem under
Nash bargaining has a solution, in `[0, z_θ(q*)]`. -/
theorem exists_isMaxOn_demand (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hr : 0 ≤ r) : ∃ z ∈ Set.Icc 0 (zN P θ P.qstar),
      IsMaxOn (demandObj (nashSb P θ) σ r) (Set.Ici 0) z := by
  obtain ⟨q, hq, hmax⟩ := nashObj_exists hS hC h0.le h1 σ r
  have hzq : zN P θ q ∈ Set.Icc 0 (zN P θ P.qstar) := by
    refine ⟨?_, (zN_strictMonoOn hS h0 h1).monotoneOn hq ⟨P.qstar_pos.le, le_rfl⟩ hq.2⟩
    rw [← zN_zero (P := P) θ]
    exact (zN_strictMonoOn hS h0 h1).monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ hq hq.1
  refine ⟨zN P θ q, hzq, fun y (hy : 0 ≤ y) => ?_⟩
  change demandObj (nashSb P θ) σ r y ≤ demandObj (nashSb P θ) σ r (zN P θ q)
  have hmin : min y (zN P θ P.qstar) ∈ Set.Icc 0 (zN P θ P.qstar) :=
    ⟨le_min hy (hzq.1.trans hzq.2), min_le_right _ _⟩
  refine (demandObj_le_min hS h0 h1 hr).trans ?_
  rw [demandObj_eq_nashObj hS hC h0 h1 hmin.1 hmin.2, demandObj_eq_nashObj hS hC h0 h1 hzq.1
    hzq.2, qN_zN hS hC h0 h1 hq]
  exact hmax (qN_mem hS hC h0 h1 _)

/-- Nosal and Rocheteau (2011), Ch 4, (4.30)–(4.31), p. 81: for `r > 0`, `z ≥ 0` solves (4.30)
iff `z ≤ z_θ(q*)` and `q(z)` solves (4.31). -/
theorem isMaxOn_demand_iff (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hr : 0 < r) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (nashSb P θ) σ r) (Set.Ici 0) z ↔
      z ≤ zN P θ P.qstar ∧ IsMaxOn (nashObj P θ σ r) (Set.Icc 0 P.qstar) (qN P θ z) := by
  have hzb0 : 0 < zN P θ P.qstar := by
    have := zN_strictMonoOn hS h0 h1 ⟨le_rfl, P.qstar_pos.le⟩ ⟨P.qstar_pos.le, le_rfl⟩
      P.qstar_pos
    rwa [zN_zero] at this
  constructor
  · intro hmax
    have hle : z ≤ zN P θ P.qstar := by
      by_contra hlt
      have h1' := hmax (Set.mem_Ici.mpr hzb0.le)
      change demandObj (nashSb P θ) σ r (zN P θ P.qstar) ≤ demandObj (nashSb P θ) σ r z at h1'
      unfold demandObj at h1'
      rw [nashSb_of_le hS h0 h1 (not_le.mp hlt).le] at h1'
      nlinarith [not_le.mp hlt]
    refine ⟨hle, fun q hq => ?_⟩
    change nashObj P θ σ r q ≤ nashObj P θ σ r (qN P θ z)
    have hzq : zN P θ q ∈ Set.Icc 0 (zN P θ P.qstar) := by
      refine ⟨?_, (zN_strictMonoOn hS h0 h1).monotoneOn hq ⟨P.qstar_pos.le, le_rfl⟩ hq.2⟩
      rw [← zN_zero (P := P) θ]
      exact (zN_strictMonoOn hS h0 h1).monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ hq hq.1
    have h2 := hmax (Set.mem_Ici.mpr hzq.1)
    change demandObj (nashSb P θ) σ r (zN P θ q) ≤ demandObj (nashSb P θ) σ r z at h2
    rwa [demandObj_eq_nashObj hS hC h0 h1 hzq.1 hzq.2, qN_zN hS hC h0 h1 hq,
      demandObj_eq_nashObj hS hC h0 h1 hz hle] at h2
  · rintro ⟨hle, hmax⟩ y (hy : 0 ≤ y)
    change demandObj (nashSb P θ) σ r y ≤ demandObj (nashSb P θ) σ r z
    have hmin : min y (zN P θ P.qstar) ∈ Set.Icc 0 (zN P θ P.qstar) :=
      ⟨le_min hy hzb0.le, min_le_right _ _⟩
    refine (demandObj_le_min hS h0 h1 hr.le).trans ?_
    rw [demandObj_eq_nashObj hS hC h0 h1 hmin.1 hmin.2, demandObj_eq_nashObj hS hC h0 h1 hz hle]
    exact hmax (qN_mem hS hC h0 h1 _)

/-- Nosal and Rocheteau (2011), Ch 4, (4.31), p. 81: the derivative of the objective (4.31). -/
theorem hasDerivAt_nashObj (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) : HasDerivAt (nashObj P θ σ r)
      (-r * dzN P hC θ q + σ * (deriv P.u q - dzN P hC θ q)) q := by
  have hz := hasDerivAt_zN hS hC h0 h1 hq
  have hu := (hS.u_differentiableAt q hq).hasDerivAt
  exact (hz.const_mul (-r)).add ((hu.sub hz).const_mul σ)

/-- Nosal and Rocheteau (2011), Ch 4, (4.32), p. 81: "assuming an interior solution", the
first-order condition `u'(q)/z_θ'(q) = 1 + r/σ`. -/
theorem foc_432 (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hσ : 0 < σ)
    {q : ℝ} (hq0 : 0 < q) (hqs : q < P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ r) (Set.Icc 0 P.qstar) q) :
    deriv P.u q / dzN P hC θ q = 1 + r / σ := by
  have hloc : IsLocalMax (nashObj P θ σ r) q := hmax.isLocalMax (Icc_mem_nhds hq0 hqs)
  have h := hloc.hasDerivAt_eq_zero (hasDerivAt_nashObj (σ := σ) (r := r) hS hC h0 h1 hq0)
  have hd := dzN_pos hS hC h0 h1 hq0 hqs.le
  rw [div_eq_iff hd.ne']
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: for `θ = 1`, `z_1' = c'`. -/
theorem dzN_one (hS : P.Smooth) (hC : C2Prefs P) {q : ℝ} (hq : 0 < q) :
    dzN P hC 1 q = deriv P.c q := by
  unfold dzN
  rw [dTheta_eq, Theta_theta_one hS hq]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 81, corrected reference (printed error 1): for
`θ = 1` the first-order condition (4.32) is the steady-state condition (4.17),
`u'(q)/c'(q) = 1 + r/σ` (printed: "coincides with (4.16)"), whose unique positive root is the
steady-state quantity `SteadyState.qss`. -/
theorem foc_one_iff (hS : P.Smooth) (hC : C2Prefs P) (hσ : 0 < σ) (hr : 0 < r) {q : ℝ}
    (hq0 : 0 < q) : deriv P.u q / dzN P hC 1 q = 1 + r / σ ↔ q = SteadyState.qss P σ r := by
  rw [dzN_one hS hC hq0]
  exact eq_qD_iff hS hσ hr hq0

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: for `θ = 1` the interior solution of (4.31) is the
steady-state quantity of (4.17). -/
theorem isMaxOn_one_eq_qss (hS : P.Smooth) (hC : C2Prefs P) (hσ : 0 < σ) (hr : 0 < r)
    {q : ℝ} (hq0 : 0 < q) (hqs : q < P.qstar)
    (hmax : IsMaxOn (nashObj P 1 σ r) (Set.Icc 0 P.qstar) q) : q = SteadyState.qss P σ r :=
  (foc_one_iff hS hC hσ hr hq0).mp (foc_432 hS hC zero_le_one le_rfl hσ hq0 hqs hmax)

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: for `θ ∈ (0, 1)`, `σ > 0`, `r ≥ 0`, the objective
(4.31) is strictly larger somewhere in `(0, q*)` than at `q*` (its derivative at `q*` is
`−r z_θ'(q*) + σ (u'(q*) − z_θ'(q*)) < 0`). -/
theorem exists_nashObj_gt (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) (hr : 0 ≤ r) :
    ∃ y ∈ Set.Ioo 0 P.qstar, nashObj P θ σ r P.qstar < nashObj P θ σ r y := by
  have hd := hasDerivAt_nashObj (σ := σ) (r := r) hS hC h0.le h1.le P.qstar_pos
  have hgt := deriv_u_lt_dzN_qstar hS hC h0 h1
  have hpos := dzN_pos hS hC h0.le h1.le P.qstar_pos le_rfl
  have hD : -r * dzN P hC θ P.qstar + σ * (deriv P.u P.qstar - dzN P hC θ P.qstar) < 0 := by
    have := mul_neg_of_pos_of_neg hσ (by linarith : deriv P.u P.qstar - dzN P hC θ P.qstar < 0)
    nlinarith [mul_nonneg hr hpos.le]
  obtain ⟨ε, hε, hleft, _⟩ := locally_decreasing_of_hasDerivAt_neg hd hD
  set y := max (P.qstar - ε / 2) (P.qstar / 2)
  have hy1 : P.qstar - ε < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hy2 : y < P.qstar := max_lt (by linarith) (by linarith [P.qstar_pos])
  have hy0 : 0 < y := lt_of_lt_of_le (by linarith [P.qstar_pos]) (le_max_right _ _)
  exact ⟨y, ⟨hy0, hy2⟩, hleft y ⟨hy1, hy2⟩⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: "if `θ < 1`, then `q < q*` even in the limit when
`r → 0`": for `θ ∈ (0, 1)`, `σ > 0` and every `r ≥ 0`, every maximiser of (4.31) is below
`q*`. -/
theorem isMaxOn_lt_qstar (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) (hr : 0 ≤ r) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ r) (Set.Icc 0 P.qstar) q) : q < P.qstar := by
  rcases hq.2.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨y, hy, hgt⟩ := exists_nashObj_gt hS hC h0 h1 hσ hr
  have := hmax ⟨hy.1.le, hy.2.le⟩
  change nashObj P θ σ r y ≤ nashObj P θ σ r q at this
  rw [h] at this
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "even if it is not costly to hold real balances,
`r ≈ 0`, the buyer will not bring sufficient real balances into the DM to be able to purchase
`q*`": for `θ ∈ (0, 1)`, `σ > 0` and every `r ≥ 0`, every solution of (4.30) is strictly below
`z_θ(q*)`. -/
theorem demand_lt_zbar (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) (hr : 0 ≤ r) {z : ℝ}
    (hmax : IsMaxOn (demandObj (nashSb P θ) σ r) (Set.Ici 0) z) : z < zN P θ P.qstar := by
  by_contra hle
  push Not at hle
  obtain ⟨y, hy, hgt⟩ := exists_nashObj_gt hS hC h0 h1 hσ hr
  have hzy : zN P θ y ∈ Set.Icc 0 (zN P θ P.qstar) := by
    refine ⟨?_, (zN_strictMonoOn hS h0 h1.le).monotoneOn ⟨hy.1.le, hy.2.le⟩
      ⟨P.qstar_pos.le, le_rfl⟩ hy.2.le⟩
    rw [← zN_zero (P := P) θ]
    exact (zN_strictMonoOn hS h0 h1.le).monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ ⟨hy.1.le, hy.2.le⟩
      hy.1.le
  have hzb0 : 0 ≤ zN P θ P.qstar := hzy.1.trans hzy.2
  have h2 := hmax (Set.mem_Ici.mpr hzy.1)
  change demandObj (nashSb P θ) σ r (zN P θ y) ≤ demandObj (nashSb P θ) σ r z at h2
  have h3 := demandObj_le_min (σ := σ) hS h0 h1.le hr (z := z)
  rw [min_eq_right hle] at h3
  rw [demandObj_eq_nashObj hS hC h0 h1.le hzy.1 hzy.2, qN_zN hS hC h0 h1.le ⟨hy.1.le, hy.2.le⟩]
    at h2
  rw [demandObj_eq_nashObj hS hC h0 h1.le hzb0 le_rfl, qN_of_le hS h0 h1.le le_rfl] at h3
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 81 (monotone comparative statics): for `θ ∈ (0, 1]`, a
maximiser of (4.31) at `r > 0` is at most any maximiser at `r = 0`. -/
theorem le_of_isMaxOn_zero (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) (hr : 0 < r) {q q₀ : ℝ}
    (hq : q ∈ Set.Icc 0 P.qstar) (hq₀ : q₀ ∈ Set.Icc 0 P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ r) (Set.Icc 0 P.qstar) q)
    (hmax₀ : IsMaxOn (nashObj P θ σ 0) (Set.Icc 0 P.qstar) q₀) : q ≤ q₀ := by
  by_contra hlt
  push Not at hlt
  have a1 := hmax hq₀
  have a2 := hmax₀ hq
  change nashObj P θ σ r q₀ ≤ nashObj P θ σ r q at a1
  change nashObj P θ σ 0 q ≤ nashObj P θ σ 0 q₀ at a2
  have hz := zN_strictMonoOn hS h0 h1 hq₀ hq hlt
  unfold nashObj at a1 a2
  nlinarith [mul_lt_mul_of_pos_left hz hr]

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: "`q < q*` even in the limit when `r → 0`": for
`θ ∈ (0, 1)` and `σ > 0` there is `q̂ < q*` such that, for every `r > 0`, every maximiser of
(4.31) is at most `q̂` (any maximiser at `r = 0`; at `r = 0` itself see `isMaxOn_lt_qstar`). -/
theorem nash_bounded_away (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) : ∃ qh < P.qstar, ∀ r, 0 < r → ∀ q ∈ Set.Icc 0 P.qstar,
      IsMaxOn (nashObj P θ σ r) (Set.Icc 0 P.qstar) q → q ≤ qh := by
  obtain ⟨q₀, hq₀, hmax₀⟩ := nashObj_exists hS hC h0.le h1.le σ 0
  exact ⟨q₀, isMaxOn_lt_qstar hS hC h0 h1 hσ le_rfl hq₀ hmax₀,
    fun _ hr _ hq hmax => le_of_isMaxOn_zero hS h0 h1.le hr hq hq₀ hmax hmax₀⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "the buyer's surplus is not always increasing in
his real balances: the generalized Nash bargaining solution is said to be nonmonotonic": for
`θ ∈ (0, 1)` some `z ∈ (0, z_θ(q*))` gives the buyer a larger surplus than `z_θ(q*)`. -/
theorem nashSb_not_monotone (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ z ∈ Set.Ioo 0 (zN P θ P.qstar), nashSb P θ (zN P θ P.qstar) < nashSb P θ z := by
  obtain ⟨y, hy, hgt⟩ := exists_nashObj_gt (σ := 1) (r := 0) hS hC h0 h1 one_pos le_rfl
  have hm := zN_strictMonoOn hS h0 h1.le
  have hz0 : 0 < zN P θ y := by
    have := hm ⟨le_rfl, P.qstar_pos.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
    rwa [zN_zero] at this
  have hz1 : zN P θ y < zN P θ P.qstar := hm ⟨hy.1.le, hy.2.le⟩ ⟨P.qstar_pos.le, le_rfl⟩ hy.2
  refine ⟨zN P θ y, ⟨hz0, hz1⟩, ?_⟩
  unfold nashSb
  rw [qN_zN hS hC h0 h1.le ⟨hy.1.le, hy.2.le⟩, qN_of_le hS h0 h1.le le_rfl]
  unfold nashObj at hgt
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 81 ("the objective function in (4.31) is not necessarily
concave"): for `θ ∈ (0, 1)` the Nash buyer surplus is not concave on `[0, ∞)`. -/
theorem nashSb_not_concaveOn (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) :
    ¬ ConcaveOn ℝ (Set.Ici 0) (nashSb P θ) := by
  intro hc
  obtain ⟨z, hz, hgt⟩ := nashSb_not_monotone hS hC h0 h1
  set zb := zN P θ P.qstar
  have hw := hc.2 (Set.mem_Ici.mpr hz.1.le) (Set.mem_Ici.mpr (by linarith [hz.1, hz.2] : (0 : ℝ) ≤
    2 * zb - z)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hw
  have hmid : 1 / 2 * z + 1 / 2 * (2 * zb - z) = zb := by ring
  rw [hmid, nashSb_of_le hS h0 h1.le (by linarith [hz.2] : zb ≤ 2 * zb - z)] at hw
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82, and Ch 10, p. 255: for `θ ∈ (0, 1)` the Nash buyer
surplus is not a `PortfolioSurplus.SurplusShape` for any satiation point: the portfolio lemma
does not apply to Nash bargaining. -/
theorem nashSb_not_surplusShape (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (Ωs : ℝ) : ¬ SurplusShape (nashSb P θ) Ωs := by
  intro h
  obtain ⟨z, hz, hgt⟩ := nashSb_not_monotone hS hC h0 h1
  have := h.monotoneOn_Ici (Set.mem_Ici.mpr hz.1.le) (Set.mem_Ici.mpr (hz.1.trans hz.2).le)
    hz.2.le
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: with `θ = 0` the objective (4.31) is `−r u(q)`. -/
theorem nashObj_theta_zero (σ r q : ℝ) : nashObj P 0 σ r q = -r * P.u q := by
  unfold nashObj
  rw [zN_theta_zero]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "if the buyer has no bargaining power, `θ = 0`, ...
the solution to problem (4.31) is `q = 0`", for `r > 0`. -/
theorem theta_zero_isMaxOn_iff (hr : 0 < r) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) :
    IsMaxOn (nashObj P 0 σ r) (Set.Icc 0 P.qstar) q ↔ q = 0 := by
  constructor
  · intro hmax
    by_contra hne
    have hq0 : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hne)
    have := hmax ⟨le_rfl, P.qstar_pos.le⟩
    change nashObj P 0 σ r 0 ≤ nashObj P 0 σ r q at this
    rw [nashObj_theta_zero, nashObj_theta_zero, P.u_zero] at this
    nlinarith [P.u_pos hq0]
  · rintro rfl y hy
    change nashObj P 0 σ r y ≤ nashObj P 0 σ r 0
    rw [nashObj_theta_zero, nashObj_theta_zero, P.u_zero]
    nlinarith [P.u_nonneg hy.1]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: with `θ = 0` and `r = 0` every `q ∈ [0, q*]`
solves (4.31): the book's "`q = 0`" needs `r > 0`. -/
theorem theta_zero_r_zero {q : ℝ} : IsMaxOn (nashObj P 0 σ 0) (Set.Icc 0 P.qstar) q := by
  intro y _
  change nashObj P 0 σ 0 y ≤ nashObj P 0 σ 0 q
  rw [nashObj_theta_zero, nashObj_theta_zero]
  ring_nf
  exact le_rfl

/-! ### The example `u = 2√q`, `c = q`, `θ = 1/2` -/

/-- Nosal and Rocheteau (2011), Ch 4, (4.33), p. 82, example `u = 2√q`, `c = q`, `θ = 1/2`:
`Θ(q) = 1/(1 + √q)`. -/
theorem sqrtLinear_Theta_half {q : ℝ} (hq : 0 < q) :
    Theta Examples.sqrtLinear (1 / 2) q = 1 / (1 + Real.sqrt q) := by
  have hs := Real.sqrt_pos.mpr hq
  unfold Theta
  rw [sqrtLinear_deriv_u hq, sqrtLinear_deriv_c]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80, example `u = 2√q`, `c = q`, `θ = 1/2`:
`z_θ(q) = 3q/(1 + √q)`. -/
theorem sqrtLinear_zN_half {q : ℝ} (hq : 0 ≤ q) :
    zN Examples.sqrtLinear (1 / 2) q = 3 * q / (1 + Real.sqrt q) := by
  rcases hq.lt_or_eq with h | h
  · have hs := Real.sqrt_pos.mpr h
    have hss := Real.sq_sqrt h.le
    unfold zN
    rw [sqrtLinear_Theta_half h]
    change (1 - 1 / (1 + Real.sqrt q)) * (2 * Real.sqrt q) + 1 / (1 + Real.sqrt q) * q = _
    field_simp
    nlinarith [hss]
  · rw [← h, zN_zero]
    simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 82, example `u = 2√q`, `c = q`, `θ = 1/2` (`q* = 1`,
`z_θ(q*) = 3/2`): the Nash buyer surplus is nonmonotone,
`S_b(147/170) = 91/170 > 1/2 = S_b(3/2)`. -/
theorem sqrtLinear_nonmonotone :
    nashSb Examples.sqrtLinear (1 / 2) (3 / 2) = 1 / 2 ∧
      nashSb Examples.sqrtLinear (1 / 2) (147 / 170) = 91 / 170 ∧ (1 / 2 : ℝ) < 91 / 170 := by
  have hS := Examples.sqrtLinear_smooth
  have hC := sqrtLinear_C2
  have hq1 := Examples.sqrtLinear_qstar
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hzs : zN Examples.sqrtLinear (1 / 2) Examples.sqrtLinear.qstar = 3 / 2 := by
    rw [hq1, sqrtLinear_zN_half zero_le_one, Real.sqrt_one]
    norm_num
  have h7 : Real.sqrt (49 / 100) = 7 / 10 := by
    rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hz7 : zN Examples.sqrtLinear (1 / 2) (49 / 100) = 147 / 170 := by
    rw [sqrtLinear_zN_half (by norm_num), h7]
    norm_num
  refine ⟨?_, ?_, by norm_num⟩
  · unfold nashSb
    rw [qN_of_le hS h0 h1 (le_of_eq hzs), hzs, hq1]
    change 2 * Real.sqrt 1 - 3 / 2 = 1 / 2
    rw [Real.sqrt_one]
    norm_num
  · unfold nashSb
    have hmem : (49 / 100 : ℝ) ∈ Set.Icc 0 Examples.sqrtLinear.qstar := by
      rw [hq1]
      constructor <;> norm_num
    rw [← hz7, qN_zN hS hC h0 h1 hmem, hz7]
    change 2 * Real.sqrt (49 / 100) - 147 / 170 = 91 / 170
    rw [h7]
    norm_num

/-- Nosal and Rocheteau (2011), Ch 4, p. 81 (non-vacuity): with `u = 2√q`, `c = q`, `θ = 1/2`,
`σ = 1` and any `r ≥ 0`, every maximiser of (4.31) is below `q* = 1`. -/
theorem sqrtLinear_isMaxOn_lt_one (hr : 0 ≤ r) {q : ℝ}
    (hq : q ∈ Set.Icc 0 Examples.sqrtLinear.qstar)
    (hmax : IsMaxOn (nashObj Examples.sqrtLinear (1 / 2) 1 r)
      (Set.Icc 0 Examples.sqrtLinear.qstar) q) : q < 1 := by
  have := isMaxOn_lt_qstar Examples.sqrtLinear_smooth sqrtLinear_C2 (by norm_num) (by norm_num)
    one_pos hr hq hmax
  rwa [Examples.sqrtLinear_qstar] at this

end NosalRocheteau.MoneyInEquilibrium.NashDemand

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Walrasian price taking

Nosal and Rocheteau (2011), Chapter 4, Section 4.3, pp. 84–86, eqs. (4.44)–(4.48) (T4.18).

In the DM buyers and sellers meet in a competitive market at the real price `p` (in CM goods); a
fraction `σ` of buyers wants to consume and a fraction `σ` of sellers can produce. An active seller
solves (4.44), `max_q {−c(q) + p q}` (`supplyObj`); for `q > 0` its solutions are exactly
`p = c'(q)` (4.45) (`supply_isMaxOn_iff`). The buyer chooses in the CM, before his shock, the
quantity he will be able to buy, (4.46), `max_q {−r p q + σ [u(q) − p q]}` (`buyerObjW`); every
solution is positive (`buyer_pos_of_isMaxOn`, by the Inada condition) and for `q > 0` the
solutions are exactly `u'(q) = (1 + r/σ) p` (4.47) (`buyer_isMaxOn_iff`).

With `q^b = q^s = q` (the measures of active buyers and sellers are both `σ`) and the money
market condition `p q = φ M`, a Walrasian equilibrium (`IsWalrasEq`) exists and is unique
(`isWalrasEq_iff`): `q` is the take-it-or-leave-it steady-state quantity `q^ss` of (4.17),
since (4.45) and (4.47) give (4.48), `u'(q)/c'(q) = 1 + r/σ` (`ratio_of_isWalrasEq`); the
price is `p = c'(q^ss)` and the value of money is `φ_W = c'(q^ss) q^ss / M` (`phiW`).
Hence `q → q*` as `r → 0` (`SteadyState.tendsto_qss`).

Value of money (marginal-cost versus average-cost pricing). For convex `c`,
`φ^ss = c(q^ss)/M ≤ φ_W` (`phiss_le_phiW`); the inequality is strict when `c` is strictly convex
(`phiss_lt_phiW`, the book's hypothesis), and in general `φ_W = φ^ss` holds iff `c` is linear on
`[0, q^ss]` (`phiW_eq_phiss_iff`), e.g. for `c(q) = κ q` (`phiW_eq_phiss_of_linear`). Instances:
`u = 2√q`, `c = q` gives `φ_W = φ^ss = (σ/(σ + r))²/M` (`sqrtLinear_phiW`,
`sqrtLinear_isWalrasEq`); the power family with `b > 0` gives `φ^ss < φ_W`
(`powerPrefs_phiss_lt_phiW`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.Walrasian

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand NosalRocheteau.MoneyInEquilibrium.SteadyState

/-- Nosal and Rocheteau (2011), Ch 4, (4.44), p. 85: the active seller's objective
`−c(q) + p q` at the real price `p`. -/
def supplyObj (P : DMPrefs) (p q : ℝ) : ℝ := -P.c q + p * q

/-- Nosal and Rocheteau (2011), Ch 4, (4.46), p. 85: the buyer's CM objective
`−r p q + σ [u(q) − p q]` (real balances `p q` held at cost `r`, spent with probability `σ`). -/
def buyerObjW (P : DMPrefs) (σ r p q : ℝ) : ℝ := -r * p * q + σ * (P.u q - p * q)

/-- Nosal and Rocheteau (2011), Ch 4, (4.44)–(4.48), pp. 85–86: a Walrasian equilibrium with
money stock `M`: the seller's supply `q^s` solves (4.44), the buyer's demand `q^b` solves (4.46),
the DM goods market clears, `q^b = q^s` (equal measures `σ` of active buyers and sellers), and
the money market clears, `p q^b = φ M`. -/
def IsWalrasEq (P : DMPrefs) (σ r M p qb qs φ : ℝ) : Prop :=
  0 ≤ qs ∧ 0 ≤ qb ∧ IsMaxOn (supplyObj P p) (Set.Ici 0) qs ∧
    IsMaxOn (buyerObjW P σ r p) (Set.Ici 0) qb ∧ qb = qs ∧ p * qb = φ * M

/-- Nosal and Rocheteau (2011), Ch 4, p. 86: the Walrasian value of money
`φ_W = c'(q^ss) q^ss / M`. -/
noncomputable def phiW (P : DMPrefs) (σ r M : ℝ) : ℝ := deriv P.c (qss P σ r) * qss P σ r / M

variable {P : DMPrefs} {σ r : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, (4.45) and (4.47), pp. 85–86 (sufficiency of the
first-order conditions): a concave function on `[0, ∞)` with zero derivative at a point of
`[0, ∞)` is maximised there. -/
theorem isMaxOn_of_hasDerivAt_zero {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Ici 0) g) {q : ℝ}
    (hq : 0 ≤ q) (hd : HasDerivAt g 0 q) : IsMaxOn g (Set.Ici 0) q := by
  intro y (hy : 0 ≤ y)
  change g y ≤ g q
  rcases lt_trichotomy y q with h | h | h
  · have hs := hg.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hq) h hd
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith
  · rw [h]
  · have hs := hg.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr hy) h hd
    rw [slope_def_field] at hs
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.44), p. 85: the seller's objective is concave
(`c` convex). -/
theorem supplyObj_concaveOn (p : ℝ) : ConcaveOn ℝ (Set.Ici 0) (supplyObj P p) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := P.c_convexOn.2 hx hy ha hb hab
  simp only [smul_eq_mul, supplyObj] at h ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.46), p. 85: for `σ ≥ 0` the buyer's objective is
concave. -/
theorem buyerObjW_concaveOn (hσ : 0 ≤ σ) (p : ℝ) : ConcaveOn ℝ (Set.Ici 0) (buyerObjW P σ r p) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := P.u_strictConcaveOn.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul, buyerObjW] at h ⊢
  have h2 := mul_le_mul_of_nonneg_left h hσ
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.44)–(4.45), p. 85: for `q > 0`, `q` solves the seller's
problem (4.44) iff `p = c'(q)`. -/
theorem supply_isMaxOn_iff (hS : P.Smooth) {p q : ℝ} (hq : 0 < q) :
    IsMaxOn (supplyObj P p) (Set.Ici 0) q ↔ p = deriv P.c q := by
  have hd : HasDerivAt (supplyObj P p) (-deriv P.c q + p * 1) q :=
    (hS.c_differentiableAt q hq).hasDerivAt.neg.add ((hasDerivAt_id q).const_mul p)
  constructor
  · intro hmax
    have := (hmax.isLocalMax (Ici_mem_nhds hq)).hasDerivAt_eq_zero hd
    linarith
  · intro hp
    have h0 : -deriv P.c q + p * 1 = 0 := by rw [hp]; ring
    rw [h0] at hd
    exact isMaxOn_of_hasDerivAt_zero (supplyObj_concaveOn p) hq.le hd

/-- Nosal and Rocheteau (2011), Ch 4, (4.46)–(4.47), pp. 85–86: for `σ > 0` and `q > 0`, `q`
solves the buyer's problem (4.46) iff `u'(q) = (1 + r/σ) p`. -/
theorem buyer_isMaxOn_iff (hS : P.Smooth) (hσ : 0 < σ) {p q : ℝ} (hq : 0 < q) :
    IsMaxOn (buyerObjW P σ r p) (Set.Ici 0) q ↔ deriv P.u q = (1 + r / σ) * p := by
  have hd : HasDerivAt (buyerObjW P σ r p) (-r * p * 1 + σ * (deriv P.u q - p * 1)) q :=
    ((hasDerivAt_id q).const_mul (-r * p)).add
      (((hS.u_differentiableAt q hq).hasDerivAt.sub ((hasDerivAt_id q).const_mul p)).const_mul σ)
  have key : -r * p * 1 + σ * (deriv P.u q - p * 1) = σ * (deriv P.u q - (1 + r / σ) * p) := by
    field_simp
    ring
  rw [key] at hd
  constructor
  · intro hmax
    have := (hmax.isLocalMax (Ici_mem_nhds hq)).hasDerivAt_eq_zero hd
    have h2 : deriv P.u q - (1 + r / σ) * p = 0 :=
      (mul_eq_zero.mp this).resolve_left hσ.ne'
    linarith
  · intro hfoc
    rw [hfoc, sub_self, mul_zero] at hd
    exact isMaxOn_of_hasDerivAt_zero (buyerObjW_concaveOn hσ.le p) hq.le hd

/-- Nosal and Rocheteau (2011), Ch 4, (4.46), p. 85: for `σ > 0`, `q = 0` never solves the buyer's
problem (Inada: `σ u(q) > (r + σ) p q` for small `q > 0`), so every solution is positive. -/
theorem buyer_pos_of_isMaxOn (hσ : 0 < σ) {p q : ℝ} (hq : 0 ≤ q)
    (hmax : IsMaxOn (buyerObjW P σ r p) (Set.Ici 0) q) : 0 < q := by
  rcases hq.lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨x, hx, hx0⟩ :=
      ((P.u_inada.eventually_gt_atTop ((r + σ) * p / σ)).and self_mem_nhdsWithin).exists
    have hx0' : (0 : ℝ) < x := hx0
    have h1 : (r + σ) * p / σ * x < P.u x := by rwa [lt_div_iff₀ hx0'] at hx
    have h2 : (r + σ) * p * x < σ * P.u x := by
      have := mul_lt_mul_of_pos_left h1 hσ
      have he : σ * ((r + σ) * p / σ * x) = (r + σ) * p * x := by field_simp
      linarith
    have hle : buyerObjW P σ r p x ≤ buyerObjW P σ r p q := hmax (Set.mem_Ici.mpr hx0'.le)
    rw [← h] at hle
    simp only [buyerObjW, mul_zero, P.u_zero, sub_zero, add_zero] at hle
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.48), p. 86: in a Walrasian equilibrium the quantity is
positive and satisfies `u'(q)/c'(q) = 1 + r/σ`, the take-it-or-leave-it condition (4.17). -/
theorem ratio_of_isWalrasEq (hS : P.Smooth) (hσ : 0 < σ) {M p qb qs φ : ℝ}
    (h : IsWalrasEq P σ r M p qb qs φ) : 0 < qb ∧ ratio P qb = 1 + r / σ := by
  obtain ⟨_, hqb, hsup, hbuy, hbs, _⟩ := h
  have hpos := buyer_pos_of_isMaxOn hσ hqb hbuy
  have hp := (supply_isMaxOn_iff hS (hbs ▸ hpos)).mp hsup
  have hu := (buyer_isMaxOn_iff hS hσ hpos).mp hbuy
  rw [← hbs] at hp
  refine ⟨hpos, ?_⟩
  rw [ratio, hu, hp, mul_div_assoc, div_self (hS.deriv_c_pos hpos).ne', mul_one]

/-- Nosal and Rocheteau (2011), Ch 4, (4.44)–(4.48), pp. 85–86 (T4.18): for `σ, r, M > 0` the
Walrasian equilibrium exists and is unique: `q^b = q^s = q^ss` (the take-it-or-leave-it
steady-state quantity of (4.17)), `p = c'(q^ss)` and `φ = c'(q^ss) q^ss / M`. -/
theorem isWalrasEq_iff (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M p qb qs φ : ℝ}
    (hM : 0 < M) :
    IsWalrasEq P σ r M p qb qs φ ↔
      qb = qss P σ r ∧ qs = qss P σ r ∧ p = deriv P.c (qss P σ r) ∧ φ = phiW P σ r M := by
  constructor
  · intro h
    obtain ⟨hpos, hrat⟩ := ratio_of_isWalrasEq hS hσ h
    obtain ⟨_, _, hsup, _, hbs, hcl⟩ := h
    have hq : qb = qss P σ r := (eq_qD_iff hS hσ hr hpos).mp hrat
    have hp := (supply_isMaxOn_iff hS (hbs ▸ hpos)).mp hsup
    rw [← hbs, hq] at hp
    refine ⟨hq, hbs ▸ hq, hp, ?_⟩
    rw [phiW, ← hp, ← hq, hcl, mul_div_cancel_right₀ _ hM.ne']
  · rintro ⟨hb, hs, hp, hφ⟩
    have hq := (qss_mem (P := P) hS hσ hr).1
    have hrat := ratio_qss (P := P) hS hσ hr
    rw [ratio, div_eq_iff (hS.deriv_c_pos hq).ne'] at hrat
    refine ⟨hs ▸ hq.le, hb ▸ hq.le, ?_, ?_, hb.trans hs.symm, ?_⟩
    · rw [hs]
      exact (supply_isMaxOn_iff hS hq).mpr hp
    · rw [hb]
      exact (buyer_isMaxOn_iff hS hσ hq).mpr (by rw [hrat, hp])
    · rw [hφ, phiW, hb, hp, div_mul_cancel₀ _ hM.ne']

/-- Nosal and Rocheteau (2011), Ch 4, p. 86 (T4.18, existence): a Walrasian equilibrium exists. -/
theorem exists_isWalrasEq (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} (hM : 0 < M) :
    ∃ p q φ, IsWalrasEq P σ r M p q q φ :=
  ⟨_, _, _, (isWalrasEq_iff hS hσ hr hM).mpr ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 86: `φ_W M = c'(q^ss) q^ss`, i.e. `p q = φ M`. -/
theorem phiW_mul {M : ℝ} (hM : 0 < M) :
    phiW P σ r M * M = deriv P.c (qss P σ r) * qss P σ r := by
  rw [phiW, div_mul_cancel₀ _ hM.ne']

/-- Nosal and Rocheteau (2011), Ch 4, p. 86: for convex `c`, the value of money under
take-it-or-leave-it offers (average-cost pricing) is at most the Walrasian one (marginal-cost
pricing): `φ^ss = c(q^ss)/M ≤ c'(q^ss) q^ss / M = φ_W`. -/
theorem phiss_le_phiW (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} (hM : 0 < M) :
    phiss P σ r M ≤ phiW P σ r M := by
  have hq := (qss_mem (P := P) hS hσ hr).1
  have hs := P.c_convexOn.slope_le_of_hasDerivAt (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hq.le) hq (hS.c_differentiableAt _ hq).hasDerivAt
  rw [slope_def_field, P.c_zero, sub_zero, sub_zero, div_le_iff₀ hq] at hs
  exact div_le_div_of_nonneg_right hs hM.le

/-- Nosal and Rocheteau (2011), Ch 4, p. 86 (T4.18): if `c` is strictly convex, the value of
money is strictly larger under Walrasian pricing than under take-it-or-leave-it offers:
`φ^ss < φ_W`. -/
theorem phiss_lt_phiW (hS : P.Smooth) (hB : P.BookCost) (hσ : 0 < σ) (hr : 0 < r) {M : ℝ}
    (hM : 0 < M) : phiss P σ r M < phiW P σ r M := by
  have hq := (qss_mem (P := P) hS hσ hr).1
  have hs := hB.c_strictConvexOn.slope_lt_deriv (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hq.le) hq (hS.c_differentiableAt _ hq)
  rw [slope_def_field, P.c_zero, sub_zero, sub_zero, div_lt_iff₀ hq] at hs
  exact div_lt_div_of_pos_right hs hM

/-- Nosal and Rocheteau (2011), Ch 4, p. 86 (which hypotheses): `φ_W = φ^ss` iff `c` is linear on
`[0, q^ss]`, i.e. `c(x) = c'(q^ss) x` there. So strict convexity on `[0, q^ss]` is what the
strict inequality needs, and linear costs give equality. -/
theorem phiW_eq_phiss_iff (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} (hM : 0 < M) :
    phiW P σ r M = phiss P σ r M ↔
      ∀ x ∈ Set.Icc 0 (qss P σ r), P.c x = deriv P.c (qss P σ r) * x := by
  have hq := (qss_mem (P := P) hS hσ hr).1
  set q := qss P σ r with hqdef
  constructor
  · intro h
    have hcq : P.c q = deriv P.c q * q := by
      rw [phiW, phiss, ← hqdef] at h
      exact ((div_left_inj' hM.ne').mp h).symm
    intro x hx
    rcases hx.1.lt_or_eq with hx0 | hx0
    · rcases hx.2.lt_or_eq with hxq | hxq
      · have hup := P.c_div_le_div hx0 hx.2
        rw [div_le_div_iff₀ hx0 hq, hcq] at hup
        have hlo := P.c_convexOn.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hx.1)
          (Set.mem_Ici.mpr hq.le) hxq (hS.c_differentiableAt _ hq).hasDerivAt
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxq), hcq] at hlo
        have hup' : P.c x * q ≤ deriv P.c q * x * q := by linarith
        have hup'' : P.c x ≤ deriv P.c q * x := le_of_mul_le_mul_right hup' hq
        linarith
      · rw [hxq, hcq]
    · rw [← hx0, P.c_zero, mul_zero]
  · intro h
    rw [phiW, phiss, ← hqdef, ← h q ⟨hq.le, le_rfl⟩]

/-- Nosal and Rocheteau (2011), Ch 4, p. 86: with linear costs `c(q) = κ q`, the Walrasian and
take-it-or-leave-it values of money coincide, `φ_W = φ^ss`. -/
theorem phiW_eq_phiss_of_linear (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M κ : ℝ}
    (hc : ∀ q, 0 ≤ q → P.c q = κ * q) : phiW P σ r M = phiss P σ r M := by
  have hq := (qss_mem (P := P) hS hσ hr).1
  have hd : HasDerivAt P.c κ (qss P σ r) := by
    have h1 : HasDerivAt (fun q => κ * q) (κ * 1) (qss P σ r) := (hasDerivAt_id _).const_mul κ
    rw [mul_one] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hq] with x (hx : 0 < x)
    exact hc x hx.le
  rw [phiW, phiss, hd.deriv, hc _ hq.le]

/-- Nosal and Rocheteau (2011), Ch 4, p. 86, example `u = 2√q`, `c = q` (non-vacuity, linear
cost): `φ_W = φ^ss = (σ/(σ + r))²/M`. -/
theorem sqrtLinear_phiW (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} :
    phiW Examples.sqrtLinear σ r M = phiss Examples.sqrtLinear σ r M ∧
      phiW Examples.sqrtLinear σ r M = (σ / (σ + r)) ^ 2 / M := by
  have h := phiW_eq_phiss_of_linear (M := M) (κ := 1) Examples.sqrtLinear_smooth hσ hr
    (fun q _ => (one_mul q).symm)
  exact ⟨h, by rw [h, (sqrtLinear_qss hσ hr).2]⟩

/-- Nosal and Rocheteau (2011), Ch 4, pp. 85–86, example `u = 2√q`, `c = q` (non-vacuity): the
Walrasian equilibrium is `p = 1`, `q = (σ/(σ + r))²`, `φ = (σ/(σ + r))²/M`. -/
theorem sqrtLinear_isWalrasEq (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} (hM : 0 < M) :
    IsWalrasEq Examples.sqrtLinear σ r M 1 ((σ / (σ + r)) ^ 2) ((σ / (σ + r)) ^ 2)
      ((σ / (σ + r)) ^ 2 / M) := by
  have hq := (sqrtLinear_qss hσ hr (M := M)).1
  have hd : deriv Examples.sqrtLinear.c (qss Examples.sqrtLinear σ r) = 1 :=
    (hasDerivAt_id (qss Examples.sqrtLinear σ r)).deriv
  refine (isWalrasEq_iff Examples.sqrtLinear_smooth hσ hr hM).mpr ⟨hq.symm, hq.symm, hd.symm, ?_⟩
  rw [(sqrtLinear_phiW hσ hr).2]

/-- Nosal and Rocheteau (2011), Ch 4, p. 86, power family `u = q^(1−a)/(1−a)`,
`c = q^(1+b)/(1+b)` with `b > 0` (non-vacuity, strictly convex cost): `φ^ss < φ_W`. -/
theorem powerPrefs_phiss_lt_phiW {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} (hM : 0 < M) :
    phiss (Examples.powerPrefs a b ha0 ha1 hb.le) σ r M <
      phiW (Examples.powerPrefs a b ha0 ha1 hb.le) σ r M :=
  phiss_lt_phiW (Examples.powerPrefs_smooth a b ha0 ha1 hb.le)
    (Examples.powerPrefs_bookCost a b ha0 ha1 hb) hσ hr hM

end NosalRocheteau.MoneyInEquilibrium.Walrasian

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Competitive price posting with Leontief matching

Nosal and Rocheteau (2011), Chapter 4, Section 4.4, pp. 86–91, eqs. (4.49)–(4.53), Figs.
4.11–4.12 (T4.19).

Sellers post terms of trade `(q, d)` for the next DM; a submarket is identified by its posted terms
and has `n` buyers per seller. Matching is Leontief, `σ min(B, S)`, so a buyer matches with
probability `σ min(1, 1/n)` and a seller with probability `σ min(n, 1)`. We write `z = φ d` for
the real payment. Buyers have market utility `U`: in every active submarket (4.49)
`−r z + σ min(1, 1/n) [u(q) − z] = U` (`postBuyer`, `PostFeasible`), and a seller solves (4.50)
`max σ min(1, n) [−c(q) + z]` subject to (4.49) (`postSeller`, `IsPostingSol`).

The upper bound (p. 88) `Ū^b = max_q {−r c(q) + σ [u(q) − c(q)]}` (`ubarObj`, `Ubar`) exists, is
positive, and its maximiser is unique and equal to the take-it-or-leave-it steady-state quantity
`q^ss`, which solves (4.52) `u'/c' = 1 + r/σ` (`ubarObj_isMaxOn_iff`, `Ubar_pos`); it is the
buyer's payoff when the seller is paid his cost and the buyer is on the short side
(`postBuyer_c_one`). The four cases of p. 89, with every case proved:
1. `U > Ū^b`: every feasible post gives the seller a strictly negative payoff
   (`postSeller_neg_of_gt`);
2. `U = Ū^b`: the solutions of (4.50) are exactly `q = q^ss`, `z = c(q^ss)`, `0 < n ≤ 1`, with
   seller payoff `0` (`isPostingSol_Ubar_iff`);
3. and 4. `0 ≤ U < Ū^b`: the solution of (4.50) is unique, `q = q^ss`, `n = 1`,
   `z = (σ u(q^ss) − U)/(r + σ)` (`zPost`), with seller payoff `σ (Ū^b − U)/(r + σ) > 0`
   (`isPostingSol_iff_of_lt`); for `n ≤ 1` the payoff is (4.51) (`postSeller_eq_451`), and
   `U > 0` forces `u(q) − z > 0` (`u_sub_pos_of_feasible`). At `U = 0`, `z = σ u(q)/(r + σ)`.

Equilibrium (4.53) (`IsPostingEq`): a unit measure of sellers, modelled by a probability measure
`μ` on a type `J` of sellers, with posts `(q j, z j)` and queue lengths `n j ≥ 0` (`n j = 0` is
not making a market), and a measure `N > 0` of buyers of whom `n₀` stay in the inactive
submarket. Active sellers solve (4.50) with a nonnegative payoff, inactive sellers have no
profitable post, buyers participate when `U > 0`, and `∫ n dμ = N − n₀`. Then (Fig. 4.12):
`U ≤ Ū^b` (`IsPostingEq.U_le_Ubar`); if `N > 1`, `U = 0`, `n₀ = N − 1`, all sellers post
`q^ss` with `φ d = σ u(q^ss)/(r + σ)` and `n = 1` (`IsPostingEq.of_one_lt`); if `N < 1`,
`U = Ū^b`, `n₀ = 0`, `n ≤ 1` and active sellers post `φ d = c(q^ss)` (the take-it-or-leave-it
outcome, `IsPostingEq.of_lt_one`); if `N = 1`, `U ∈ [0, Ū^b]`, `n = 1` almost everywhere, and
`φ d ∈ [c(q^ss), σ u(q^ss)/(r + σ)]` (`IsPostingEq.of_eq_one`). Each case has an equilibrium
(`isPostingEq_of_one_lt`, `isPostingEq_of_lt_one`, `isPostingEq_of_eq_one`), and for `N = 1` the
equilibrium buyer utilities are exactly `[0, Ū^b]` and the real payments exactly
`[c(q^ss), σ u(q^ss)/(r + σ)]`, a nondegenerate interval: the value of money is indeterminate
(`setOf_U_eq_one`, `setOf_zPost_eq_one`). Example `u = 2√q`, `c = q`: `Ū^b = σ²/(σ + r)`
(`sqrtLinear_Ubar`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.CompetitivePosting

open Filter Topology MeasureTheory NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.SteadyState

/-- Nosal and Rocheteau (2011), Ch 4, (4.49), p. 88: a buyer's expected DM surplus net of the cost
of real balances in a submarket with terms `(q, z)` (`z = φ d`) and `n` buyers per seller. -/
noncomputable def postBuyer (P : DMPrefs) (σ r q z n : ℝ) : ℝ :=
  -r * z + σ * min 1 (1 / n) * (P.u q - z)

/-- Nosal and Rocheteau (2011), Ch 4, (4.50), p. 88: a seller's expected DM payoff
`σ min(1, n) [−c(q) + z]`. -/
noncomputable def postSeller (P : DMPrefs) (σ q z n : ℝ) : ℝ := σ * min 1 n * (-P.c q + z)

/-- Nosal and Rocheteau (2011), Ch 4, (4.49)–(4.50), p. 88: a post `(q, z)` with queue `n > 0`
satisfies the market-utility constraint (4.49) at `U`. -/
def PostFeasible (P : DMPrefs) (σ r U q z n : ℝ) : Prop :=
  0 ≤ q ∧ 0 ≤ z ∧ 0 < n ∧ postBuyer P σ r q z n = U

/-- Nosal and Rocheteau (2011), Ch 4, (4.50), p. 88: `(q, z, n)` solves the seller's posting
problem at market utility `U`. -/
def IsPostingSol (P : DMPrefs) (σ r U q z n : ℝ) : Prop :=
  PostFeasible P σ r U q z n ∧
    ∀ q' z' n', PostFeasible P σ r U q' z' n' → postSeller P σ q' z' n' ≤ postSeller P σ q z n

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: the objective defining the upper bound,
`−r c(q) + σ [u(q) − c(q)]`. -/
def ubarObj (P : DMPrefs) (σ r q : ℝ) : ℝ := -r * P.c q + σ * (P.u q - P.c q)

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: the upper bound `Ū^b` of the buyer's expected utility,
attained at `q^ss` (`ubarObj_isMaxOn_iff`). -/
noncomputable def Ubar (P : DMPrefs) (σ r : ℝ) : ℝ := ubarObj P σ r (qss P σ r)

/-- Nosal and Rocheteau (2011), Ch 4, (4.49) with `n = 1`, p. 89: the real payment
`φ d = (σ u(q^ss) − U)/(r + σ)` that delivers market utility `U`. -/
noncomputable def zPost (P : DMPrefs) (σ r U : ℝ) : ℝ := (σ * P.u (qss P σ r) - U) / (r + σ)

/-- Nosal and Rocheteau (2011), Ch 4, (4.53), pp. 89–90: a competitive-posting equilibrium with a
unit measure of sellers `j ∈ J` (probability `μ`) posting `(q j, z j)` with queues `n j ≥ 0`
(`n j = 0`: no market), a measure `N` of buyers of whom `n₀` are inactive, and market utility `U`.
Buyers: `U ≥ 0` (the inactive option), `0 ≤ n₀ ≤ N`, and all participate if `U > 0`. Active
sellers solve (4.50) with nonnegative payoff; inactive sellers have no post with positive payoff.
Clearing (4.53): `N^d = ∫ n dμ = N − n₀ = N^s`. -/
def IsPostingEq {J : Type*} [MeasurableSpace J] (P : DMPrefs) (σ r N U n0 : ℝ) (μ : Measure J)
    (q z n : J → ℝ) : Prop :=
  0 ≤ U ∧ 0 ≤ n0 ∧ n0 ≤ N ∧ (0 < U → n0 = 0) ∧ (∀ j, 0 ≤ n j) ∧
    (∀ j, 0 < n j → IsPostingSol P σ r U (q j) (z j) (n j) ∧
      0 ≤ postSeller P σ (q j) (z j) (n j)) ∧
    (∀ j, n j = 0 → ∀ q' z' n', PostFeasible P σ r U q' z' n' → postSeller P σ q' z' n' ≤ 0) ∧
    ∫ j, n j ∂μ = N - n0

variable {P : DMPrefs} {σ r : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 89: on the buyers' short side, `0 < n ≤ 1`,
`min(1, 1/n) = 1` and `min(1, n) = n`. -/
theorem min_of_le_one {n : ℝ} (hn : 0 < n) (hn1 : n ≤ 1) : min 1 (1 / n) = 1 ∧ min 1 n = n :=
  ⟨min_eq_left (by rw [le_div_iff₀ hn]; linarith), min_eq_right hn1⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 89: with congestion of buyers, `n > 1`,
`min(1, 1/n) = 1/n` and `min(1, n) = 1`. -/
theorem min_of_one_lt {n : ℝ} (hn : 1 < n) : min 1 (1 / n) = 1 / n ∧ min 1 n = 1 :=
  ⟨min_eq_right (by rw [div_le_one (by linarith)]; linarith), min_eq_left hn.le⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: the constrained form of `Ū^b`: with `φ d = c(q)`
(seller paid his cost) and `n = 1`, the buyer's payoff (4.49) is `−r c(q) + σ [u(q) − c(q)]`. -/
theorem postBuyer_c_one (q : ℝ) : postBuyer P σ r q (P.c q) 1 = ubarObj P σ r q := by
  simp [postBuyer, ubarObj]

/-- Nosal and Rocheteau (2011), Ch 4, p. 88 and (4.17): for `0 ≤ q ≤ q*`, the `Ū^b` objective is the
take-it-or-leave-it money-demand objective at `z = c(q)` and `i = r`. -/
theorem demandObj_c {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ P.qstar) :
    demandObj (tS P) σ r (P.c q) = ubarObj P σ r q := by
  have hcq : P.c q ≤ P.c P.qstar := by
    rcases hq.lt_or_eq with h | h
    · exact (P.c_strictMonoOn (Set.mem_Ici.mpr hq0) (Set.mem_Ici.mpr P.qstar_pos.le) h).le
    · rw [h]
  rw [demandObj, tS_eq_g (P.c_nonneg hq0) hcq, g_c hq0, ubarObj, DMPrefs.surplus]

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: beyond `q*` the `Ū^b` objective is strictly below its
value at `q*` (`r > 0`). -/
theorem ubarObj_lt_qstar (hσ : 0 < σ) (hr : 0 < r) {q : ℝ} (hq : P.qstar < q) :
    ubarObj P σ r q < ubarObj P σ r P.qstar := by
  have hs := P.surplus_lt_qstar (P.qstar_pos.le.trans hq.le) hq.ne'
  have hc := P.c_strictMonoOn (Set.mem_Ici.mpr P.qstar_pos.le)
    (Set.mem_Ici.mpr (P.qstar_pos.le.trans hq.le)) hq
  unfold ubarObj
  unfold DMPrefs.surplus at hs
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 88 and (4.52), p. 89 (T4.19): for `σ, r > 0` the
maximisation defining `Ū^b` has a unique solution on `[0, ∞)`, the take-it-or-leave-it
steady-state quantity `q^ss`, which solves (4.52) (`SteadyState.ratio_qss`). -/
theorem ubarObj_isMaxOn_iff (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    IsMaxOn (ubarObj P σ r) (Set.Ici 0) q ↔ q = qss P σ r := by
  have hqs := qss_mem (P := P) hS hσ hr
  have hmaxD : IsMaxOn (demandObj (tS P) σ r) (Set.Ici 0) (P.c (qss P σ r)) :=
    (tioli_isMaxOn_iff hS hσ hr (P.c_nonneg hqs.1.le)).mpr rfl
  have hval : ∀ y, 0 ≤ y → y ≤ P.qstar → ubarObj P σ r y ≤ ubarObj P σ r (qss P σ r) := by
    intro y hy0 hy
    rw [← demandObj_c hy0 hy, ← demandObj_c hqs.1.le hqs.2.le]
    exact hmaxD (Set.mem_Ici.mpr (P.c_nonneg hy0))
  constructor
  · intro hmax
    have hqq : q ≤ P.qstar := by
      by_contra hlt
      have h1 := ubarObj_lt_qstar (P := P) hσ hr (not_le.mp hlt)
      have h2 : ubarObj P σ r P.qstar ≤ ubarObj P σ r q := hmax (Set.mem_Ici.mpr P.qstar_pos.le)
      linarith
    have hmaxc : IsMaxOn (demandObj (tS P) σ r) (Set.Ici 0) (P.c q) := by
      intro z (hz : 0 ≤ z)
      change demandObj (tS P) σ r z ≤ demandObj (tS P) σ r (P.c q)
      rw [demandObj_c hq hqq]
      rcases le_or_gt z (P.c P.qstar) with hzq | hzq
      · have hy : P.cinv z ≤ P.qstar := by
          by_contra hlt
          have := (P.lt_cinv_iff hz P.qstar_pos.le).mp (not_le.mp hlt)
          linarith
        have := P.c_cinv hz
        rw [← this, demandObj_c (P.cinv_nonneg z) hy]
        exact hmax (Set.mem_Ici.mpr (P.cinv_nonneg z))
      · have h1 : demandObj (tS P) σ r z < demandObj (tS P) σ r (P.c P.qstar) := by
          rw [demandObj, demandObj, tS_of_le hzq.le, tS_of_le le_rfl]
          nlinarith
        rw [demandObj_c P.qstar_pos.le le_rfl] at h1
        have h2 : ubarObj P σ r P.qstar ≤ ubarObj P σ r q := hmax (Set.mem_Ici.mpr P.qstar_pos.le)
        linarith
    have hcq := (tioli_isMaxOn_iff hS hσ hr (P.c_nonneg hq)).mp hmaxc
    have := congrArg P.cinv hcq
    rwa [P.cinv_c hq, P.cinv_c (qD_mem hS hσ hr).1.1.le] at this
  · rintro rfl
    intro y (hy : 0 ≤ y)
    change ubarObj P σ r y ≤ ubarObj P σ r (qss P σ r)
    rcases le_or_gt y P.qstar with hyq | hyq
    · exact hval y hy hyq
    · exact (ubarObj_lt_qstar hσ hr hyq).le.trans (hval _ P.qstar_pos.le le_rfl)

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: `−r c(q) + σ [u(q) − c(q)] ≤ Ū^b` for all `q ≥ 0`. -/
theorem ubarObj_le_Ubar (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    ubarObj P σ r q ≤ Ubar P σ r :=
  (ubarObj_isMaxOn_iff hS hσ hr (qss_mem hS hσ hr).1.le).mpr rfl (Set.mem_Ici.mpr hq)

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: a `q ≥ 0` attaining `Ū^b` is `q^ss`. -/
theorem eq_qss_of_Ubar_le (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q)
    (h : Ubar P σ r ≤ ubarObj P σ r q) : q = qss P σ r :=
  (ubarObj_isMaxOn_iff hS hσ hr hq).mp fun _ hy =>
    (ubarObj_le_Ubar hS hσ hr (Set.mem_Ici.mp hy)).trans h

/-- Nosal and Rocheteau (2011), Ch 4, p. 88 (Fig. 4.12): the upper bound is positive, `Ū^b > 0`. -/
theorem Ubar_pos (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) : 0 < Ubar P σ r := by
  have h0 : ubarObj P σ r 0 = 0 := by simp [ubarObj, P.u_zero, P.c_zero]
  rcases (ubarObj_le_Ubar hS hσ hr le_rfl).lt_or_eq with h | h
  · rwa [h0] at h
  · have := eq_qss_of_Ubar_le hS hσ hr le_rfl h.symm.le
    exact absurd this.symm (qss_mem hS hσ hr).1.ne'

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: `Ū^b = σ u(q^ss) − (r + σ) c(q^ss)`. -/
theorem Ubar_eq : Ubar P σ r = σ * P.u (qss P σ r) - (r + σ) * P.c (qss P σ r) := by
  rw [Ubar, ubarObj]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.49), p. 88: `z(U) − c(q^ss) = (Ū^b − U)/(r + σ)`. -/
theorem zPost_sub_c (hr : 0 < r) (hσ : 0 < σ) (U : ℝ) :
    zPost P σ r U - P.c (qss P σ r) = (Ubar P σ r - U) / (r + σ) := by
  rw [zPost, Ubar_eq]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.49), p. 89: the payment `z(U)` gives the buyer exactly
`U` in a submarket with `n = 1`. -/
theorem postBuyer_zPost (hr : 0 < r) (hσ : 0 < σ) (U : ℝ) :
    postBuyer P σ r (qss P σ r) (zPost P σ r U) 1 = U := by
  simp only [postBuyer, zPost, div_one, min_self, mul_one]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: the key inequality behind the four cases: for any post
with `q ≥ 0` and `n > 0`, `U ≤ Ū^b + (r + σ min(1, 1/n)) (c(q) − z)`. -/
theorem postBuyer_le (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {q z n : ℝ} (hq : 0 ≤ q)
    (hn : 0 < n) :
    postBuyer P σ r q z n ≤ Ubar P σ r + (r + σ * min 1 (1 / n)) * (P.c q - z) := by
  have hm0 : 0 < min 1 (1 / n) := lt_min one_pos (by positivity)
  have hm1 : min 1 (1 / n) ≤ 1 := min_le_left _ _
  have hU := ubarObj_le_Ubar hS hσ hr hq
  have hUp := Ubar_pos hS hσ hr
  have hc := P.c_nonneg hq
  have hb : -r * P.c q + σ * min 1 (1 / n) * (P.u q - P.c q) ≤ Ubar P σ r := by
    rcases le_or_gt 0 (P.u q - P.c q) with hs | hs
    · have : σ * min 1 (1 / n) * (P.u q - P.c q) ≤ σ * (P.u q - P.c q) := by
        have := mul_le_mul_of_nonneg_right hm1 hs
        nlinarith
      unfold ubarObj at hU
      linarith
    · have : σ * min 1 (1 / n) * (P.u q - P.c q) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hσ hm0) hs
      nlinarith
  have he : postBuyer P σ r q z n = -r * P.c q + σ * min 1 (1 / n) * (P.u q - P.c q) +
      (r + σ * min 1 (1 / n)) * (P.c q - z) := by
    unfold postBuyer
    ring
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 89, case 3: if `U > 0` then in any feasible submarket the
buyer's match surplus is positive, `u(q) − φ d > 0`. -/
theorem u_sub_pos_of_feasible (hσ : 0 < σ) (hr : 0 < r) {U q z n : ℝ}
    (h : PostFeasible P σ r U q z n) (hU : 0 < U) : 0 < P.u q - z := by
  obtain ⟨_, hz, hn, hb⟩ := h
  have hm0 : 0 < min 1 (1 / n) := lt_min one_pos (by positivity)
  unfold postBuyer at hb
  by_contra hle
  have : σ * min 1 (1 / n) * (P.u q - z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hσ hm0).le (not_lt.mp hle)
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 88, case 1 (T4.19): if `U > Ū^b`, every post satisfying
(4.49) gives the seller a strictly negative payoff, so no seller makes a market. -/
theorem postSeller_neg_of_gt (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {U q z n : ℝ}
    (hU : Ubar P σ r < U) (h : PostFeasible P σ r U q z n) : postSeller P σ q z n < 0 := by
  obtain ⟨hq, _, hn, hb⟩ := h
  have hle := postBuyer_le (z := z) hS hσ hr hq hn
  have hm0 : 0 < min 1 (1 / n) := lt_min one_pos (by positivity)
  have hk : 0 < r + σ * min 1 (1 / n) := by positivity
  have hzc : z < P.c q := by
    by_contra hge
    have : (r + σ * min 1 (1 / n)) * (P.c q - z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith [not_lt.mp hge])
    linarith
  have hs0 : 0 < σ * min 1 n := mul_pos hσ (lt_min one_pos hn)
  unfold postSeller
  exact mul_neg_of_pos_of_neg hs0 (by linarith)

/-- Nosal and Rocheteau (2011), Ch 4, p. 89: if `U ≥ Ū^b`, every feasible post pays the seller at
most `0` (`φ d ≤ c(q)`). -/
theorem postSeller_nonpos_of_le (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {U q z n : ℝ}
    (hU : Ubar P σ r ≤ U) (h : PostFeasible P σ r U q z n) :
    z ≤ P.c q ∧ postSeller P σ q z n ≤ 0 := by
  obtain ⟨hq, _, hn, hb⟩ := h
  have hle := postBuyer_le (z := z) hS hσ hr hq hn
  have hm0 : 0 < min 1 (1 / n) := lt_min one_pos (by positivity)
  have hk : 0 < r + σ * min 1 (1 / n) := by positivity
  have hzc : z ≤ P.c q := by
    by_contra hge
    have : (r + σ * min 1 (1 / n)) * (P.c q - z) < 0 :=
      mul_neg_of_pos_of_neg hk (by linarith [not_le.mp hge])
    linarith
  have hs0 : 0 < σ * min 1 n := mul_pos hσ (lt_min one_pos hn)
  refine ⟨hzc, ?_⟩
  unfold postSeller
  exact mul_nonpos_of_nonneg_of_nonpos hs0.le (by linarith)

/-- Nosal and Rocheteau (2011), Ch 4, p. 89, case 2 (T4.19): at `U = Ū^b` the solutions of (4.50)
are exactly `q = q^ss`, `φ d = c(q^ss)` (the buyer gets the whole surplus) and `0 < n ≤ 1` (buyers
on the short side); the seller's payoff is `0`. -/
theorem isPostingSol_Ubar_iff (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {q z n : ℝ} :
    IsPostingSol P σ r (Ubar P σ r) q z n ↔
      q = qss P σ r ∧ z = P.c (qss P σ r) ∧ 0 < n ∧ n ≤ 1 := by
  have hqs := (qss_mem (P := P) hS hσ hr).1
  have hfeas1 : ∀ n', 0 < n' → n' ≤ 1 →
      PostFeasible P σ r (Ubar P σ r) (qss P σ r) (P.c (qss P σ r)) n' := by
    intro n' hn' hn1
    refine ⟨hqs.le, P.c_nonneg hqs.le, hn', ?_⟩
    rw [postBuyer, (min_of_le_one hn' hn1).1, mul_one, Ubar, ubarObj]
  have hval0 : ∀ n', postSeller P σ (qss P σ r) (P.c (qss P σ r)) n' = 0 := by
    intro n'
    simp [postSeller]
  constructor
  · rintro ⟨hf, hmax⟩
    have hge : 0 ≤ postSeller P σ q z n := by
      have := hmax _ _ _ (hfeas1 1 one_pos le_rfl)
      rwa [hval0] at this
    obtain ⟨hzc, _⟩ := postSeller_nonpos_of_le hS hσ hr le_rfl hf
    obtain ⟨hq, hz, hn, hb⟩ := hf
    have hs0 : 0 < σ * min 1 n := mul_pos hσ (lt_min one_pos hn)
    have hzc' : z = P.c q := by
      by_contra hne
      have hlt : -P.c q + z < 0 := by
        rcases lt_or_gt_of_ne hne with h | h
        · linarith
        · exact absurd h (not_lt.mpr hzc)
      have := mul_neg_of_pos_of_neg hs0 hlt
      unfold postSeller at hge
      linarith
    subst hzc'
    have hm0 : 0 < min 1 (1 / n) := lt_min one_pos (by positivity)
    have hm1 : min 1 (1 / n) ≤ 1 := min_le_left _ _
    have hU := ubarObj_le_Ubar hS hσ hr hq
    have hUp := Ubar_pos hS hσ hr
    unfold postBuyer at hb
    have hsur : 0 < P.u q - P.c q := by
      by_contra hle
      have : σ * min 1 (1 / n) * (P.u q - P.c q) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hσ hm0).le (not_lt.mp hle)
      nlinarith [P.c_nonneg hq]
    have hm : min 1 (1 / n) = 1 := by
      by_contra hne
      have hlt : min 1 (1 / n) < 1 := lt_of_le_of_ne hm1 hne
      have : σ * min 1 (1 / n) * (P.u q - P.c q) < σ * (P.u q - P.c q) := by
        have := mul_lt_mul_of_pos_right hlt hsur
        nlinarith
      unfold ubarObj at hU
      linarith
    have hn1 : n ≤ 1 := by
      have : 1 ≤ 1 / n := by
        have := min_le_right (1 : ℝ) (1 / n)
        rwa [hm] at this
      rw [le_div_iff₀ hn] at this
      linarith
    have hqe : q = qss P σ r := by
      refine eq_qss_of_Ubar_le hS hσ hr hq ?_
      rw [hm, mul_one] at hb
      unfold ubarObj
      linarith
    exact ⟨hqe, by rw [hqe], hn, hn1⟩
  · rintro ⟨rfl, rfl, hn, hn1⟩
    refine ⟨hfeas1 n hn hn1, fun q' z' n' hf' => ?_⟩
    rw [hval0]
    exact (postSeller_nonpos_of_le hS hσ hr le_rfl hf').2

/-- Nosal and Rocheteau (2011), Ch 4, (4.51), p. 89: on the short side (`0 < n ≤ 1`), substituting
`φ d` from (4.49) the seller's payoff is `σ n [−r c(q) + σ (u(q) − c(q)) − U]/(r + σ)`. -/
theorem postSeller_eq_451 (hσ : 0 < σ) (hr : 0 < r) {U q z n : ℝ} (hn : 0 < n) (hn1 : n ≤ 1)
    (h : postBuyer P σ r q z n = U) :
    postSeller P σ q z n = σ * n * ((ubarObj P σ r q - U) / (r + σ)) := by
  obtain ⟨hm, hm'⟩ := min_of_le_one hn hn1
  rw [postBuyer, hm, mul_one] at h
  rw [postSeller, hm', ubarObj, ← h]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 89, cases 3–4: for `U ≥ 0`, every post satisfying (4.49)
pays the seller at most `σ (Ū^b − U)/(r + σ)` (in the form `· (r + σ) ≤ σ (Ū^b − U)`), and if it
attains this bound when `U < Ū^b` then it is `q = q^ss`, `n = 1`, `z = z(U)`. -/
theorem postSeller_le (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {U q z n : ℝ} (hU0 : 0 ≤ U)
    (hUb : U ≤ Ubar P σ r) (h : PostFeasible P σ r U q z n) :
    postSeller P σ q z n * (r + σ) ≤ σ * (Ubar P σ r - U) ∧
      (U < Ubar P σ r → σ * (Ubar P σ r - U) ≤ postSeller P σ q z n * (r + σ) →
        q = qss P σ r ∧ n = 1 ∧ z = zPost P σ r U) := by
  obtain ⟨hq, hz, hn, hb⟩ := h
  have hU := ubarObj_le_Ubar hS hσ hr hq
  have hrs : 0 < r + σ := by linarith
  rcases le_or_gt n 1 with hn1 | hn1
  · -- short side: (4.51)
    have he := postSeller_eq_451 hσ hr hn hn1 hb
    have hval : postSeller P σ q z n * (r + σ) = σ * n * (ubarObj P σ r q - U) := by
      rw [he]
      field_simp
    rw [hval]
    refine ⟨?_, fun hlt hge => ?_⟩
    · rcases le_or_gt (ubarObj P σ r q - U) 0 with hB | hB
      · have : σ * n * (ubarObj P σ r q - U) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_pos hσ hn).le hB
        nlinarith
      · have : σ * n * (ubarObj P σ r q - U) ≤ σ * (ubarObj P σ r q - U) := by
          have := mul_le_mul_of_nonneg_right hn1 hB.le
          nlinarith
        nlinarith
    · have hB : 0 < ubarObj P σ r q - U := by
        by_contra hB
        have : σ * n * (ubarObj P σ r q - U) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_pos hσ hn).le (not_lt.mp hB)
        nlinarith
      have h1 : σ * n * (ubarObj P σ r q - U) ≤ σ * (ubarObj P σ r q - U) := by
        have := mul_le_mul_of_nonneg_right hn1 hB.le
        nlinarith
      have hFq : Ubar P σ r ≤ ubarObj P σ r q := by nlinarith
      have hqe := eq_qss_of_Ubar_le hS hσ hr hq hFq
      have hFe : ubarObj P σ r q = Ubar P σ r := le_antisymm hU hFq
      have hn' : n = 1 := by
        rw [hFe] at hge
        have hpos : 0 < σ * (Ubar P σ r - U) := mul_pos hσ (by linarith)
        nlinarith
      refine ⟨hqe, hn', ?_⟩
      rw [postBuyer, (min_of_le_one hn hn1).1, mul_one] at hb
      rw [zPost, ← hqe, eq_div_iff hrs.ne']
      linarith
  · -- congestion `n > 1`
    obtain ⟨hm, hm'⟩ := min_of_one_lt hn1
    have hn0 : 0 < n := by linarith
    rw [postBuyer, hm] at hb
    have hz' : z * (n * r + σ) = σ * P.u q - n * U := by
      field_simp at hb
      linarith
    have hnr : 0 < n * r + σ := by positivity
    have hkey : (z * (r + σ) - (σ * P.u q - U)) * (n * r + σ) =
        -(σ * (n - 1) * (P.u q * r + U)) := by
      linear_combination (r + σ) * hz'
    have hu0 := P.u_nonneg hq
    have hzle : z * (r + σ) ≤ σ * P.u q - U := by
      by_contra hgt
      have := mul_pos (sub_pos.mpr (not_le.mp hgt)) hnr
      have : 0 ≤ σ * (n - 1) * (P.u q * r + U) := by
        have := mul_pos hσ (sub_pos.mpr hn1)
        positivity
      linarith
    have hval : postSeller P σ q z n * (r + σ) = σ * (z * (r + σ) - P.c q * (r + σ)) := by
      rw [postSeller, hm']
      ring
    have hFq' : ubarObj P σ r q = σ * P.u q - (r + σ) * P.c q := by unfold ubarObj; ring
    rw [hval]
    refine ⟨?_, fun hlt hge => ?_⟩
    · nlinarith
    · exfalso
      have hFq : Ubar P σ r ≤ ubarObj P σ r q := by nlinarith
      have hqe := eq_qss_of_Ubar_le hS hσ hr hq hFq
      have hupos : 0 < P.u q := P.u_pos (hqe ▸ (qss_mem hS hσ hr).1)
      have hzlt : z * (r + σ) < σ * P.u q - U := by
        by_contra hgt
        have h1 := mul_nonneg (sub_nonneg.mpr (not_lt.mp hgt)) hnr.le
        have : 0 < σ * (n - 1) * (P.u q * r + U) := by
          have := mul_pos hσ (sub_pos.mpr hn1)
          have : 0 < P.u q * r + U := by nlinarith
          positivity
        linarith
      nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 89, cases 3 and 4 (T4.19): for `0 ≤ U < Ū^b` the seller's
problem (4.50) has the unique solution `q = q^ss` (so (4.52) holds), `n = 1` and
`φ d = (σ u(q^ss) − U)/(r + σ)`; at `U = 0` this is `φ d = σ u(q^ss)/(r + σ)`. -/
theorem isPostingSol_iff_of_lt (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {U q z n : ℝ}
    (hU0 : 0 ≤ U) (hU : U < Ubar P σ r) :
    IsPostingSol P σ r U q z n ↔ q = qss P σ r ∧ n = 1 ∧ z = zPost P σ r U := by
  have hqs := (qss_mem (P := P) hS hσ hr).1
  have hrs : 0 < r + σ := by linarith
  have hzc := zPost_sub_c (P := P) hr hσ U
  have hfeas : PostFeasible P σ r U (qss P σ r) (zPost P σ r U) 1 := by
    refine ⟨hqs.le, ?_, one_pos, postBuyer_zPost hr hσ U⟩
    have : 0 ≤ (Ubar P σ r - U) / (r + σ) := div_nonneg (by linarith) hrs.le
    linarith [P.c_nonneg hqs.le]
  have hval : postSeller P σ (qss P σ r) (zPost P σ r U) 1 * (r + σ) = σ * (Ubar P σ r - U) := by
    rw [postSeller, min_self, mul_one, show -P.c (qss P σ r) + zPost P σ r U =
      (Ubar P σ r - U) / (r + σ) by linarith]
    field_simp
  constructor
  · rintro ⟨hf, hmax⟩
    have h1 := hmax _ _ _ hfeas
    have h2 : σ * (Ubar P σ r - U) ≤ postSeller P σ q z n * (r + σ) := by
      rw [← hval]
      exact mul_le_mul_of_nonneg_right h1 hrs.le
    exact (postSeller_le hS hσ hr hU0 hU.le hf).2 hU h2
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨hfeas, fun q' z' n' hf' => ?_⟩
    have h1 := (postSeller_le hS hσ hr hU0 hU.le hf').1
    rw [← hval] at h1
    exact le_of_mul_le_mul_right h1 hrs

/-- Nosal and Rocheteau (2011), Ch 4, p. 89: for `0 ≤ U < Ū^b` the optimal seller payoff
`σ (Ū^b − U)/(r + σ)` is strictly positive. -/
theorem postSeller_zPost_pos (hσ : 0 < σ) (hr : 0 < r) {U : ℝ}
    (hU : U < Ubar P σ r) : 0 < postSeller P σ (qss P σ r) (zPost P σ r U) 1 := by
  have hzc := zPost_sub_c (P := P) hr hσ U
  rw [postSeller, min_self, mul_one, show -P.c (qss P σ r) + zPost P σ r U =
    (Ubar P σ r - U) / (r + σ) by linarith]
  exact mul_pos hσ (div_pos (by linarith) (by linarith))

/-- Nosal and Rocheteau (2011), Ch 4, p. 91: `z(Ū^b) = c(q^ss)` and `z(0) = σ u(q^ss)/(r + σ)`. -/
theorem zPost_Ubar_zero (hσ : 0 < σ) (hr : 0 < r) :
    zPost P σ r (Ubar P σ r) = P.c (qss P σ r) ∧
      zPost P σ r 0 = σ * P.u (qss P σ r) / (r + σ) := by
  have h := zPost_sub_c (P := P) hr hσ (Ubar P σ r)
  rw [sub_self, zero_div, sub_eq_zero] at h
  exact ⟨h, by rw [zPost, sub_zero]⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 91: for `U ∈ [0, Ū^b]`,
`z(U) ∈ [c(q^ss), σ u(q^ss)/(r + σ)]`, and `z` is strictly decreasing in `U`. -/
theorem zPost_mem (hσ : 0 < σ) (hr : 0 < r) {U : ℝ} (hU : U ∈ Set.Icc 0 (Ubar P σ r)) :
    zPost P σ r U ∈ Set.Icc (P.c (qss P σ r)) (σ * P.u (qss P σ r) / (r + σ)) := by
  have hrs : 0 < r + σ := by linarith
  have hzc := zPost_sub_c (P := P) hr hσ U
  refine ⟨?_, ?_⟩
  · have : 0 ≤ (Ubar P σ r - U) / (r + σ) := div_nonneg (by linarith [hU.2]) hrs.le
    linarith
  · rw [zPost]
    exact div_le_div_of_nonneg_right (by linarith [hU.1]) hrs.le

namespace IsPostingEq

variable {J : Type*} [MeasurableSpace J] {μ : Measure J} [IsProbabilityMeasure μ]
  {N U n0 : ℝ} {q z n : J → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Nosal and Rocheteau (2011), Ch 4, p. 88, case 1 (T4.19): in any posting equilibrium with
`N > 0` buyers, `U ≤ Ū^b` (`U > Ū^b` is inconsistent with an equilibrium). -/
theorem U_le_Ubar (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) (hN : 0 < N)
    (h : IsPostingEq P σ r N U n0 μ q z n) : U ≤ Ubar P σ r := by
  obtain ⟨_, _, _, hbuy, hn0, hact, _, hclr⟩ := h
  by_contra hgt
  have hgt' := not_le.mp hgt
  have hzero : ∀ j, n j = 0 := by
    intro j
    rcases (hn0 j).lt_or_eq with hpos | heq
    · obtain ⟨⟨hf, _⟩, hge⟩ := hact j hpos
      exact absurd hge (not_le.mpr (postSeller_neg_of_gt hS hσ hr hgt' hf))
    · exact heq.symm
  have hint : ∫ j, n j ∂μ = 0 := by simp [hzero]
  have := hbuy ((Ubar_pos hS hσ hr).trans hgt')
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, pp. 89–90 (points 3–4): if `U < Ū^b`, every seller makes a
market with `n j = 1`, posts `q^ss` and `z(U)`, and `N^d = ∫ n dμ = 1`. -/
theorem of_lt_Ubar (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r)
    (h : IsPostingEq P σ r N U n0 μ q z n) (hU : U < Ubar P σ r) :
    (∀ j, n j = 1 ∧ q j = qss P σ r ∧ z j = zPost P σ r U) ∧ ∫ j, n j ∂μ = 1 := by
  obtain ⟨hU0, _, _, _, hn0, hact, hinact, _⟩ := h
  have hall : ∀ j, n j = 1 ∧ q j = qss P σ r ∧ z j = zPost P σ r U := by
    intro j
    rcases (hn0 j).lt_or_eq with hpos | heq
    · obtain ⟨hq, hn, hz⟩ := (isPostingSol_iff_of_lt hS hσ hr hU0 hU).mp (hact j hpos).1
      exact ⟨hn, hq, hz⟩
    · exfalso
      have hfe := ((isPostingSol_iff_of_lt (P := P) (q := qss P σ r) (z := zPost P σ r U)
        (n := 1) hS hσ hr hU0 hU).mpr ⟨rfl, rfl, rfl⟩).1
      have := hinact j heq.symm _ _ _ hfe
      exact absurd this (not_le.mpr (postSeller_zPost_pos hσ hr hU))
  refine ⟨hall, ?_⟩
  have : n = fun _ => 1 := funext fun j => (hall j).1
  simp [this]

/-- Nosal and Rocheteau (2011), Ch 4, p. 90 (point 2): if `U = Ū^b`, every seller has
`0 ≤ n j ≤ 1`, active sellers post `q^ss` and `z = c(q^ss)`, and `0 ≤ ∫ n dμ ≤ 1`. -/
theorem of_eq_Ubar (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r)
    (h : IsPostingEq P σ r N (Ubar P σ r) n0 μ q z n) :
    (∀ j, 0 ≤ n j ∧ n j ≤ 1) ∧ (∀ j, 0 < n j → q j = qss P σ r ∧ z j = P.c (qss P σ r)) ∧
      ∫ j, n j ∂μ ≤ 1 := by
  obtain ⟨_, _, _, _, hn0, hact, _, _⟩ := h
  have hle : ∀ j, 0 ≤ n j ∧ n j ≤ 1 := by
    intro j
    rcases (hn0 j).lt_or_eq with hpos | heq
    · exact ⟨hn0 j, ((isPostingSol_Ubar_iff hS hσ hr).mp (hact j hpos).1).2.2.2⟩
    · rw [← heq]
      exact ⟨le_rfl, zero_le_one⟩
  refine ⟨hle, fun j hj => ?_, ?_⟩
  · obtain ⟨hq, hz, _⟩ := (isPostingSol_Ubar_iff hS hσ hr).mp (hact j hj).1
    exact ⟨hq, hz⟩
  · have := integral_mono_of_nonneg (μ := μ) (f := n) (g := fun _ => (1 : ℝ))
      (ae_of_all _ fun j => (hle j).1) (integrable_const 1) (ae_of_all _ fun j => (hle j).2)
    simpa using this

/-- Nosal and Rocheteau (2011), Ch 4, p. 90 (T4.19, `N > 1`): `U = 0`, a measure `N − 1` of buyers
is inactive, every seller has `n j = 1` and posts `q^ss` with `φ d = σ u(q^ss)/(r + σ)`. -/
theorem of_one_lt (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) (hN : 1 < N)
    (h : IsPostingEq P σ r N U n0 μ q z n) :
    U = 0 ∧ n0 = N - 1 ∧
      ∀ j, n j = 1 ∧ q j = qss P σ r ∧ z j = σ * P.u (qss P σ r) / (r + σ) := by
  have hUle := h.U_le_Ubar hS hσ hr (by linarith)
  have hclr := h.2.2.2.2.2.2.2
  have hbuy := h.2.2.2.1
  have hU0 := h.1
  rcases hUle.lt_or_eq with hlt | heq
  · obtain ⟨hall, hint⟩ := h.of_lt_Ubar hS hσ hr hlt
    have hn0 : n0 = N - 1 := by linarith
    have hU : U = 0 := by
      rcases hU0.lt_or_eq with hpos | hz
      · have := hbuy hpos
        linarith
      · exact hz.symm
    refine ⟨hU, hn0, fun j => ⟨(hall j).1, (hall j).2.1, ?_⟩⟩
    rw [(hall j).2.2, hU, (zPost_Ubar_zero hσ hr).2]
  · exfalso
    subst heq
    have hint := (h.of_eq_Ubar hS hσ hr).2.2
    have := hbuy (Ubar_pos hS hσ hr)
    linarith

/-- Nosal and Rocheteau (2011), Ch 4, pp. 90–91 (T4.19, `N < 1`): `U = Ū^b`, all buyers are
active, every `n j ≤ 1`, and active sellers post `q^ss` with `φ d = c(q^ss)` (the
take-it-or-leave-it outcome, `φ d = φ^ss M`). -/
theorem of_lt_one (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) (hN0 : 0 < N) (hN : N < 1)
    (h : IsPostingEq P σ r N U n0 μ q z n) :
    U = Ubar P σ r ∧ n0 = 0 ∧ (∀ j, n j ≤ 1) ∧
      ∀ j, 0 < n j → q j = qss P σ r ∧ z j = P.c (qss P σ r) := by
  have hclr := h.2.2.2.2.2.2.2
  have hn00 := h.2.1
  have hUe : U = Ubar P σ r := by
    rcases (h.U_le_Ubar hS hσ hr hN0).lt_or_eq with hlt | heq
    · have := (h.of_lt_Ubar hS hσ hr hlt).2
      linarith
    · exact heq
  subst hUe
  have hn0 := h.2.2.2.1 (Ubar_pos hS hσ hr)
  obtain ⟨hle, hact, _⟩ := h.of_eq_Ubar hS hσ hr
  exact ⟨rfl, hn0, fun j => (hle j).2, hact⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 91 (T4.19, `N = 1`): `U ∈ [0, Ū^b]`, all buyers are
active, `n j = 1` for almost every seller, and active sellers post `q^ss` (so (4.52) holds) with
`φ d = z(U) ∈ [c(q^ss), σ u(q^ss)/(r + σ)]`. -/
theorem of_eq_one (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) (hN : N = 1)
    (h : IsPostingEq P σ r N U n0 μ q z n) :
    U ∈ Set.Icc 0 (Ubar P σ r) ∧ n0 = 0 ∧ (n =ᵐ[μ] fun _ => 1) ∧
      ∀ j, 0 < n j → q j = qss P σ r ∧ z j = zPost P σ r U ∧
        z j ∈ Set.Icc (P.c (qss P σ r)) (σ * P.u (qss P σ r) / (r + σ)) := by
  have hclr := h.2.2.2.2.2.2.2
  have hU0 := h.1
  have hUle := h.U_le_Ubar hS hσ hr (by rw [hN]; exact one_pos)
  have hmem : U ∈ Set.Icc 0 (Ubar P σ r) := ⟨hU0, hUle⟩
  rcases hUle.lt_or_eq with hlt | heq
  · obtain ⟨hall, hint⟩ := h.of_lt_Ubar hS hσ hr hlt
    refine ⟨hmem, by linarith, ae_of_all _ fun j => (hall j).1, fun j _ => ?_⟩
    refine ⟨(hall j).2.1, (hall j).2.2, ?_⟩
    rw [(hall j).2.2]
    exact zPost_mem hσ hr hmem
  · subst heq
    have hn0 := h.2.2.2.1 (Ubar_pos hS hσ hr)
    obtain ⟨hle, hact, _⟩ := h.of_eq_Ubar hS hσ hr
    have hint : ∫ j, n j ∂μ = 1 := by rw [hclr, hN, hn0, sub_zero]
    have hni : Integrable n μ := by
      by_contra hni
      rw [integral_undef hni] at hint
      exact zero_ne_one hint
    have hae : n =ᵐ[μ] fun _ => 1 := by
      refine (integral_eq_iff_of_ae_le hni (integrable_const 1)
        (ae_of_all _ fun j => (hle j).2)).mp ?_
      simpa using hint
    refine ⟨hmem, hn0, hae, fun j hj => ?_⟩
    obtain ⟨hq, hz⟩ := hact j hj
    have hzU := (zPost_Ubar_zero (P := P) hσ hr).1
    refine ⟨hq, by rw [hz, hzU], ?_⟩
    rw [hz]
    exact ⟨le_rfl, by rw [← hzU]; exact (zPost_mem hσ hr hmem).2⟩

end IsPostingEq

variable {J : Type*} [MeasurableSpace J] (μ : Measure J) [IsProbabilityMeasure μ] {N : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 90 (T4.19, existence for `N > 1`): `U = 0`, `n₀ = N − 1`,
every seller posts `q^ss`, `φ d = z(0) = σ u(q^ss)/(r + σ)` with `n = 1`, is an equilibrium. -/
theorem isPostingEq_of_one_lt (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) (hN : 1 < N) :
    IsPostingEq P σ r N 0 (N - 1) μ (fun _ => qss P σ r) (fun _ => zPost P σ r 0)
      (fun _ => 1) := by
  have hUb := Ubar_pos (P := P) hS hσ hr
  refine ⟨le_rfl, by linarith, by linarith, fun h => absurd h (lt_irrefl 0), fun _ => zero_le_one,
    fun _ _ => ⟨(isPostingSol_iff_of_lt hS hσ hr le_rfl hUb).mpr ⟨rfl, rfl, rfl⟩,
      (postSeller_zPost_pos hσ hr hUb).le⟩, fun _ h => absurd h one_ne_zero, ?_⟩
  simp

/-- Nosal and Rocheteau (2011), Ch 4, pp. 90–91 (T4.19, existence for `0 < N < 1`): `U = Ū^b`,
`n₀ = 0`, every seller posts `q^ss`, `φ d = c(q^ss)` with `n = N`, is an equilibrium. -/
theorem isPostingEq_of_lt_one (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) (hN0 : 0 < N)
    (hN : N < 1) :
    IsPostingEq P σ r N (Ubar P σ r) 0 μ (fun _ => qss P σ r) (fun _ => P.c (qss P σ r))
      (fun _ => N) := by
  have hUb := Ubar_pos (P := P) hS hσ hr
  refine ⟨hUb.le, le_rfl, hN0.le, fun _ => rfl, fun _ => hN0.le,
    fun _ _ => ⟨(isPostingSol_Ubar_iff hS hσ hr).mpr ⟨rfl, rfl, hN0, hN.le⟩, ?_⟩,
    fun _ h => absurd h hN0.ne', ?_⟩
  · simp [postSeller]
  · simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 91 (T4.19, existence for `N = 1`): for every
`U ∈ [0, Ū^b]`, every seller posting `q^ss`, `φ d = z(U)` with `n = 1` and no inactive buyers is
an equilibrium. -/
theorem isPostingEq_of_eq_one (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {U : ℝ}
    (hU : U ∈ Set.Icc 0 (Ubar P σ r)) :
    IsPostingEq P σ r 1 U 0 μ (fun _ => qss P σ r) (fun _ => zPost P σ r U) (fun _ => 1) := by
  have hzc := zPost_sub_c (P := P) hr hσ U
  have hsol : IsPostingSol P σ r U (qss P σ r) (zPost P σ r U) 1 := by
    rcases hU.2.lt_or_eq with hlt | heq
    · exact (isPostingSol_iff_of_lt hS hσ hr hU.1 hlt).mpr ⟨rfl, rfl, rfl⟩
    · subst heq
      exact (isPostingSol_Ubar_iff hS hσ hr).mpr
        ⟨rfl, (zPost_Ubar_zero hσ hr).1, one_pos, le_rfl⟩
  have hval : 0 ≤ postSeller P σ (qss P σ r) (zPost P σ r U) 1 := by
    rw [postSeller, min_self, mul_one, show -P.c (qss P σ r) + zPost P σ r U =
      (Ubar P σ r - U) / (r + σ) by linarith]
    exact mul_nonneg hσ.le (div_nonneg (by linarith [hU.2]) (by linarith))
  refine ⟨hU.1, le_rfl, zero_le_one, fun _ => rfl, fun _ => zero_le_one,
    fun _ _ => ⟨hsol, hval⟩, fun _ h => absurd h one_ne_zero, ?_⟩
  simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 91 (T4.19, indeterminacy for `N = 1`): the equilibrium
buyer utilities are exactly `[0, Ū^b]`. -/
theorem setOf_U_eq_one (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) :
    {U | ∃ (n0 : ℝ) (q z n : J → ℝ), IsPostingEq P σ r 1 U n0 μ q z n} =
      Set.Icc 0 (Ubar P σ r) := by
  ext U
  constructor
  · rintro ⟨n0, q, z, n, h⟩
    exact (h.of_eq_one hS hσ hr rfl).1
  · intro hU
    exact ⟨0, _, _, _, isPostingEq_of_eq_one μ hS hσ hr hU⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 91 (T4.19, `N = 1`): the equilibrium real payments
`φ d = z(U)`, `U ∈ [0, Ū^b]`, fill the nondegenerate interval `[c(q^ss), σ u(q^ss)/(r + σ)]`,
so the value of money `φ = φ d / M` is indeterminate. -/
theorem setOf_zPost_eq_one (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) :
    zPost P σ r '' Set.Icc 0 (Ubar P σ r) =
        Set.Icc (P.c (qss P σ r)) (σ * P.u (qss P σ r) / (r + σ)) ∧
      P.c (qss P σ r) < σ * P.u (qss P σ r) / (r + σ) := by
  have hrs : 0 < r + σ := by linarith
  have hUb := Ubar_pos (P := P) hS hσ hr
  have hUe := Ubar_eq (P := P) (σ := σ) (r := r)
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact zPost_mem hσ hr hU
  · intro w hw
    have h1 := hw.1
    have h2 := (le_div_iff₀ hrs).mp hw.2
    refine ⟨σ * P.u (qss P σ r) - (r + σ) * w, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [zPost]
    field_simp
    ring
  · rw [lt_div_iff₀ hrs]
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, pp. 88–91, example `u = 2√q`, `c = q` (non-vacuity):
`Ū^b = σ²/(σ + r)`, and the posted payments range from `c(q^ss) = σ²/(σ + r)²` (`N < 1`) to
`z(0) = 2σ²/(σ + r)²` (`N > 1`). -/
theorem sqrtLinear_Ubar (hσ : 0 < σ) (hr : 0 < r) :
    Ubar Examples.sqrtLinear σ r = σ ^ 2 / (σ + r) ∧
      Examples.sqrtLinear.c (qss Examples.sqrtLinear σ r) = σ ^ 2 / (σ + r) ^ 2 ∧
      zPost Examples.sqrtLinear σ r 0 = 2 * σ ^ 2 / (σ + r) ^ 2 := by
  have hq := (sqrtLinear_qss hσ hr (M := 1)).1
  have hsr : 0 < σ + r := by linarith
  have hu : Examples.sqrtLinear.u (qss Examples.sqrtLinear σ r) = 2 * (σ / (σ + r)) := by
    rw [hq]
    change 2 * Real.sqrt ((σ / (σ + r)) ^ 2) = _
    rw [Real.sqrt_sq (div_pos hσ hsr).le]
  have hc : Examples.sqrtLinear.c (qss Examples.sqrtLinear σ r) = (σ / (σ + r)) ^ 2 := hq
  refine ⟨?_, ?_, ?_⟩
  · rw [Ubar_eq, hu, hc]
    field_simp
    ring
  · rw [hc, div_pow]
  · rw [zPost, hu]
    field_simp
    ring

end NosalRocheteau.MoneyInEquilibrium.CompetitivePosting

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Shi's (1997) large-household model

Nosal and Rocheteau (2011), Chapter 4, Appendix, pp. 94–97, eqs. (4.54)–(4.60) (T4.20).

A household has a unit measure of buyers and of sellers who pool their money at the end of each
period. Buyers make take-it-or-leave-it offers `(q, d)` valued by sellers at the common marginal
value of money `Φ`, so (4.54) `Φ d = c(q)`, subject to (4.55) `d ≤ m`; the household solves
(4.56) `V(m) = max {σ [u(q) − c(Q)] + β V(m₊₁)}` with (4.57) `m₊₁ − m = σ (D − d)`. With the
multiplier `λ` of (4.55) and `q = c⁻¹(Φ d)`, the book writes the problem as the Lagrangian
`σ [u(c⁻¹(Φ d)) − c(Q)] + β V(m + σ (D − d)) + σ λ (m − d)` (`householdObj`). We prove its
partial derivatives: in `d` it is `σ [Φ u'(q)/c'(q) − β V'(m₊₁) − λ]`, so with `φ = β V'(m₊₁)` the
first-order condition is exactly (4.58) `u'(q)/c'(q) = (λ + φ)/Φ` (`hasDerivAt_householdObj_d`,
`foc_d_iff`); in `m` it is `β V'(m₊₁) + σ λ`, the right side of the envelope condition (4.60)
(`hasDerivAt_householdObj_m`). The envelope theorem itself (`V'(m) = φ₋₁/β` equals this partial
derivative) is not proved: as the book does, the first-order conditions are taken as the
definition of equilibrium.

A steady-state, symmetric, monetary equilibrium (p. 97, `IsShiEq`) is `(q, λ, d, φ)` with
`Φ = φ = φ₋₁`, `m = M`, `(D, Q) = (d, q)`, satisfying (4.54), (4.58), (4.59) `λ (d − M) = 0`,
(4.60) `φ₋₁/β = σ λ + φ`, and `φ > 0`. For `0 < β < 1`, `r = 1/β − 1`, `σ, M > 0` it exists and
is unique (`isShiEq_iff`): `r φ = σ λ`, so `λ > 0` and `d = M`; `u'(q)/c'(q) = 1 + r/σ`, the
condition (4.17) of Section 4.1, so `q = q^ss < q*` (`ratio_of_isShiEq`, `lt_qstar_of_isShiEq`);
and `φ = c(q^ss)/M = φ^ss`. Comparative statics in `r` and `σ` are those of `q^ss`
(`SteadyState.qss_strictAntiOn_r`, `SteadyState.qss_strictMonoOn_sigma`). Example
`u = 2√q`, `c = q`: `q = (σ/(σ + r))²`, `φ = q/M` (`sqrtLinear_isShiEq`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.LargeHousehold

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand NosalRocheteau.MoneyInEquilibrium.SteadyState

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 96: the household's Lagrangian
`σ [u(c⁻¹(Φ d)) − c(Q)] + β V(m + σ (D − d)) + σ λ (m − d)` of (4.56)–(4.57) with (4.54) as
`q = c⁻¹(Φ d)` and multiplier `λ` on (4.55). -/
noncomputable def householdObj (P : DMPrefs) (σ β Φ Q D lam : ℝ) (V : ℝ → ℝ) (m d : ℝ) : ℝ :=
  σ * (P.u (P.cinv (Φ * d)) - P.c Q) + β * V (m + σ * (D - d)) + σ * lam * (m - d)

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97: a steady-state, symmetric, monetary
equilibrium `(q, λ, d, φ)` with `Φ = φ₋₁ = φ`, `m = M`, `(D, Q) = (d, q)`: (4.54) `φ d = c(q)`,
(4.58) `u'(q)/c'(q) = (λ + φ)/φ`, (4.59) `λ (d − M) = 0`, (4.60) `φ/β = σ λ + φ`, and `φ > 0`
(and `q ≥ 0`). -/
def IsShiEq (P : DMPrefs) (β σ M q lam d φ : ℝ) : Prop :=
  0 ≤ q ∧ φ * d = P.c q ∧ ratio P q = (lam + φ) / φ ∧ lam * (d - M) = 0 ∧
    φ / β = σ * lam + φ ∧ 0 < φ

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), Ch 4, (4.58), p. 96: the derivative of the household's Lagrangian
with respect to the payment `d` (`Φ d > 0`, `V` differentiable at `m₊₁ = m + σ (D − d)` with
derivative `V₁`) is `σ [Φ u'(q)/c'(q) − β V₁ − λ]`, `q = c⁻¹(Φ d)`. -/
theorem hasDerivAt_householdObj_d (hS : P.Smooth) {σ β Φ Q D lam m d V1 : ℝ} {V : ℝ → ℝ}
    (hy : 0 < Φ * d) (hV : HasDerivAt V V1 (m + σ * (D - d))) :
    HasDerivAt (fun d => householdObj P σ β Φ Q D lam V m d)
      (σ * (Φ * ratio P (P.cinv (Φ * d)) - β * V1 - lam)) d := by
  have h1 : HasDerivAt (fun d => P.u (P.cinv (Φ * d))) (ratio P (P.cinv (Φ * d)) * Φ) d := by
    have hin : HasDerivAt (fun d => Φ * d) Φ d := by
      simpa using (hasDerivAt_id d).const_mul Φ
    exact (hS.hasDerivAt_u_cinv hy).comp d hin
  have h2 : HasDerivAt (fun d => m + σ * (D - d)) (-σ) d := by
    have := (((hasDerivAt_const d D).sub (hasDerivAt_id d)).const_mul σ).const_add m
    exact this.congr_deriv (by ring)
  have h3 : HasDerivAt (fun d => V (m + σ * (D - d))) (V1 * -σ) d := hV.comp d h2
  have h4 : HasDerivAt (fun d => σ * lam * (m - d)) (σ * lam * (0 - 1)) d :=
    ((hasDerivAt_const d m).sub (hasDerivAt_id d)).const_mul (σ * lam)
  have := (((h1.sub (hasDerivAt_const d (P.c Q))).const_mul σ).add (h3.const_mul β)).add h4
  exact this.congr_deriv (by ring)

/-- Nosal and Rocheteau (2011), Ch 4, (4.58), p. 96: for `σ, Φ > 0`, with `φ = β V₁ = β V'(m₊₁)`,
the first-order condition in `d` holds iff `u'(q)/c'(q) = (λ + φ)/Φ`, `q = c⁻¹(Φ d)`. -/
theorem foc_d_iff {σ Φ lam φ q : ℝ} (hσ : 0 < σ) (hΦ : 0 < Φ) :
    σ * (Φ * ratio P q - φ - lam) = 0 ↔ ratio P q = (lam + φ) / Φ := by
  rw [mul_eq_zero, or_iff_right hσ.ne', eq_div_iff hΦ.ne']
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.60), p. 96: the derivative of the household's Lagrangian
with respect to its money holdings `m` is `β V'(m₊₁) + σ λ`, the right side of the envelope
condition `φ₋₁/β = V'(m) = φ + σ λ`. -/
theorem hasDerivAt_householdObj_m {σ β Φ Q D lam m d V1 : ℝ} {V : ℝ → ℝ}
    (hV : HasDerivAt V V1 (m + σ * (D - d))) :
    HasDerivAt (fun m => householdObj P σ β Φ Q D lam V m d) (β * V1 + σ * lam) m := by
  have h2 : HasDerivAt (fun m => m + σ * (D - d)) 1 m := by
    simpa using (hasDerivAt_id m).add_const (σ * (D - d))
  have h3 : HasDerivAt (fun m => V (m + σ * (D - d))) (V1 * 1) m := hV.comp m h2
  have h4 : HasDerivAt (fun m => σ * lam * (m - d)) (σ * lam * 1) m := by
    simpa using ((hasDerivAt_id m).sub_const d).const_mul (σ * lam)
  have := ((hasDerivAt_const m (σ * (P.u (P.cinv (Φ * d)) - P.c Q))).add
    (h3.const_mul β)).add h4
  exact this.congr_deriv (by ring)

variable {β σ M : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97 (T4.20): in a steady-state symmetric
monetary equilibrium, `r φ = σ λ` (from (4.60)), hence `λ > 0`, `d = M` (from (4.59)) and
`u'(q)/c'(q) = 1 + λ/φ = 1 + r/σ` (from (4.58)), with `r = 1/β − 1`. -/
theorem ratio_of_isShiEq (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) {q lam d φ : ℝ}
    (h : IsShiEq P β σ M q lam d φ) :
    lam = Env.rate β * φ / σ ∧ 0 < lam ∧ d = M ∧ ratio P q = 1 + Env.rate β / σ := by
  obtain ⟨_, _, hrat, hcs, henv, hφ⟩ := h
  have hr := Env.rate_pos hβ0 hβ1
  have hlam : lam = Env.rate β * φ / σ := by
    rw [Env.rate, eq_div_iff hσ.ne']
    rw [div_eq_iff hβ0.ne'] at henv
    field_simp
    linarith
  have hlpos : 0 < lam := by rw [hlam]; positivity
  have hd : d = M := by
    have := (mul_eq_zero.mp hcs).resolve_left hlpos.ne'
    linarith
  refine ⟨hlam, hlpos, hd, ?_⟩
  rw [hrat, hlam]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97 (T4.20): for `0 < β < 1`, `σ > 0`, `M > 0`
the steady-state symmetric monetary equilibrium exists and is unique:
`q = q^ss` (the solution of (4.17)), `λ = r φ/σ`, `d = M` and `φ = c(q^ss)/M = φ^ss`. -/
theorem isShiEq_iff (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M)
    {q lam d φ : ℝ} :
    IsShiEq P β σ M q lam d φ ↔
      q = qss P σ (Env.rate β) ∧ lam = Env.rate β * φ / σ ∧ d = M ∧
        φ = phiss P σ (Env.rate β) M := by
  have hr := Env.rate_pos hβ0 hβ1
  constructor
  · intro h
    obtain ⟨hlam, _, hd, hrat⟩ := ratio_of_isShiEq hβ0 hβ1 hσ h
    obtain ⟨hq0, hφd, _, _, _, hφ⟩ := h
    have hcq : 0 < P.c q := by rw [← hφd, hd]; exact mul_pos hφ hM
    have hq : 0 < q := by
      rcases hq0.lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq, P.c_zero] at hcq
        exact absurd hcq (lt_irrefl 0)
    have hqe : q = qss P σ (Env.rate β) := (eq_qD_iff hS hσ hr hq).mp hrat
    refine ⟨hqe, hlam, hd, ?_⟩
    rw [phiss, ← hqe, ← hφd, hd, mul_div_cancel_right₀ _ hM.ne']
  · rintro ⟨hq, hlam, hd, hφ⟩
    have hqs := qss_mem (P := P) hS hσ hr
    have hφpos : 0 < φ := by rw [hφ]; exact phiss_pos hS hσ hr hM
    refine ⟨hq ▸ hqs.1.le, ?_, ?_, ?_, ?_, hφpos⟩
    · rw [hd, hφ, hq, phiss_mul hM]
    · rw [hq, ratio_qss hS hσ hr, hlam]
      field_simp
      ring
    · rw [hd, sub_self, mul_zero]
    · rw [hlam, Env.rate]
      field_simp
      ring

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97 (T4.20, existence): the equilibrium
`(q^ss, r φ^ss/σ, M, φ^ss)`. -/
theorem isShiEq_qss (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M) :
    IsShiEq P β σ M (qss P σ (Env.rate β))
      (Env.rate β * phiss P σ (Env.rate β) M / σ) M (phiss P σ (Env.rate β) M) :=
  (isShiEq_iff hS hβ0 hβ1 hσ hM).mpr ⟨rfl, rfl, rfl, rfl⟩

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97: for all `r > 0` the quantities traded are
inefficiently low, `0 < q < q*`. -/
theorem lt_qstar_of_isShiEq (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hM : 0 < M) {q lam d φ : ℝ} (h : IsShiEq P β σ M q lam d φ) : 0 < q ∧ q < P.qstar := by
  have hq := ((isShiEq_iff hS hβ0 hβ1 hσ hM).mp h).1
  rw [hq]
  exact qss_mem hS hσ (Env.rate_pos hβ0 hβ1)

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97, example `u = 2√q`, `c = q` (non-vacuity):
the equilibrium is `q = (σ/(σ + r))²`, `λ = r φ/σ`, `d = M`, `φ = (σ/(σ + r))²/M`. -/
theorem sqrtLinear_isShiEq (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M) :
    IsShiEq Examples.sqrtLinear β σ M ((σ / (σ + Env.rate β)) ^ 2)
      (Env.rate β * ((σ / (σ + Env.rate β)) ^ 2 / M) / σ) M
      ((σ / (σ + Env.rate β)) ^ 2 / M) := by
  have h := sqrtLinear_qss (M := M) hσ (Env.rate_pos hβ0 hβ1)
  have := isShiEq_qss Examples.sqrtLinear_smooth hβ0 hβ1 hσ hM
  rwa [h.1, h.2] at this

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97, power family `u = q^(1−a)/(1−a)`,
`c = q^(1+b)/(1+b)` with `b > 0` (non-vacuity, strictly convex cost): a steady-state symmetric
monetary equilibrium exists. -/
theorem powerPrefs_exists_isShiEq {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M) :
    ∃ q lam d φ, IsShiEq (Examples.powerPrefs a b ha0 ha1 hb.le) β σ M q lam d φ :=
  ⟨_, _, _, _, isShiEq_qss (Examples.powerPrefs_smooth a b ha0 ha1 hb.le) hβ0 hβ1 hσ hM⟩

end NosalRocheteau.MoneyInEquilibrium.LargeHousehold

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The general portfolio lemma

Nosal and Rocheteau (2011), the shared money core of Chapter 6 (6.9)–(6.18), pp. 133–135,
Chapter 10 ((10.4)–(10.6) p. 255, (10.14)–(10.16) p. 261, (10.20)–(10.22) p. 264,
(10.33)–(10.35) pp. 271–272, (10.38)–(10.41) p. 273) and Chapter 11 ((11.5) p. 288, (11.12)
p. 292, (11.30)–(11.33) p. 302).

A buyer chooses holdings `x_k ≥ 0` of finitely many assets `k`; holding one unit of asset `k`
costs `c_k` (in the book: `r` for money at a constant price, `i` with inflation,
`(1 − βR)/(βR)` for capital, `(r − r_b)/(1 + r_b)` for bonds, `r(p_k − p_k*)` for a Lucas tree)
and delivers `g_k ≥ 0` units of liquidity in the DM (`g_k = 0`: illiquid). The problem is
`max_{x ≥ 0} −Σ c_k x_k + σ S(Σ g_k x_k)` (`objective`, `IsOptimal`).

With the best ratio `ρ = min_{g_k > 0} c_k/g_k` (`bestRatio`, characterised by `IsBestRatio`):
* reduction: `objective ≤ −ρΩ + σS(Ω)` at `Ω = Σ g_k x_k`, with equality iff only best-ratio
  assets are held (`objective_eq_reduced_iff`), and every `Ω ≥ 0` is attained by a best asset;
* `isOptimal_iff`: `x` is optimal iff it holds only assets with `c_k = ρ g_k` and its aggregate
  maximises the reduced problem of `PortfolioSurplus` — no assumption on `S` or `σ`;
* (i) existence: for a `SurplusShape` and `σ > 0`, an optimum exists iff every cost is
  nonnegative (`exists_isOptimal_iff`; for liquid assets this is `ρ ≥ 0`, so it always holds
  with `c_k > 0`), including the degenerate case with no liquid asset;
* (ii) every optimum holds only assets with `c_k/g_k = ρ`, and illiquid ones only if free;
  this also follows, with no assumption on `S`, from the swap argument
  (`IsOptimal.cost_mul_le`), which holds as well with exogenous upper bounds on holdings
  (`IsOptimalBelow.cost_mul_le`);
* (iii) the composition among tied assets is indeterminate (`IsOptimal.of_aggregate_eq`,
  `isOptimal_split`);
* (iv) the optimal aggregate solves the reduced problem (KKT forms, uniqueness for `ρ > 0`,
  `Ω ≥ Ω*` iff `ρ = 0`, antitone in `ρ`: see `PortfolioSurplus`), transported here.
-/

namespace NosalRocheteau.MoneyInEquilibrium.PortfolioLemma

open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus

variable {ι : Type*} [Fintype ι]

/-- Nosal and Rocheteau (2011), p. 255 (`φm + Rk`), p. 273 (`φ(m + gb)`), p. 301
(`ℓ = z + Σ ν_k a_k (p_k + κ_k)`): the liquid wealth `Ω = Σ g_k x_k` of a portfolio. -/
def aggregate (g x : ι → ℝ) : ℝ := ∑ k, g k * x k

/-- Nosal and Rocheteau (2011), (10.4) p. 255, (10.33) p. 271, (10.38) p. 273, (11.30) p. 302:
the buyer's portfolio objective `−Σ c_k x_k + σ S(Σ g_k x_k)`. -/
def objective (c g : ι → ℝ) (σ : ℝ) (S : ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  -∑ k, c k * x k + σ * S (aggregate g x)

/-- Nosal and Rocheteau (2011), (10.4) p. 255 ("`max_{m ≥ 0, k ≥ 0}`"): `x` is a nonnegative
portfolio that solves the buyer's portfolio problem. -/
def IsOptimal (c g : ι → ℝ) (σ : ℝ) (S : ℝ → ℝ) (x : ι → ℝ) : Prop :=
  (∀ k, 0 ≤ x k) ∧ ∀ y : ι → ℝ, (∀ k, 0 ≤ y k) → objective c g σ S y ≤ objective c g σ S x

/-- Nosal and Rocheteau (2011), (10.42)–(10.43) p. 275 and §11.1 (fixed asset supplies): `x`
solves the portfolio problem with exogenous upper bounds `0 ≤ x_k ≤ b_k` on holdings. -/
def IsOptimalBelow (c g : ι → ℝ) (σ : ℝ) (S : ℝ → ℝ) (b x : ι → ℝ) : Prop :=
  (∀ k, 0 ≤ x k ∧ x k ≤ b k) ∧
    ∀ y : ι → ℝ, (∀ k, 0 ≤ y k ∧ y k ≤ b k) → objective c g σ S y ≤ objective c g σ S x

/-- Nosal and Rocheteau (2011), p. 255 ("a buyer equalizes the cost of having an additional unit
of the asset in the DM with its expected liquidity return"): `ρ` is the lowest cost of a unit of
liquidity, `ρ = min_{g_k > 0} c_k/g_k`, attained by a liquid asset; illiquid assets have
`c_k ≥ 0`. -/
def IsBestRatio (c g : ι → ℝ) (ρ : ℝ) : Prop :=
  (∀ k, ρ * g k ≤ c k) ∧ ∃ k, 0 < g k ∧ c k = ρ * g k

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255 ("`= 0` if `m > 0`"): the portfolio holds
only assets whose cost equals `ρ` times their liquidity. -/
def HoldsOnlyBest (c g : ι → ℝ) (ρ : ℝ) (x : ι → ℝ) : Prop :=
  ∀ k, 0 < x k → c k = ρ * g k

/-- Nosal and Rocheteau (2011), p. 255: the best ratio `min_{g_k > 0} c_k/g_k` over liquid
assets. -/
noncomputable def bestRatio (c g : ι → ℝ) (h : ∃ k, 0 < g k) : ℝ :=
  (Finset.univ.filter fun k => 0 < g k).inf'
    (by obtain ⟨k, hk⟩ := h; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
    fun k => c k / g k

/-- Nosal and Rocheteau (2011), p. 255: the best ratio is at most every liquid asset's ratio. -/
theorem bestRatio_le {c g : ι → ℝ} (h : ∃ k, 0 < g k) {k : ι} (hk : 0 < g k) :
    bestRatio c g h ≤ c k / g k :=
  Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

/-- Nosal and Rocheteau (2011), p. 255: the best ratio is attained by a liquid asset. -/
theorem exists_ratio_eq_bestRatio {c g : ι → ℝ} (h : ∃ k, 0 < g k) :
    ∃ k, 0 < g k ∧ c k / g k = bestRatio c g h := by
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_inf'
    (by obtain ⟨k, hk⟩ := h; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩ :
      (Finset.univ.filter fun k => 0 < g k).Nonempty) fun k => c k / g k
  exact ⟨k, (Finset.mem_filter.mp hk).2, he.symm⟩

/-- Nosal and Rocheteau (2011), p. 255: with nonnegative liquidity weights and nonnegative
costs of illiquid assets, `bestRatio` is a best ratio. -/
theorem isBestRatio_bestRatio {c g : ι → ℝ} (h : ∃ k, 0 < g k) (hg : ∀ k, 0 ≤ g k)
    (hc0 : ∀ k, g k = 0 → 0 ≤ c k) : IsBestRatio c g (bestRatio c g h) := by
  refine ⟨fun k => ?_, ?_⟩
  · rcases (hg k).lt_or_eq with hk | hk
    · exact (le_div_iff₀ hk).mp (bestRatio_le h hk)
    · rw [← hk, mul_zero]; exact hc0 k hk.symm
  · obtain ⟨k, hk, he⟩ := exists_ratio_eq_bestRatio (c := c) h
    exact ⟨k, hk, (div_eq_iff hk.ne').mp he⟩

omit [Fintype ι] in
/-- Nosal and Rocheteau (2011), p. 255: the best ratio is unique. -/
theorem IsBestRatio.unique {c g : ι → ℝ} {ρ ρ' : ℝ} (h : IsBestRatio c g ρ)
    (h' : IsBestRatio c g ρ') : ρ = ρ' := by
  obtain ⟨k, hk, e⟩ := h.2
  obtain ⟨k', hk', e'⟩ := h'.2
  have a := h'.1 k
  have b := h.1 k'
  rw [e] at a
  rw [e'] at b
  exact le_antisymm (le_of_mul_le_mul_right b hk') (le_of_mul_le_mul_right a hk)

/-- Nosal and Rocheteau (2011), p. 255: `ρ` is a best ratio iff illiquid assets have nonnegative
costs and `ρ = bestRatio`. -/
theorem isBestRatio_iff {c g : ι → ℝ} (h : ∃ k, 0 < g k) (hg : ∀ k, 0 ≤ g k) {ρ : ℝ} :
    IsBestRatio c g ρ ↔ (∀ k, g k = 0 → 0 ≤ c k) ∧ ρ = bestRatio c g h := by
  constructor
  · intro hρ
    have hc0 : ∀ k, g k = 0 → 0 ≤ c k := fun k hk => by
      have := hρ.1 k; rwa [hk, mul_zero] at this
    exact ⟨hc0, hρ.unique (isBestRatio_bestRatio h hg hc0)⟩
  · rintro ⟨hc0, rfl⟩
    exact isBestRatio_bestRatio h hg hc0

omit [Fintype ι] in
/-- Nosal and Rocheteau (2011), p. 256 (`βR ≤ 1` needed): with nonnegative liquidity weights the
best ratio is nonnegative iff every cost is nonnegative. -/
theorem IsBestRatio.nonneg_iff {c g : ι → ℝ} {ρ : ℝ} (hρ : IsBestRatio c g ρ)
    (hg : ∀ k, 0 ≤ g k) : 0 ≤ ρ ↔ ∀ k, 0 ≤ c k := by
  constructor
  · intro h k; exact (mul_nonneg h (hg k)).trans (hρ.1 k)
  · intro h
    obtain ⟨k, hk, e⟩ := hρ.2
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hk
    linarith [h k]

omit [Fintype ι] in
/-- Nosal and Rocheteau (2011), p. 255: the best ratio is positive iff every liquid asset has a
positive cost. -/
theorem IsBestRatio.pos_iff {c g : ι → ℝ} {ρ : ℝ} (hρ : IsBestRatio c g ρ) :
    0 < ρ ↔ ∀ k, 0 < g k → 0 < c k := by
  constructor
  · intro h k hk; exact (mul_pos h hk).trans_le (hρ.1 k)
  · intro h
    obtain ⟨k, hk, e⟩ := hρ.2
    have := h k hk
    rw [e] at this
    exact pos_of_mul_pos_left this hk.le

/-- Nosal and Rocheteau (2011), p. 255: liquid wealth of a nonnegative portfolio is
nonnegative. -/
theorem aggregate_nonneg {g x : ι → ℝ} (hg : ∀ k, 0 ≤ g k) (hx : ∀ k, 0 ≤ x k) :
    0 ≤ aggregate g x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hg k) (hx k)

/-- Nosal and Rocheteau (2011), p. 255: the holding cost of a portfolio is at least `ρ` times its
liquid wealth. -/
theorem mul_aggregate_le_cost {c g x : ι → ℝ} {ρ : ℝ} (hρ : ∀ k, ρ * g k ≤ c k)
    (hx : ∀ k, 0 ≤ x k) : ρ * aggregate g x ≤ ∑ k, c k * x k := by
  rw [aggregate, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hρ k) (hx k)

/-- Nosal and Rocheteau (2011), p. 255: the portfolio objective is bounded by the reduced
objective `−ρΩ + σS(Ω)` at its liquid wealth. -/
theorem objective_le_reduced {c g x : ι → ℝ} {ρ σ : ℝ} {S : ℝ → ℝ} (hρ : ∀ k, ρ * g k ≤ c k)
    (hx : ∀ k, 0 ≤ x k) : objective c g σ S x ≤ reduced ρ σ S (aggregate g x) := by
  have := mul_aggregate_le_cost hρ hx
  simp only [objective, reduced]
  linarith

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255: the bound `objective ≤ −ρΩ + σS(Ω)` is
attained exactly when only assets with `c_k = ρ g_k` are held. -/
theorem objective_eq_reduced_iff {c g x : ι → ℝ} {ρ σ : ℝ} {S : ℝ → ℝ}
    (hρ : ∀ k, ρ * g k ≤ c k) (hx : ∀ k, 0 ≤ x k) :
    objective c g σ S x = reduced ρ σ S (aggregate g x) ↔ HoldsOnlyBest c g ρ x := by
  have key : ∑ k, c k * x k - ρ * aggregate g x = ∑ k, (c k - ρ * g k) * x k := by
    rw [aggregate, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ (c k - ρ * g k) * x k :=
    fun k _ => mul_nonneg (sub_nonneg.mpr (hρ k)) (hx k)
  have heq : objective c g σ S x = reduced ρ σ S (aggregate g x) ↔
      ∑ k, (c k - ρ * g k) * x k = 0 := by
    rw [← key]; simp only [objective, reduced]
    constructor <;> intro h <;> linarith
  rw [heq, Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h k hk
    rcases mul_eq_zero.mp (h k (Finset.mem_univ k)) with h1 | h1
    · linarith
    · exact absurd h1 hk.ne'
  · intro h k _
    rcases (hx k).lt_or_eq with hk | hk
    · rw [h k hk, sub_self, zero_mul]
    · rw [← hk, mul_zero]

/-- Nosal and Rocheteau (2011), p. 255 ("the buyer holds only capital", p. 256): the portfolio
holding `v` units of asset `k₀` and nothing else. -/
def holding [DecidableEq ι] (k₀ : ι) (v : ℝ) : ι → ℝ := fun k => if k = k₀ then v else 0

/-- Nosal and Rocheteau (2011), p. 255: a weighted sum against `holding k₀ v` picks out the
`k₀` term. -/
theorem sum_mul_holding [DecidableEq ι] (a : ι → ℝ) (k₀ : ι) (v : ℝ) :
    ∑ k, a k * holding k₀ v k = a k₀ * v := by
  simp [holding, mul_ite]

/-- Nosal and Rocheteau (2011), p. 255: holding only a best asset `k₀` in amount `Ω/g_{k₀}`
delivers liquid wealth `Ω` and attains the reduced objective. -/
theorem objective_single [DecidableEq ι] {c g : ι → ℝ} {ρ σ : ℝ} {S : ℝ → ℝ} {k₀ : ι}
    (hk₀ : 0 < g k₀) (e : c k₀ = ρ * g k₀) (Ω : ℝ) :
    aggregate g (holding k₀ (Ω / g k₀)) = Ω ∧
      objective c g σ S (holding k₀ (Ω / g k₀)) = reduced ρ σ S Ω := by
  have hagg : aggregate g (holding k₀ (Ω / g k₀)) = Ω := by
    rw [aggregate, sum_mul_holding]; field_simp
  refine ⟨hagg, ?_⟩
  rw [objective, hagg, sum_mul_holding, e, reduced]
  congr 2
  field_simp

/-- Nosal and Rocheteau (2011), (10.4)–(10.6) p. 255, the portfolio lemma: with a best ratio `ρ`
and nonnegative liquidity weights, `x` is optimal iff it is nonnegative, holds only assets with
`c_k = ρ g_k`, and its liquid wealth maximises the reduced problem `−ρΩ + σS(Ω)` on `[0, ∞)`.
No assumption on `S` or `σ`. -/
theorem isOptimal_iff {c g x : ι → ℝ} {ρ σ : ℝ} {S : ℝ → ℝ} (hρ : IsBestRatio c g ρ)
    (hg : ∀ k, 0 ≤ g k) :
    IsOptimal c g σ S x ↔ (∀ k, 0 ≤ x k) ∧ HoldsOnlyBest c g ρ x ∧
      IsMaxOn (reduced ρ σ S) (Set.Ici 0) (aggregate g x) := by
  classical
  obtain ⟨k₀, hk₀, e⟩ := hρ.2
  constructor
  · rintro ⟨hx, hopt⟩
    have hmax : IsMaxOn (reduced ρ σ S) (Set.Ici 0) (aggregate g x) := by
      refine isMaxOn_iff.mpr fun Ω (hΩ : 0 ≤ Ω) => ?_
      obtain ⟨_, hobj⟩ := objective_single (σ := σ) (S := S) hk₀ e Ω
      have hy : ∀ k, 0 ≤ holding k₀ (Ω / g k₀) k := fun k => by
        simp only [holding]; split_ifs
        · exact div_nonneg hΩ hk₀.le
        · exact le_rfl
      rw [← hobj]
      exact (hopt _ hy).trans (objective_le_reduced hρ.1 hx)
    refine ⟨hx, ?_, hmax⟩
    rw [← objective_eq_reduced_iff (σ := σ) (S := S) hρ.1 hx]
    refine le_antisymm (objective_le_reduced hρ.1 hx) ?_
    obtain ⟨_, hobj⟩ := objective_single (σ := σ) (S := S) hk₀ e (aggregate g x)
    have hy : ∀ k, 0 ≤ holding k₀ (aggregate g x / g k₀) k := fun k => by
      simp only [holding]; split_ifs
      · exact div_nonneg (aggregate_nonneg hg hx) hk₀.le
      · exact le_rfl
    rw [← hobj]
    exact hopt _ hy
  · rintro ⟨hx, hbest, hmax⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [(objective_eq_reduced_iff hρ.1 hx).mpr hbest]
    exact (objective_le_reduced hρ.1 hy).trans
      ((isMaxOn_iff.mp hmax) _ (Set.mem_Ici.mpr (aggregate_nonneg hg hy)))

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255 (ii): an optimal portfolio holds only
assets with `c_k = ρ g_k`. -/
theorem IsOptimal.holdsOnlyBest {c g x : ι → ℝ} {ρ σ : ℝ} {S : ℝ → ℝ}
    (hx : IsOptimal c g σ S x) (hρ : IsBestRatio c g ρ) (hg : ∀ k, 0 ≤ g k) :
    HoldsOnlyBest c g ρ x :=
  ((isOptimal_iff hρ hg).mp hx).2.1

/-- Nosal and Rocheteau (2011), p. 255 (iv): the liquid wealth of an optimal portfolio maximises
the reduced problem. -/
theorem IsOptimal.isMaxOn_aggregate {c g x : ι → ℝ} {ρ σ : ℝ} {S : ℝ → ℝ}
    (hx : IsOptimal c g σ S x) (hρ : IsBestRatio c g ρ) (hg : ∀ k, 0 ≤ g k) :
    IsMaxOn (reduced ρ σ S) (Set.Ici 0) (aggregate g x) :=
  ((isOptimal_iff hρ hg).mp hx).2.2

/-- Nosal and Rocheteau (2011), p. 255 (ii): a held liquid asset has the best ratio,
`c_k/g_k = ρ`. -/
theorem IsOptimal.ratio_eq {c g x : ι → ℝ} {ρ σ : ℝ} {S : ℝ → ℝ} (hx : IsOptimal c g σ S x)
    (hρ : IsBestRatio c g ρ) (hg : ∀ k, 0 ≤ g k) {k : ι} (hxk : 0 < x k) (hgk : 0 < g k) :
    c k / g k = ρ := by
  rw [hx.holdsOnlyBest hρ hg k hxk]; field_simp

/-- Nosal and Rocheteau (2011), p. 273 (illiquid bonds, `g = 0`): an asset with a positive cost
that is held in an optimum is liquid. -/
theorem IsOptimal.liquid_of_held {c g x : ι → ℝ} {ρ σ : ℝ} {S : ℝ → ℝ}
    (hx : IsOptimal c g σ S x) (hρ : IsBestRatio c g ρ) (hg : ∀ k, 0 ≤ g k) {k : ι}
    (hxk : 0 < x k) (hck : 0 < c k) : 0 < g k := by
  rcases (hg k).lt_or_eq with h | h
  · exact h
  · have := hx.holdsOnlyBest hρ hg k hxk
    rw [← h, mul_zero] at this
    linarith

/-- Nosal and Rocheteau (2011), (10.4)–(10.6) p. 255, a swap argument: if an optimal portfolio
holds asset `j` and asset `k` is liquid, then `c_j/g_j ≤ c_k/g_k` (moving liquidity from `j`
into `k` cannot lower the cost). No assumption on `S`, `σ` or the other assets. -/
theorem IsOptimal.cost_mul_le {c g x : ι → ℝ} {σ : ℝ} {S : ℝ → ℝ}
    (hx : IsOptimal c g σ S x) {j k : ι} (hxj : 0 < x j) (hgj : 0 < g j) (hgk : 0 < g k) :
    c j * g k ≤ c k * g j := by
  classical
  rcases eq_or_ne j k with rfl | hjk
  · exact le_rfl
  set y : ι → ℝ := x + holding k (x j * g j / g k) - holding j (x j) with hy
  have hyv : ∀ i, y i = x i + holding k (x j * g j / g k) i - holding j (x j) i :=
    fun i => rfl
  have hy0 : ∀ i, 0 ≤ y i := by
    intro i
    rw [hyv]
    by_cases hik : i = k
    · subst hik
      simp only [holding, ↓reduceIte, hjk.symm, sub_zero]
      have := hx.1 i
      positivity
    · by_cases hij : i = j
      · subst hij; simp [holding, hik]
      · simp [holding, hik, hij, hx.1 i]
  have hsum : ∀ a : ι → ℝ, ∑ i, a i * y i =
      ∑ i, a i * x i + a k * (x j * g j / g k) - a j * x j := by
    intro a
    simp only [hyv, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_mul_holding]
  have hagg : aggregate g y = aggregate g x := by
    rw [aggregate, aggregate, hsum]; field_simp; ring
  have hopt := hx.2 y hy0
  rw [objective, objective, hagg, hsum] at hopt
  have h1 : c k * (x j * g j / g k) - c j * x j ≥ 0 := by linarith
  have h2 : c k * (x j * g j / g k) - c j * x j = x j * (c k * g j - c j * g k) / g k := by
    field_simp
  rw [h2] at h1
  have h3 : 0 ≤ x j * (c k * g j - c j * g k) := by
    have := div_nonneg_iff.mp h1
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  have h4 := nonneg_of_mul_nonneg_right h3 hxj
  linarith

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255: if two liquid assets are both held in an
optimum, their cost/liquidity ratios tie, `c_j g_k = c_k g_j`. No assumption on `S`. -/
theorem IsOptimal.ratio_tie {c g x : ι → ℝ} {σ : ℝ} {S : ℝ → ℝ} (hx : IsOptimal c g σ S x)
    {j k : ι} (hxj : 0 < x j) (hxk : 0 < x k) (hgj : 0 < g j) (hgk : 0 < g k) :
    c j * g k = c k * g j :=
  le_antisymm (hx.cost_mul_le hxj hgj hgk) (by linarith [hx.cost_mul_le hxk hgk hgj])

/-- Nosal and Rocheteau (2011), p. 273 and p. 303 (an illiquid asset, `g_k = 0` or `ν_k = 0`,
is priced at its fundamental value): in an optimum an illiquid asset has a nonnegative cost,
and a zero cost if it is held. No assumption on `S`. -/
theorem IsOptimal.cost_illiquid {c g x : ι → ℝ} {σ : ℝ} {S : ℝ → ℝ}
    (hx : IsOptimal c g σ S x) {k : ι} (hgk : g k = 0) : 0 ≤ c k ∧ (0 < x k → c k = 0) := by
  classical
  have hshift : ∀ t : ℝ, objective c g σ S (x + holding k t) =
      objective c g σ S x - c k * t := by
    intro t
    have hagg : aggregate g (x + holding k t) = aggregate g x := by
      simp only [aggregate, Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_holding, hgk,
        zero_mul, add_zero]
    rw [objective, objective, hagg]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_holding]
    ring
  have hfeas : ∀ t : ℝ, -x k ≤ t → ∀ i, 0 ≤ (x + holding k t) i := by
    intro t ht i
    simp only [Pi.add_apply, holding]
    split_ifs with hi
    · subst hi; linarith
    · simpa using hx.1 i
  have hc : 0 ≤ c k := by
    have := hx.2 _ (hfeas 1 (by linarith [hx.1 k]))
    rw [hshift] at this
    linarith
  refine ⟨hc, fun hxk => ?_⟩
  have := hx.2 _ (hfeas (-x k) le_rfl)
  rw [hshift] at this
  nlinarith

/-- Nosal and Rocheteau (2011), (10.42)–(10.43) p. 275 and §11.1 (fixed supplies), the swap
argument with exogenous upper bounds on holdings: if an optimum holds asset `j` and asset `k` is
liquid and below its bound, then `c_j/g_j ≤ c_k/g_k`. No assumption on `S` or `σ`. -/
theorem IsOptimalBelow.cost_mul_le {c g b x : ι → ℝ} {σ : ℝ} {S : ℝ → ℝ}
    (hx : IsOptimalBelow c g σ S b x) {j k : ι} (hjk : j ≠ k) (hxj : 0 < x j) (hgj : 0 < g j)
    (hgk : 0 < g k) (hxk : x k < b k) : c j * g k ≤ c k * g j := by
  classical
  set δ : ℝ := min (x j) ((b k - x k) * g k / g j) with hδ
  have hδpos : 0 < δ := lt_min hxj (div_pos (mul_pos (sub_pos.mpr hxk) hgk) hgj)
  have hδj : δ ≤ x j := min_le_left _ _
  have hδk : x k + δ * g j / g k ≤ b k := by
    have h := min_le_right (x j) ((b k - x k) * g k / g j)
    rw [← hδ] at h
    have : δ * g j / g k ≤ b k - x k := by
      rw [div_le_iff₀ hgk]
      rw [le_div_iff₀ hgj] at h
      linarith
    linarith
  set y : ι → ℝ := x + holding k (δ * g j / g k) - holding j δ with hy
  have hyv : ∀ i, y i = x i + holding k (δ * g j / g k) i - holding j δ i := fun i => rfl
  have hyb : ∀ i, 0 ≤ y i ∧ y i ≤ b i := by
    intro i
    rw [hyv]
    by_cases hik : i = k
    · subst hik
      simp only [holding, ↓reduceIte, hjk.symm, sub_zero]
      have := (hx.1 i).1
      exact ⟨by positivity, hδk⟩
    · by_cases hij : i = j
      · subst hij
        simp only [holding, hik, ↓reduceIte, add_zero]
        exact ⟨by linarith, by linarith [(hx.1 i).2]⟩
      · simpa [holding, hik, hij] using hx.1 i
  have hsum : ∀ a : ι → ℝ, ∑ i, a i * y i =
      ∑ i, a i * x i + a k * (δ * g j / g k) - a j * δ := by
    intro a
    simp only [hyv, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_mul_holding]
  have hagg : aggregate g y = aggregate g x := by
    rw [aggregate, aggregate, hsum]; field_simp; ring
  have hopt := hx.2 y hyb
  rw [objective, objective, hagg, hsum] at hopt
  have h1 : 0 ≤ c k * (δ * g j / g k) - c j * δ := by linarith
  have h2 : c k * (δ * g j / g k) - c j * δ = δ * (c k * g j - c j * g k) / g k := by
    field_simp
  rw [h2] at h1
  have h3 : 0 ≤ δ * (c k * g j - c j * g k) := by
    rcases div_nonneg_iff.mp h1 with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  have h4 := nonneg_of_mul_nonneg_right h3 hδpos
  linarith

/-- Nosal and Rocheteau (2011), p. 264 ("does not pin down a unique composition of the
portfolio") and p. 272 (open-market operations are irrelevant), (iii): any nonnegative
portfolio of best-ratio assets with the same liquid wealth as an optimum is optimal. -/
theorem IsOptimal.of_aggregate_eq {c g x y : ι → ℝ} {ρ σ : ℝ} {S : ℝ → ℝ}
    (hx : IsOptimal c g σ S x) (hρ : IsBestRatio c g ρ) (hg : ∀ k, 0 ≤ g k)
    (hy : ∀ k, 0 ≤ y k) (hyb : HoldsOnlyBest c g ρ y) (he : aggregate g y = aggregate g x) :
    IsOptimal c g σ S y :=
  (isOptimal_iff hρ hg).mpr ⟨hy, hyb, he ▸ hx.isMaxOn_aggregate hρ hg⟩

/-- Nosal and Rocheteau (2011), p. 264 and (10.22) (iii): if two distinct liquid assets `j`, `k`
both have the best ratio and `Ω ≥ 0` is an optimal aggregate, every split of `Ω` between them,
`t Ω` in `j` and `(1 − t) Ω` in `k` with `t ∈ [0, 1]`, is an optimal portfolio. -/
theorem isOptimal_split [DecidableEq ι] {c g : ι → ℝ} {ρ σ Ω t : ℝ} {S : ℝ → ℝ}
    (hρ : IsBestRatio c g ρ) (hg : ∀ k, 0 ≤ g k) {j k : ι} (hgj : 0 < g j)
    (hgk : 0 < g k) (ej : c j = ρ * g j) (ek : c k = ρ * g k) (hΩ : 0 ≤ Ω)
    (hmax : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsOptimal c g σ S (holding j (t * Ω / g j) + holding k ((1 - t) * Ω / g k)) := by
  refine (isOptimal_iff hρ hg).mpr ⟨fun i => ?_, fun i hi => ?_, ?_⟩
  · have h1 : 0 ≤ t * Ω / g j := div_nonneg (mul_nonneg ht.1 hΩ) hgj.le
    have h2 : 0 ≤ (1 - t) * Ω / g k := div_nonneg (mul_nonneg (by linarith [ht.2]) hΩ) hgk.le
    simp only [Pi.add_apply, holding]
    split_ifs <;> linarith
  · by_cases hij : i = j
    · rw [hij]; exact ej
    · by_cases hik : i = k
      · rw [hik]; exact ek
      · simp [holding, hij, hik] at hi
  · have : aggregate g (holding j (t * Ω / g j) + holding k ((1 - t) * Ω / g k)) = Ω := by
      simp only [aggregate, Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_holding]
      field_simp; ring
    rw [this]; exact hmax

/-- Nosal and Rocheteau (2011), p. 256 (`βR > 1`: no solution) and p. 133 (`γ ≥ β(1 + i_m)`
needed), (i) necessity: if some asset has a negative cost, `σ ≥ 0`, weights are nonnegative and
`S` is nondecreasing, there is no optimal portfolio. -/
theorem not_isOptimal_of_neg_cost {c g x : ι → ℝ} {σ : ℝ} {S : ℝ → ℝ}
    (hS : MonotoneOn S (Set.Ici 0)) (hσ : 0 ≤ σ) (hg : ∀ k, 0 ≤ g k) {k : ι} (hk : c k < 0) :
    ¬ IsOptimal c g σ S x := by
  classical
  intro hx
  have hy : ∀ i, 0 ≤ (x + holding k 1) i := by
    intro i
    simp only [Pi.add_apply, holding]
    split_ifs
    · linarith [hx.1 i]
    · simpa using hx.1 i
  have hopt := hx.2 _ hy
  have hagg : aggregate g (x + holding k 1) = aggregate g x + g k := by
    simp only [aggregate, Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_holding, mul_one]
  have hA := aggregate_nonneg hg hx.1
  have hmono := hS (Set.mem_Ici.mpr hA) (Set.mem_Ici.mpr (by linarith [hg k]))
    (by linarith [hg k] : aggregate g x ≤ aggregate g x + g k)
  rw [objective, objective, hagg] at hopt
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_holding, mul_one] at hopt
  nlinarith [mul_le_mul_of_nonneg_left hmono hσ]

/-- Nosal and Rocheteau (2011), p. 255 (iii)–(iv): with no liquid asset (all `g_k = 0`), a
nonnegative portfolio is optimal iff it holds only costless assets, provided all costs are
nonnegative (the degenerate case of the lemma). -/
theorem isOptimal_iff_of_illiquid {c g x : ι → ℝ} {σ : ℝ} {S : ℝ → ℝ} (hg : ∀ k, g k = 0)
    (hc : ∀ k, 0 ≤ c k) :
    IsOptimal c g σ S x ↔ (∀ k, 0 ≤ x k) ∧ ∀ k, 0 < x k → c k = 0 := by
  have hagg : ∀ y : ι → ℝ, aggregate g y = 0 := fun y => by simp [aggregate, hg]
  constructor
  · intro hx
    exact ⟨hx.1, fun k hk => (hx.cost_illiquid (hg k)).2 hk⟩
  · rintro ⟨hx, hz⟩
    refine ⟨hx, fun y hy => ?_⟩
    have h0 : ∑ k, c k * x k = 0 := Finset.sum_eq_zero fun k _ => by
      rcases (hx k).lt_or_eq with h | h
      · rw [hz k h, zero_mul]
      · rw [← h, mul_zero]
    have h1 : 0 ≤ ∑ k, c k * y k := Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (hy k)
    simp only [objective, hagg, h0]
    linarith

/-- Nosal and Rocheteau (2011), p. 255–256 and p. 133, (i) existence: for a `SurplusShape`,
`σ > 0` and nonnegative liquidity weights, the portfolio problem has a solution iff every cost
is nonnegative (for liquid assets: iff the best ratio `ρ ≥ 0`; in particular whenever all
`c_k > 0`). This includes the degenerate case with no liquid asset. -/
theorem exists_isOptimal_iff {c g : ι → ℝ} {σ Ωs : ℝ} {S : ℝ → ℝ}
    (hS : SurplusShape S Ωs) (hσ : 0 < σ) (hg : ∀ k, 0 ≤ g k) :
    (∃ x, IsOptimal c g σ S x) ↔ ∀ k, 0 ≤ c k := by
  classical
  constructor
  · rintro ⟨x, hx⟩ k
    by_contra hk
    push Not at hk
    exact not_isOptimal_of_neg_cost hS.monotoneOn_Ici hσ.le hg hk hx
  · intro hc
    by_cases hliq : ∃ k, 0 < g k
    · have hρ := isBestRatio_bestRatio (c := c) hliq hg fun k _ => hc k
      have hρ0 := (hρ.nonneg_iff hg).mpr hc
      obtain ⟨Ω, hΩ, hmax⟩ := exists_isMaxOn_reduced (σ := σ) hS hρ0
      obtain ⟨k₀, hk₀, e⟩ := hρ.2
      obtain ⟨hagg, _⟩ := objective_single (σ := σ) (S := S) hk₀ e Ω
      refine ⟨holding k₀ (Ω / g k₀), (isOptimal_iff hρ hg).mpr ⟨fun k => ?_, fun k hk => ?_,
        by rw [hagg]; exact hmax⟩⟩
      · simp only [holding]; split_ifs
        · exact div_nonneg hΩ.1 hk₀.le
        · exact le_rfl
      · by_cases hkk : k = k₀
        · rw [hkk]; exact e
        · simp [holding, hkk] at hk
    · push Not at hliq
      have hg0 : ∀ k, g k = 0 := fun k => le_antisymm (hliq k) (hg k)
      exact ⟨0, (isOptimal_iff_of_illiquid hg0 hc).mpr ⟨fun _ => le_rfl, fun k hk => by
        simp at hk⟩⟩

/-- Nosal and Rocheteau (2011), (10.7) p. 256, (10.21) p. 264, (10.36) p. 272 (iv): for a
`SurplusShape`, `σ > 0` and a positive best ratio, all optimal portfolios have the same liquid
wealth. -/
theorem IsOptimal.aggregate_eq {c g x y : ι → ℝ} {ρ σ Ωs : ℝ} {S : ℝ → ℝ}
    (hS : SurplusShape S Ωs) (hσ : 0 < σ) (hρ : IsBestRatio c g ρ) (hρ0 : 0 < ρ)
    (hg : ∀ k, 0 ≤ g k) (hx : IsOptimal c g σ S x) (hy : IsOptimal c g σ S y) :
    aggregate g x = aggregate g y :=
  isMaxOn_reduced_unique hS hρ0 hσ (aggregate_nonneg hg hx.1) (aggregate_nonneg hg hy.1)
    (hx.isMaxOn_aggregate hρ hg) (hy.isMaxOn_aggregate hρ hg)

/-- Nosal and Rocheteau (2011), p. 255 and p. 132 (iv) with `ρ = 0`: for a `SurplusShape` and
`σ > 0`, if the best ratio is zero, a nonnegative portfolio of best-ratio assets is optimal iff
its liquid wealth reaches satiation, `Σ g_k x_k ≥ Ω*`. -/
theorem isOptimal_iff_of_bestRatio_zero {c g x : ι → ℝ} {σ Ωs : ℝ} {S : ℝ → ℝ}
    (hS : SurplusShape S Ωs) (hσ : 0 < σ) (hρ : IsBestRatio c g 0) (hg : ∀ k, 0 ≤ g k) :
    IsOptimal c g σ S x ↔ (∀ k, 0 ≤ x k) ∧ HoldsOnlyBest c g 0 x ∧ Ωs ≤ aggregate g x := by
  rw [isOptimal_iff hρ hg]
  constructor
  · rintro ⟨hx, hb, hmax⟩
    exact ⟨hx, hb, (isMaxOn_reduced_zero_cost_iff hS hσ (aggregate_nonneg hg hx)).mp hmax⟩
  · rintro ⟨hx, hb, hle⟩
    exact ⟨hx, hb, (isMaxOn_reduced_zero_cost_iff hS hσ (aggregate_nonneg hg hx)).mpr hle⟩

/-- Nosal and Rocheteau (2011), pp. 69–70, p. 261 and p. 302 (iv): optimal liquid wealth is
antitone in the best ratio: optimal portfolios of two problems (possibly with different assets)
with best ratios `ρ₁ < ρ₂` and the same `σ`, `S` satisfy `Ω₂ ≤ Ω₁`. -/
theorem aggregate_le_of_bestRatio_lt {κ : Type*} [Fintype κ] {c₁ g₁ x₁ : ι → ℝ}
    {c₂ g₂ x₂ : κ → ℝ} {ρ₁ ρ₂ σ : ℝ} {S : ℝ → ℝ} (h₁ : IsBestRatio c₁ g₁ ρ₁)
    (h₂ : IsBestRatio c₂ g₂ ρ₂) (hg₁ : ∀ k, 0 ≤ g₁ k) (hg₂ : ∀ k, 0 ≤ g₂ k) (hρ : ρ₁ < ρ₂)
    (hx₁ : IsOptimal c₁ g₁ σ S x₁) (hx₂ : IsOptimal c₂ g₂ σ S x₂) :
    aggregate g₂ x₂ ≤ aggregate g₁ x₁ :=
  le_of_isMaxOn_of_lt hρ (aggregate_nonneg hg₁ hx₁.1) (aggregate_nonneg hg₂ hx₂.1)
    (hx₁.isMaxOn_aggregate h₁ hg₁) (hx₂.isMaxOn_aggregate h₂ hg₂)

end NosalRocheteau.MoneyInEquilibrium.PortfolioLemma

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Corollaries of the portfolio lemma

Nosal and Rocheteau (2011), stated abstractly so that the chapter projects instantiate them:

* §10.1, pp. 252–257, (10.4)–(10.7): an asset with gross real return `R` costs
  `1/(βR) − 1` per unit of next-period liquidity (`returnCost`; `r` for money at constant prices,
  `(1 − βR)/(βR)` for capital, `i` for money with inflation). Two assets are held together only
  at equal returns (`coexist_returns_eq`); a held asset has the highest return
  (`return_le_of_held`); a solution exists iff `βR_k ≤ 1` for all `k`
  (`exists_isOptimal_returns_iff`). Money and capital: coexistence only at `R = 1`, and money is
  not valued if `R > 1` (`moneyCapital_coexist`, `moneyCapital_money_zero`).
* §10.2.1, pp. 263–264, (10.20)–(10.22): with two currencies of equal cost the exchange rate is
  indeterminate: every `ε ≥ 0` with `φ₂ = c(q)/(εM₁ + M₂)` is an equilibrium
  (`exchangeRate_indeterminate`).
* §10.3, pp. 270–274, (10.33)–(10.41): rate-of-return dominance (`bond_rate_nonpos`,
  `money_zero_of_bond_rate_pos`), the rate on partially liquid bonds (10.41)
  (`illiquidBond_rate`), and the value of money (10.37) with open-market irrelevance
  (`bonds_isOptimal_iff`).
* §11.4, pp. 300–303, (11.30)–(11.36): the multi-asset pricing condition
  `iν_k(p_k + κ_k) = r(p_k − p_k*)` and (11.33) `p_k = (1 + iν_k)κ_k/(r − iν_k)`
  (`assetPrice_eq`), `r > iν_k` (`rate_gt_of_held`), the gross returns (11.35)
  (`assetReturn_eq`) and their ordering (11.36) (`assetReturn_ratio_gt_one`); market clearing at
  exogenous supplies (`isOptimal_of_supplies`).
* §6.2, pp. 133–135, (6.9)–(6.18): interest on currency: a solution exists iff
  `γ ≥ β(1 + i_m)` and satiation is optimal iff `γ = β(1 + i_m)`
  (`interestOnCurrency_exists_iff`, `interestOnCurrency_sat_iff`).

Correction: (11.36) p. 303 prints `R_{k'}/R_k = (1 + iν_k)/(1 + iν_{k'}) > 0` for
`ν_k > ν_{k'}`; the ordering claimed needs `> 1`, which holds for `i > 0`
(`assetReturn_ratio_gt_one`). The printed `> 0` is true but does not give the ordering.
-/

namespace NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries

open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma

/-- Nosal and Rocheteau (2011), (10.4) p. 255: the cost of carrying one unit of next-period DM
liquidity in an asset with gross real return `R`, `1/(βR) − 1` (`r = (1 − β)/β` for money at
constant prices, `(1 − βR)/(βR)` for capital, `i` for money with inflation `γ = 1/R`). -/
noncomputable def returnCost (β R : ℝ) : ℝ := 1 / (β * R) - 1

/-- Nosal and Rocheteau (2011), (10.4) p. 255: the cost of capital is `(1 − βR)/(βR)`. -/
theorem returnCost_eq {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    returnCost β R = (1 - β * R) / (β * R) := by
  have := mul_pos hβ hR
  rw [returnCost]; field_simp

/-- Nosal and Rocheteau (2011), p. 255 and p. 130: the cost of money at constant prices
(`R = 1`) is `r = (1 − β)/β`. -/
theorem returnCost_one {β : ℝ} (hβ : 0 < β) : returnCost β 1 = (1 - β) / β := by
  rw [returnCost_eq hβ one_pos, mul_one]

/-- Nosal and Rocheteau (2011), p. 255 and p. 261: a higher return means a lower cost of
liquidity. -/
theorem returnCost_lt_iff {β R₁ R₂ : ℝ} (hβ : 0 < β) (h₁ : 0 < R₁) (h₂ : 0 < R₂) :
    returnCost β R₂ < returnCost β R₁ ↔ R₁ < R₂ := by
  rw [returnCost, returnCost, sub_lt_sub_iff_right,
    one_div_lt_one_div (mul_pos hβ h₂) (mul_pos hβ h₁)]
  exact mul_lt_mul_iff_right₀ hβ

/-- Nosal and Rocheteau (2011), p. 255: equal costs of liquidity iff equal returns. -/
theorem returnCost_eq_iff {β R₁ R₂ : ℝ} (hβ : 0 < β) (h₁ : 0 < R₁) (h₂ : 0 < R₂) :
    returnCost β R₁ = returnCost β R₂ ↔ R₁ = R₂ := by
  constructor
  · intro h
    rcases lt_trichotomy R₁ R₂ with hlt | heq | hgt
    · exact absurd h ((returnCost_lt_iff hβ h₁ h₂).mpr hlt).ne'
    · exact heq
    · exact absurd h ((returnCost_lt_iff hβ h₂ h₁).mpr hgt).ne
  · rintro rfl; rfl

/-- Nosal and Rocheteau (2011), p. 256 ("we assume `βR ≤ 1`"): the cost of liquidity is
nonnegative iff `βR ≤ 1`. -/
theorem returnCost_nonneg_iff {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    0 ≤ returnCost β R ↔ β * R ≤ 1 := by
  have h := mul_pos hβ hR
  rw [returnCost_eq hβ hR]
  constructor
  · intro h'
    by_contra hc
    push Not at hc
    have : (1 - β * R) / (β * R) < 0 := div_neg_of_neg_of_pos (by linarith) h
    linarith
  · intro h'; exact div_nonneg (by linarith) h.le

/-- Nosal and Rocheteau (2011), §10.1, p. 255 ("a buyer equalizes the cost of having an
additional unit of the asset in the DM with its expected liquidity return"): if two fully
liquid assets with returns `R_j`, `R_k` are both held in an optimum, `R_j = R_k`. -/
theorem coexist_returns_eq {ι : Type*} [Fintype ι] {β σ : ℝ} {S : ℝ → ℝ} {R x : ι → ℝ}
    (hβ : 0 < β) (hR : ∀ k, 0 < R k)
    (hx : IsOptimal (fun k => returnCost β (R k)) (fun _ => 1) σ S x) {j k : ι}
    (hxj : 0 < x j) (hxk : 0 < x k) : R j = R k := by
  have := hx.ratio_tie hxj hxk one_pos one_pos
  simp only [mul_one] at this
  exact (returnCost_eq_iff hβ (hR j) (hR k)).mp this

/-- Nosal and Rocheteau (2011), §10.1, p. 255 and §10.3, p. 272 (rate-of-return dominance, in
general form): an asset held in an optimum has the highest return among fully liquid assets. -/
theorem return_le_of_held {ι : Type*} [Fintype ι] {β σ : ℝ} {S : ℝ → ℝ} {R x : ι → ℝ}
    (hβ : 0 < β) (hR : ∀ k, 0 < R k)
    (hx : IsOptimal (fun k => returnCost β (R k)) (fun _ => 1) σ S x) {j : ι} (hxj : 0 < x j)
    (k : ι) : R k ≤ R j := by
  have := hx.cost_mul_le hxj one_pos one_pos (k := k)
  simp only [mul_one] at this
  by_contra hlt
  push Not at hlt
  exact absurd this (not_le.mpr ((returnCost_lt_iff hβ (hR j) (hR k)).mpr hlt))

/-- Nosal and Rocheteau (2011), p. 256 ("If `βR > 1` ... the buyer's problem has no solution"):
for a `SurplusShape` and `σ > 0`, the portfolio problem over fully liquid assets with returns
`R_k` has a solution iff `βR_k ≤ 1` for every `k`. -/
theorem exists_isOptimal_returns_iff {ι : Type*} [Fintype ι] {β σ Ωs : ℝ} {S : ℝ → ℝ}
    {R : ι → ℝ} (hS : SurplusShape S Ωs) (hσ : 0 < σ) (hβ : 0 < β) (hR : ∀ k, 0 < R k) :
    (∃ x, IsOptimal (fun k => returnCost β (R k)) (fun _ => 1) σ S x) ↔
      ∀ k, β * R k ≤ 1 := by
  rw [exists_isOptimal_iff hS hσ (fun _ => zero_le_one)]
  exact forall_congr' fun k => returnCost_nonneg_iff hβ (hR k)

/-- Nosal and Rocheteau (2011), §10.1.1, p. 256 ("fiat money and capital can coexist only if
`R = 1`"): with money at constant prices (return `1`) and capital of return `R > 0`, if both are
held in an optimum then `R = 1`. -/
theorem moneyCapital_coexist {β σ R : ℝ} {S : ℝ → ℝ} {x : Fin 2 → ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hx : IsOptimal (fun k => returnCost β (![1, R] k)) (fun _ => 1) σ S x) (h₀ : 0 < x 0)
    (h₁ : 0 < x 1) : R = 1 := by
  have hR' : ∀ k, 0 < (![1, R] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using hR
  have := coexist_returns_eq hβ hR' hx h₀ h₁
  simpa using this.symm

/-- Nosal and Rocheteau (2011), §10.1.1, p. 256 ("If `R > 1` ... `φ = 0`"): if capital has a
higher return than money, money is not held in any optimum. -/
theorem moneyCapital_money_zero {β σ R : ℝ} {S : ℝ → ℝ} {x : Fin 2 → ℝ} (hβ : 0 < β)
    (hR : 1 < R) (hx : IsOptimal (fun k => returnCost β (![1, R] k)) (fun _ => 1) σ S x) :
    x 0 = 0 := by
  have hR' : ∀ k, 0 < (![1, R] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using (zero_lt_one.trans hR)
  rcases (hx.1 0).lt_or_eq with h | h
  · have := return_le_of_held hβ hR' hx h 1
    simp at this
    linarith
  · exact h.symm

/-- Nosal and Rocheteau (2011), (10.22) p. 264: with `φ₁ = εφ₂`, `c(q) = φ₁M₁ + φ₂M₂` iff
`φ₂ = c(q)/(εM₁ + M₂)` (for `εM₁ + M₂ > 0`). -/
theorem exchangeRate_price_iff {Ω ε M₁ M₂ φ₂ : ℝ} (hpos : 0 < ε * M₁ + M₂) :
    ε * φ₂ * M₁ + φ₂ * M₂ = Ω ↔ φ₂ = Ω / (ε * M₁ + M₂) := by
  rw [eq_div_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), §10.2.1, pp. 263–264, (10.20)–(10.22) (Kareken–Wallace
indeterminacy): two currencies with the same cost `r` and full liquidity. If `Ω ≥ 0` is an
optimal aggregate, then for every exchange rate `ε ≥ 0`, with `φ₂ = Ω/(εM₁ + M₂)` and
`φ₁ = εφ₂`, the market-clearing portfolio `(φ₁M₁, φ₂M₂)` is optimal: `q` is pinned down, the
exchange rate is not. -/
theorem exchangeRate_indeterminate {r σ Ω ε M₁ M₂ : ℝ} {S : ℝ → ℝ} (hΩ : 0 ≤ Ω)
    (hmax : IsMaxOn (reduced r σ S) (Set.Ici 0) Ω) (hε : 0 ≤ ε) (hM₁ : 0 ≤ M₁) (hM₂ : 0 < M₂) :
    IsOptimal (fun _ : Fin 2 => r) (fun _ => 1) σ S
      ![ε * (Ω / (ε * M₁ + M₂)) * M₁, Ω / (ε * M₁ + M₂) * M₂] := by
  have hpos : 0 < ε * M₁ + M₂ := by positivity
  have hρ : IsBestRatio (fun _ : Fin 2 => r) (fun _ => 1) r :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  refine (isOptimal_iff hρ fun _ => zero_le_one).mpr ⟨fun k => ?_, fun k _ => by simp, ?_⟩
  · have : 0 ≤ Ω / (ε * M₁ + M₂) := div_nonneg hΩ hpos.le
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact mul_nonneg (mul_nonneg hε this) hM₁
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
      exact mul_nonneg this hM₂.le
  · have : aggregate (fun _ : Fin 2 => (1 : ℝ))
        ![ε * (Ω / (ε * M₁ + M₂)) * M₁, Ω / (ε * M₁ + M₂) * M₂] = Ω := by
      simp only [aggregate, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul]
      field_simp
    rw [this]; exact hmax

/-- Nosal and Rocheteau (2011), (10.21)–(10.22) p. 264: in the two-currency economy, for a
`SurplusShape`, `σ > 0` and `r > 0`, every optimal portfolio has the same total real balances
(so `q` is unique while the composition is not). -/
theorem twoCurrency_total_eq {r σ Ωs : ℝ} {S : ℝ → ℝ} {x y : Fin 2 → ℝ}
    (hS : SurplusShape S Ωs) (hσ : 0 < σ) (hr : 0 < r)
    (hx : IsOptimal (fun _ : Fin 2 => r) (fun _ => 1) σ S x)
    (hy : IsOptimal (fun _ : Fin 2 => r) (fun _ => 1) σ S y) : x 0 + x 1 = y 0 + y 1 := by
  have hρ : IsBestRatio (fun _ : Fin 2 => r) (fun _ => 1) r :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  have := hx.aggregate_eq hS hσ hρ hr (fun _ => zero_le_one) hy
  simpa [aggregate, Fin.sum_univ_two] using this

/-- Nosal and Rocheteau (2011), (10.33)–(10.35) p. 272 (rate-of-return dominance puzzle): money
(cost `r`, fully liquid) and bonds with real rate `r_b > −1` (cost `(r − r_b)/(1 + r_b)`,
liquidity `g_b > 0`). If money is held in an optimum, `r g_b ≤ (r − r_b)/(1 + r_b)`; for fully
liquid bonds (`g_b = 1`) and `r ≥ 0` this is `r_b ≤ 0`. -/
theorem bond_rate_nonpos {r rb σ : ℝ} {S : ℝ → ℝ} {x : Fin 2 → ℝ} (hr : 0 ≤ r) (hrb : -1 < rb)
    (hx : IsOptimal ![r, (r - rb) / (1 + rb)] ![1, 1] σ S x) (h₀ : 0 < x 0) : rb ≤ 0 := by
  have := hx.cost_mul_le (j := 0) (k := 1) h₀ (by simp) (by simp)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at this
  have hpos : 0 < 1 + rb := by linarith
  rw [le_div_iff₀ hpos] at this
  nlinarith

/-- Nosal and Rocheteau (2011), p. 272 ("interest-bearing government bonds cannot coexist with
fiat money"): with fully liquid bonds paying `r_b > 0`, money is not held in any optimum. -/
theorem money_zero_of_bond_rate_pos {r rb σ : ℝ} {S : ℝ → ℝ} {x : Fin 2 → ℝ} (hr : 0 ≤ r)
    (hrb : 0 < rb) (hx : IsOptimal ![r, (r - rb) / (1 + rb)] ![1, 1] σ S x) : x 0 = 0 := by
  rcases (hx.1 0).lt_or_eq with h | h
  · exact absurd (bond_rate_nonpos hr (by linarith) hx h) (not_le.mpr hrb)
  · exact h.symm

/-- Nosal and Rocheteau (2011), (10.38)–(10.41) p. 273: with bonds of liquidity `g ≥ 0`, if money
and bonds are both held in an optimum then `r_b = r(1 − g)/(1 + gr)` (for `r ≥ 0`, `r_b > −1`);
in particular `r_b = 0` for `g = 1` and `r_b = r` for `g = 0` (illiquid bonds). -/
theorem illiquidBond_rate {r rb gb σ : ℝ} {S : ℝ → ℝ} {x : Fin 2 → ℝ} (hr : 0 ≤ r)
    (hrb : -1 < rb) (hgb : 0 ≤ gb) (hx : IsOptimal ![r, (r - rb) / (1 + rb)] ![1, gb] σ S x)
    (h₀ : 0 < x 0) (h₁ : 0 < x 1) : rb = r * (1 - gb) / (1 + gb * r) := by
  have hpos : 0 < 1 + rb := by linarith
  have key : r * gb * (1 + rb) = r - rb := by
    rcases hgb.lt_or_eq with hg | hg
    · have := hx.ratio_tie (j := 0) (k := 1) h₀ h₁ (by simp) (by simpa using hg)
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at this
      rw [this]; field_simp
    · have := (hx.cost_illiquid (k := 1) (by simpa using hg.symm)).2 h₁
      simp only [Fin.isValue, Matrix.cons_val_one] at this
      rw [← hg]
      have := (div_eq_zero_iff.mp this).resolve_right hpos.ne'
      linarith
  have hd : 0 < 1 + gb * r := by positivity
  rw [eq_div_iff hd.ne']
  linarith

/-- Nosal and Rocheteau (2011), (10.37) p. 272 and p. 274 (`φ = c(q)/(M + gB)`; open-market
operations are irrelevant): if money and bonds tie (`(r − r_b)/(1 + r_b) = r g`), `Ω ≥ 0` is
optimal, and `M, B ≥ 0` with `M + gB > 0`, then the market-clearing portfolio `(φM, φB)` is
optimal for `φ = Ω/(M + gB)`; output depends on `M + gB` only through `Ω`. -/
theorem bonds_isOptimal {r rb gb σ Ω M B : ℝ} {S : ℝ → ℝ} (hgb : 0 ≤ gb)
    (htie : (r - rb) / (1 + rb) = r * gb) (hΩ : 0 ≤ Ω)
    (hmax : IsMaxOn (reduced r σ S) (Set.Ici 0) Ω) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hpos : 0 < M + gb * B) :
    IsOptimal ![r, (r - rb) / (1 + rb)] ![1, gb] σ S
      ![Ω / (M + gb * B) * M, Ω / (M + gb * B) * B] := by
  have hρ : IsBestRatio ![r, (r - rb) / (1 + rb)] ![1, gb] r := by
    refine ⟨fun k => ?_, ⟨0, by simp, by simp⟩⟩
    fin_cases k
    · simp
    · simp [htie]
  have hg : ∀ k, 0 ≤ (![1, gb] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using hgb
  refine (isOptimal_iff hρ hg).mpr ⟨fun k => ?_, fun k _ => ?_, ?_⟩
  · have : 0 ≤ Ω / (M + gb * B) := div_nonneg hΩ hpos.le
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact mul_nonneg this hM
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
      exact mul_nonneg this hB
  · fin_cases k
    · simp
    · simp [htie]
  · have : aggregate ![1, gb] ![Ω / (M + gb * B) * M, Ω / (M + gb * B) * B] = Ω := by
      simp only [aggregate, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul]
      field_simp
    rw [this]; exact hmax

/-- Nosal and Rocheteau (2011), (10.37) p. 272: with money and bonds both in positive supply, for
a `SurplusShape`, `σ > 0` and `r > 0`, the market-clearing portfolio `(φM, φB)` is optimal iff
`φ = Ω/(M + gB)`, where `Ω` is the unique optimal aggregate. -/
theorem bonds_isOptimal_iff {r rb gb σ Ωs Ω M B φ : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hσ : 0 < σ) (hr : 0 < r) (hgb : 0 ≤ gb) (htie : (r - rb) / (1 + rb) = r * gb)
    (hΩ : 0 ≤ Ω) (hmax : IsMaxOn (reduced r σ S) (Set.Ici 0) Ω) (hM : 0 < M) (hB : 0 ≤ B) :
    IsOptimal ![r, (r - rb) / (1 + rb)] ![1, gb] σ S ![φ * M, φ * B] ↔
      φ = Ω / (M + gb * B) := by
  have hpos : 0 < M + gb * B := by positivity
  have hρ : IsBestRatio ![r, (r - rb) / (1 + rb)] ![1, gb] r := by
    refine ⟨fun k => ?_, ⟨0, by simp, by simp⟩⟩
    fin_cases k
    · simp
    · simp [htie]
  have hg : ∀ k, 0 ≤ (![1, gb] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using hgb
  have hopt := bonds_isOptimal hgb htie hΩ hmax hM.le hB hpos
  constructor
  · intro hx
    have he := hx.aggregate_eq hS hσ hρ hr hg hopt
    simp only [aggregate, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul] at he
    rw [eq_div_iff hpos.ne']
    have : Ω / (M + gb * B) * M + gb * (Ω / (M + gb * B) * B) = Ω := by field_simp
    linarith
  · rintro rfl; exact hopt

/-- Nosal and Rocheteau (2011), (11.30)–(11.33) p. 302 (`iν_k(p_k + κ_k) − r(p_k − p_k*) = 0`):
money (index `m`, cost `i`, liquidity `1`) and an asset `k` with price `p`, dividend `κ`,
liquidity `ν ≥ 0` (cost `rp − κ = r(p − p*)`, liquidity `ν(p + κ)`). If both are held in an
optimum, then `rp − κ = iν(p + κ)`. -/
theorem assetPricing_tie {ι : Type*} [Fintype ι] {c g x : ι → ℝ} {σ i r p κ ν : ℝ}
    {S : ℝ → ℝ} (hx : IsOptimal c g σ S x) {m k : ι} (hcm : c m = i) (hgm : g m = 1)
    (hck : c k = r * p - κ) (hgk : g k = ν * (p + κ)) (hgk0 : 0 ≤ ν * (p + κ))
    (hxm : 0 < x m) (hxk : 0 < x k) : r * p - κ = i * (ν * (p + κ)) := by
  rcases hgk0.lt_or_eq with hg | hg
  · have := hx.ratio_tie hxm hxk (by rw [hgm]; exact one_pos) (by rw [hgk]; exact hg)
    rw [hcm, hgm, hck, hgk, mul_one] at this
    linarith
  · have := (hx.cost_illiquid (k := k) (by rw [hgk, ← hg])).2 hxk
    rw [hck] at this
    rw [this, ← hg, mul_zero]

/-- Nosal and Rocheteau (2011), (11.33) p. 302: from the pricing tie
`rp − κ = iν(p + κ)`, `p = (1 + iν)κ/(r − iν)` whenever `r ≠ iν`. -/
theorem assetPrice_eq {i r p κ ν : ℝ} (h : r * p - κ = i * (ν * (p + κ))) (hne : r - i * ν ≠ 0) :
    p = (1 + i * ν) * κ / (r - i * ν) := by
  rw [eq_div_iff hne]
  linarith

/-- Nosal and Rocheteau (2011), p. 302 ("it is obvious that `r > iν_k` for the asset price to be
nonnegative"): if the asset price is positive, `κ > 0`, `i ≥ 0` and `ν ≥ 0`, the tie forces
`r > iν`. -/
theorem rate_gt_of_held {i r p κ ν : ℝ} (h : r * p - κ = i * (ν * (p + κ))) (hp : 0 < p)
    (hκ : 0 < κ) (hi : 0 ≤ i) (hν : 0 ≤ ν) : i * ν < r := by
  have h1 : p * (r - i * ν) = κ * (1 + i * ν) := by linarith
  have h2 : 0 < κ * (1 + i * ν) := by positivity
  by_contra hc
  push Not at hc
  have : p * (r - i * ν) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), (11.35) p. 303: under the pricing tie with `p > 0` and
`1 + iν ≠ 0`, the gross return of the asset is `(κ + p)/p = (1 + r)/(1 + iν)`. -/
theorem assetReturn_eq {i r p κ ν : ℝ} (h : r * p - κ = i * (ν * (p + κ))) (hp : 0 < p)
    (hd : 1 + i * ν ≠ 0) : (κ + p) / p = (1 + r) / (1 + i * ν) := by
  rw [div_eq_div_iff hp.ne' hd]
  linarith

/-- Nosal and Rocheteau (2011), (11.36) p. 303, corrected: for `i > 0`, `ν_k > ν_{k'} ≥ 0` the
return ratio `R_{k'}/R_k = (1 + iν_k)/(1 + iν_{k'})` exceeds `1` (the book prints `> 0`, which is
true but does not deliver the stated ordering `R_{k'} > R_k`). -/
theorem assetReturn_ratio_gt_one {i r ν ν' : ℝ} (hi : 0 < i) (hν' : 0 ≤ ν') (hνν : ν' < ν)
    (hr : -1 < r) :
    1 < ((1 + r) / (1 + i * ν')) / ((1 + r) / (1 + i * ν)) ∧
      ((1 + r) / (1 + i * ν')) / ((1 + r) / (1 + i * ν)) = (1 + i * ν) / (1 + i * ν') := by
  have h1 : 0 < 1 + i * ν' := by positivity
  have h2 : 0 < 1 + i * ν := by nlinarith
  have h3 : 0 < 1 + r := by linarith
  have heq : ((1 + r) / (1 + i * ν')) / ((1 + r) / (1 + i * ν)) =
      (1 + i * ν) / (1 + i * ν') := by
    field_simp
  refine ⟨?_, heq⟩
  rw [heq, one_lt_div h1]
  nlinarith

/-- Nosal and Rocheteau (2011), (11.31)–(11.34) p. 302–303 (market clearing at exogenous asset
supplies): if every asset ties with money (`c_k = i g_k`, money `m` with `g_m = 1`), `Ω` is
an optimal aggregate, and the other assets are held at their supplies `A_k ≥ 0` with liquid value
`L = Σ_{k ≠ m} g_k A_k ≤ Ω`, then holding `Ω − L` in real balances is optimal; money is valued
(`Ω − L > 0`) iff `L < Ω`, the form of (11.34). -/
theorem isOptimal_of_supplies {ι : Type*} [Fintype ι] [DecidableEq ι] {c g A : ι → ℝ}
    {σ i Ω : ℝ} {S : ℝ → ℝ} {m : ι} (hg : ∀ k, 0 ≤ g k) (hgm : g m = 1)
    (htie : ∀ k, c k = i * g k) (hA : ∀ k, 0 ≤ A k)
    (hmax : IsMaxOn (reduced i σ S) (Set.Ici 0) Ω)
    (hL : ∑ k ∈ Finset.univ.erase m, g k * A k ≤ Ω) :
    IsOptimal c g σ S (Function.update A m (Ω - ∑ k ∈ Finset.univ.erase m, g k * A k)) := by
  have hρ : IsBestRatio c g i := ⟨fun k => (htie k).ge, ⟨m, by rw [hgm]; exact one_pos,
    htie m⟩⟩
  refine (isOptimal_iff hρ hg).mpr ⟨fun k => ?_, fun k _ => htie k, ?_⟩
  · by_cases hk : k = m
    · subst hk; simp only [Function.update_self]; linarith
    · rw [Function.update_of_ne hk]; exact hA k
  · have : aggregate g (Function.update A m (Ω - ∑ k ∈ Finset.univ.erase m, g k * A k)) = Ω := by
      rw [aggregate, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      have hs : ∑ k ∈ Finset.univ.erase m,
          g k * Function.update A m (Ω - ∑ k ∈ Finset.univ.erase m, g k * A k) k =
          ∑ k ∈ Finset.univ.erase m, g k * A k :=
        Finset.sum_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hs, Function.update_self, hgm]
      ring
    rw [this]; exact hmax

/-- Nosal and Rocheteau (2011), (6.13)–(6.16) pp. 133–134: the cost of holding real balances when
money grows at gross rate `γ` and pays nominal interest `i_m`,
`(γ − β(1 + i_m))/(β(1 + i_m))`. -/
noncomputable def currencyCost (β γ im : ℝ) : ℝ := (γ - β * (1 + im)) / (β * (1 + im))

/-- Nosal and Rocheteau (2011), p. 133 ("we need `γ ≥ β(1 + i_m)`"): for a `SurplusShape`,
`σ > 0`, `β > 0` and `1 + i_m > 0`, the money-demand problem with interest on currency has a
solution iff `γ ≥ β(1 + i_m)`. -/
theorem interestOnCurrency_exists_iff {β γ im σ Ωs : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hσ : 0 < σ) (hβ : 0 < β) (him : 0 < 1 + im) :
    (∃ z : Fin 1 → ℝ, IsOptimal (fun _ => currencyCost β γ im) (fun _ => 1) σ S z) ↔
      β * (1 + im) ≤ γ := by
  rw [exists_isOptimal_iff hS hσ (fun _ => zero_le_one)]
  have hd : 0 < β * (1 + im) := mul_pos hβ him
  constructor
  · intro h
    have := h 0
    rw [currencyCost, div_nonneg_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  · intro h _
    exact div_nonneg (by linarith) hd.le

/-- Nosal and Rocheteau (2011), (6.18) p. 135 ("`q = q*` iff `γ = β(1 + i_m)`"): if `S` has zero
left derivative at the satiation point (TIOLI, `u'(q*) = c'(q*)`), `σ > 0` and
`γ ≥ β(1 + i_m)`, holding satiation real balances `Ω*` is optimal iff `γ = β(1 + i_m)`. -/
theorem interestOnCurrency_sat_iff {β γ im σ Ωs : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hL : HasDerivWithinAt S 0 (Set.Iio Ωs) Ωs) (hσ : 0 < σ) (hβ : 0 < β) (him : 0 < 1 + im)
    (hγ : β * (1 + im) ≤ γ) :
    IsOptimal (fun _ : Fin 1 => currencyCost β γ im) (fun _ => 1) σ S (fun _ => Ωs) ↔
      γ = β * (1 + im) := by
  have hd : 0 < β * (1 + im) := mul_pos hβ him
  have h0 : 0 ≤ currencyCost β γ im := div_nonneg (by linarith) hd.le
  have hρ : IsBestRatio (fun _ : Fin 1 => currencyCost β γ im) (fun _ => 1)
      (currencyCost β γ im) := ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  have hagg : aggregate (fun _ : Fin 1 => (1 : ℝ)) (fun _ => Ωs) = Ωs := by simp [aggregate]
  rw [isOptimal_iff hρ fun _ => zero_le_one, hagg, isMaxOn_reduced_sat_iff hS hL h0 hσ]
  constructor
  · rintro ⟨_, _, h⟩
    rw [currencyCost, div_eq_zero_iff] at h
    rcases h with h | h
    · linarith
    · linarith
  · intro h
    refine ⟨fun _ => hS.sat_pos.le, fun _ _ => by simp, ?_⟩
    rw [currencyCost, h, sub_self, zero_div]

end NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Instances of the portfolio lemma (non-vacuity)

Nosal and Rocheteau (2011), p. 254–255 (the take-it-or-leave-it surplus
`S(Ω) = u[q(Ω)] − c[q(Ω)]`, `q(Ω) = min(q*, c⁻¹(Ω))`) and the book's example `u(q) = 2√q`,
`c(q) = q` (`q* = 1`).

* `tioliSurplus_shape`: for every `DMPrefs` (Ch 1, p. 16), the take-it-or-leave-it surplus has the
  `SurplusShape` with satiation point `Ω* = c(q*)`; under the `DMPrefs.Smooth` mixin it has zero
  left derivative at `Ω*` (`tioliSurplus_hasDerivWithinAt_sat`, from `u'(q*) = c'(q*)`).
* With `u = 2√q`, `c = q`: `S(Ω) = 2√Ω − Ω` on `[0, 1]`, `S = 1` after; the optimal aggregate is
  `Ω = (σ/(σ + ρ))²` (`sqrt_isMaxOn`), i.e. `σ S'(Ω) = σ(1/√Ω − 1) = ρ`.
* Two assets with costs `(1, 2)`: the unique optimum holds only the first
  (`twoAsset_isOptimal_iff`). Three assets with costs `(1, 2, 3)` and liquidity `(1, 2, 1)`: the
  first two tie, the optima are exactly the splits of `Ω = 1/4` between them
  (`threeAsset_isOptimal_iff`), and there are distinct optima (`threeAsset_indeterminate`).
* The hypotheses of the Ch 6, 10 and 11 corollaries are satisfiable: coexisting money and capital
  at `R = 1`, capital alone at `R = 3/2`, two currencies at every exchange rate, money and bonds
  with `g = 1/2`, `r_b = 1/3` (equation (10.41)), a Lucas tree priced by (11.33), and satiation at
  `γ = β(1 + i_m)`.
-/

namespace NosalRocheteau.MoneyInEquilibrium.PortfolioExamples

open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma
open NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries

/-- Nosal and Rocheteau (2011), pp. 254–255: the buyer's take-it-or-leave-it surplus as a function
of liquid wealth, `S(Ω) = u(c⁻¹(min Ω c(q*))) − min Ω c(q*)` (`= u[q(Ω)] − c[q(Ω)]`). -/
noncomputable def tioliSurplus (P : DMPrefs) (Ω : ℝ) : ℝ :=
  P.u (P.cinv (min Ω (P.c P.qstar))) - min Ω (P.c P.qstar)

/-- Nosal and Rocheteau (2011), pp. 254–255 and p. 16: for every `DMPrefs`, the
take-it-or-leave-it surplus has the `SurplusShape` with satiation point `c(q*)`. -/
theorem tioliSurplus_shape (P : DMPrefs) : SurplusShape (tioliSurplus P) (P.c P.qstar) := by
  have hpos : 0 < P.c P.qstar := P.c_pos P.qstar_pos
  have hsub : Set.Icc 0 (P.c P.qstar) ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have hc : StrictConcaveOn ℝ (Set.Icc 0 (P.c P.qstar)) (fun y => P.u (P.cinv y) - y) :=
    (P.u_cinv_strictConcaveOn.subset hsub (convex_Icc _ _)).sub_convexOn
      (convexOn_id (convex_Icc _ _))
  have hm : MonotoneOn (fun y => P.u (P.cinv y) - y) (Set.Icc 0 (P.c P.qstar)) := by
    intro x hx y hy hxy
    have hcx : P.cinv x ∈ Set.Icc 0 P.qstar :=
      ⟨P.cinv_nonneg x, by
        rw [← P.cinv_c P.qstar_pos.le]
        exact P.cinv_strictMonoOn.monotoneOn hx.1 (Set.mem_Ici.mpr hpos.le) hx.2⟩
    have hcy : P.cinv y ∈ Set.Icc 0 P.qstar :=
      ⟨P.cinv_nonneg y, by
        rw [← P.cinv_c P.qstar_pos.le]
        exact P.cinv_strictMonoOn.monotoneOn hy.1 (Set.mem_Ici.mpr hpos.le) hy.2⟩
    have hxy' := P.cinv_strictMonoOn.monotoneOn hx.1 hy.1 hxy
    have h := P.surplus_strictMonoOn.monotoneOn hcx hcy hxy'
    simp only [DMPrefs.surplus, P.c_cinv hx.1, P.c_cinv hy.1] at h
    exact h
  have hcont : ContinuousOn (fun y => P.u (P.cinv y) - y) (Set.Icc 0 (P.c P.qstar)) :=
    ((P.u_continuousOn.comp P.cinv_continuousOn fun y _ => P.cinv_nonneg y).sub
      continuousOn_id).mono hsub
  exact SurplusShape.of_comp_min (h := fun y => P.u (P.cinv y) - y) hpos hc hm hcont

/-- Nosal and Rocheteau (2011), p. 255 ("when `q = q*`, the liquidity return ... is zero") and
p. 17 (`u'(q*) = c'(q*)`): under `DMPrefs.Smooth`, the take-it-or-leave-it surplus has zero left
derivative at the satiation point `c(q*)`. -/
theorem tioliSurplus_hasDerivWithinAt_sat {P : DMPrefs} (hS : P.Smooth) :
    HasDerivWithinAt (tioliSurplus P) 0 (Set.Iio (P.c P.qstar)) (P.c P.qstar) := by
  have hpos : 0 < P.c P.qstar := P.c_pos P.qstar_pos
  have hd := (hS.hasDerivAt_u_cinv hpos).sub (hasDerivAt_id (P.c P.qstar))
  rw [P.cinv_c P.qstar_pos.le, hS.deriv_u_qstar,
    div_self (hS.deriv_c_pos P.qstar_pos).ne', sub_self] at hd
  refine hd.hasDerivWithinAt.congr (fun y hy => ?_) ?_
  · simp only [tioliSurplus, min_eq_left (le_of_lt (Set.mem_Iio.mp hy)), Pi.sub_apply, id]
  · simp only [tioliSurplus, min_self, Pi.sub_apply, id]

/-- Nosal and Rocheteau (2011), Ch 9 example `u = 2√q`, `c = q` (`q* = 1`): the
take-it-or-leave-it surplus is `2√Ω − Ω` on `[0, 1]`. -/
theorem sqrtSurplus_of_le {Ω : ℝ} (h0 : 0 ≤ Ω) (h1 : Ω ≤ 1) :
    tioliSurplus sqrtLinear Ω = 2 * Real.sqrt Ω - Ω := by
  have hc : sqrtLinear.c sqrtLinear.qstar = 1 := sqrtLinear_qstar
  have hinv : sqrtLinear.cinv Ω = Ω := sqrtLinear.cinv_c h0
  simp only [tioliSurplus, hc, min_eq_left h1, hinv]
  rfl

/-- Nosal and Rocheteau (2011), Ch 9 example: the take-it-or-leave-it surplus with `u = 2√q`,
`c = q` is `1` (`= u(q*) − c(q*)`) from `Ω = 1` on. -/
theorem sqrtSurplus_of_ge {Ω : ℝ} (h1 : 1 ≤ Ω) : tioliSurplus sqrtLinear Ω = 1 := by
  have hc : sqrtLinear.c sqrtLinear.qstar = 1 := sqrtLinear_qstar
  have hinv : sqrtLinear.cinv 1 = 1 := sqrtLinear.cinv_c zero_le_one
  simp only [tioliSurplus, hc, min_eq_right h1, hinv]
  change 2 * Real.sqrt 1 - 1 = 1
  rw [Real.sqrt_one]; norm_num

/-- Nosal and Rocheteau (2011), (4.14) p. 69 with `u = 2√q`, `c = q`: for `σ > 0`, `ρ ≥ 0` the
optimal aggregate liquidity is `Ω = (σ/(σ + ρ))²` (`σ(1/√Ω − 1) = ρ`). -/
theorem sqrt_isMaxOn {ρ σ : ℝ} (hσ : 0 < σ) (hρ : 0 ≤ ρ) :
    IsMaxOn (reduced ρ σ (tioliSurplus sqrtLinear)) (Set.Ici 0) ((σ / (σ + ρ)) ^ 2) := by
  set a := σ / (σ + ρ) with ha
  have hsr : 0 < σ + ρ := by linarith
  have ha0 : 0 < a := div_pos hσ hsr
  have ha1 : a ≤ 1 := (div_le_one hsr).mpr (by linarith)
  have hae : a * (σ + ρ) = σ := by rw [ha]; field_simp
  have hSa : tioliSurplus sqrtLinear (a ^ 2) = 2 * a - a ^ 2 := by
    rw [sqrtSurplus_of_le (by positivity) (by nlinarith), Real.sqrt_sq ha0.le]
  rw [isMaxOn_reduced_iff_supergradient]
  intro y hy
  rw [hSa]
  rcases le_total y 1 with hy1 | hy1
  · rw [sqrtSurplus_of_le hy hy1]
    set s := Real.sqrt y with hs
    have hss : s ^ 2 = y := Real.sq_sqrt hy
    rw [← hss]
    have e1 : a * a * (σ + ρ) = σ * a := by rw [mul_assoc, hae]; ring
    have e2 : a * s * (σ + ρ) = σ * s := by
      rw [mul_comm a s, mul_assoc, hae, mul_comm]
    nlinarith [mul_nonneg hsr.le (sq_nonneg (s - a))]
  · rw [sqrtSurplus_of_ge hy1]
    have e1 : a * a * (σ + ρ) = σ * a := by rw [mul_assoc, hae]; ring
    nlinarith [mul_nonneg hρ (mul_nonneg (sub_nonneg.mpr ha1) ha0.le),
      mul_nonneg hρ (sub_nonneg.mpr hy1)]

/-- Nosal and Rocheteau (2011), (4.14) with `u = 2√q`, `c = q`, `σ = ρ = 1`: the optimal aggregate
is `1/4`. -/
theorem sqrt_isMaxOn_quarter :
    IsMaxOn (reduced 1 1 (tioliSurplus sqrtLinear)) (Set.Ici 0) (1 / 4) := by
  have := sqrt_isMaxOn (ρ := 1) (σ := 1) one_pos zero_le_one
  norm_num at this ⊢
  exact this

/-- Nosal and Rocheteau (2011), p. 255 (ii) with two assets of costs `(1, 2)`, liquidity `(1, 1)`,
`σ = 1` and `u = 2√q`, `c = q`: the unique optimum holds `1/4` of the cheaper asset and none of
the other. -/
theorem twoAsset_isOptimal_iff {x : Fin 2 → ℝ} :
    IsOptimal ![1, 2] ![1, 1] 1 (tioliSurplus sqrtLinear) x ↔ x = ![1 / 4, 0] := by
  have hρ : IsBestRatio ![(1 : ℝ), 2] ![1, 1] 1 := by
    refine ⟨fun k => ?_, ⟨0, by simp, by simp⟩⟩
    fin_cases k <;> norm_num
  have hg : ∀ k, 0 ≤ (![1, 1] : Fin 2 → ℝ) k := fun k => by fin_cases k <;> simp
  have hopt : IsOptimal ![1, 2] ![1, 1] 1 (tioliSurplus sqrtLinear) ![1 / 4, 0] := by
    refine (isOptimal_iff hρ hg).mpr ⟨fun k => ?_, fun k hk => ?_, ?_⟩
    · fin_cases k <;> norm_num
    · fin_cases k
      · simp
      · simp at hk
    · have : aggregate ![(1 : ℝ), 1] ![1 / 4, 0] = 1 / 4 := by
        simp [aggregate, Fin.sum_univ_two]
      rw [this]; exact sqrt_isMaxOn_quarter
  constructor
  · intro hx
    have h1 : x 1 = 0 := by
      rcases (hx.1 1).lt_or_eq with h | h
      · have := hx.holdsOnlyBest hρ hg 1 h
        norm_num at this
      · exact h.symm
    have he := hx.aggregate_eq (tioliSurplus_shape sqrtLinear) one_pos hρ one_pos hg hopt
    simp [aggregate, Fin.sum_univ_two, h1] at he
    ext k; fin_cases k
    · simpa using he
    · simpa using h1
  · rintro rfl; exact hopt

/-- Nosal and Rocheteau (2011), p. 264 (iii) with three assets of costs `(1, 2, 3)`, liquidity
`(1, 2, 1)`, `σ = 1`, `u = 2√q`, `c = q`: the first two tie (`c/g = 1`), the third is dominated;
a portfolio is optimal iff it splits `Ω = 1/4` between the first two and holds none of the
third. -/
theorem threeAsset_isOptimal_iff {x : Fin 3 → ℝ} :
    IsOptimal ![1, 2, 3] ![1, 2, 1] 1 (tioliSurplus sqrtLinear) x ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 = 0 ∧ x 0 + 2 * x 1 = 1 / 4 := by
  have hρ : IsBestRatio ![(1 : ℝ), 2, 3] ![1, 2, 1] 1 := by
    refine ⟨fun k => ?_, ⟨0, by simp, by simp⟩⟩
    fin_cases k <;> norm_num
  have hg : ∀ k, 0 ≤ (![1, 2, 1] : Fin 3 → ℝ) k := fun k => by fin_cases k <;> norm_num
  have hagg : ∀ y : Fin 3 → ℝ, aggregate ![1, 2, 1] y = y 0 + 2 * y 1 + y 2 := fun y => by
    simp [aggregate, Fin.sum_univ_three]
  rw [isOptimal_iff hρ hg, hagg]
  constructor
  · rintro ⟨hx, hb, hmax⟩
    have h2 : x 2 = 0 := by
      rcases (hx 2).lt_or_eq with h | h
      · have := hb 2 h
        norm_num at this
      · exact h.symm
    have hu := isMaxOn_reduced_unique (tioliSurplus_shape sqrtLinear) one_pos one_pos
      (by linarith [hx 0, hx 1, hx 2]) (by norm_num) hmax sqrt_isMaxOn_quarter
    exact ⟨hx 0, hx 1, h2, by linarith⟩
  · rintro ⟨h0, h1, h2, hs⟩
    refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
    · fin_cases k
      · exact h0
      · exact h1
      · simp [h2]
    · fin_cases k
      · simp
      · simp
      · simp [h2] at hk
    · rw [h2, add_zero, hs]; exact sqrt_isMaxOn_quarter

/-- Nosal and Rocheteau (2011), p. 264 ("does not pin down a unique composition"): in the
three-asset instance there are two distinct optimal portfolios. -/
theorem threeAsset_indeterminate :
    IsOptimal ![1, 2, 3] ![1, 2, 1] 1 (tioliSurplus sqrtLinear) ![1 / 4, 0, 0] ∧
      IsOptimal ![1, 2, 3] ![1, 2, 1] 1 (tioliSurplus sqrtLinear) ![0, 1 / 8, 0] ∧
      (![1 / 4, 0, 0] : Fin 3 → ℝ) ≠ ![0, 1 / 8, 0] := by
  refine ⟨threeAsset_isOptimal_iff.mpr (by norm_num), threeAsset_isOptimal_iff.mpr (by norm_num),
    fun h => ?_⟩
  have := congrFun h 0
  norm_num at this

/-- Nosal and Rocheteau (2011), §10.1.1, p. 256, non-vacuity of `moneyCapital_coexist`: with
`β = 1/2`, `R = 1`, `σ = 1` and `u = 2√q`, `c = q`, holding `1/8` of money and `1/8` of capital
is optimal (both assets held). -/
theorem moneyCapital_coexist_instance :
    IsOptimal (fun k => returnCost (1 / 2) (![1, 1] k)) (fun _ => 1) 1
      (tioliSurplus sqrtLinear) ![1 / 8, 1 / 8] := by
  have hc : (fun k : Fin 2 => returnCost (1 / 2) (![1, 1] k)) = fun _ => 1 := by
    funext k; fin_cases k <;> norm_num [returnCost]
  rw [hc]
  have hρ : IsBestRatio (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 1 :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  refine (isOptimal_iff hρ fun _ => zero_le_one).mpr ⟨fun k => ?_, fun _ _ => by simp, ?_⟩
  · fin_cases k <;> norm_num
  · have : aggregate (fun _ : Fin 2 => (1 : ℝ)) ![1 / 8, 1 / 8] = 1 / 4 := by
      simp [aggregate, Fin.sum_univ_two]; norm_num
    rw [this]; exact sqrt_isMaxOn_quarter

/-- Nosal and Rocheteau (2011), §10.1.1, p. 256, non-vacuity of `moneyCapital_money_zero`: with
`β = 1/2`, `R = 3/2` (`βR = 3/4 ≤ 1`), `σ = 1` and `u = 2√q`, `c = q`, holding only capital,
`9/16` units of DM liquidity, is optimal (capital costs `1/3`, money `1`). -/
theorem moneyCapital_capital_instance :
    IsOptimal (fun k => returnCost (1 / 2) (![1, 3 / 2] k)) (fun _ => 1) 1
      (tioliSurplus sqrtLinear) ![0, 9 / 16] := by
  have hc : (fun k : Fin 2 => returnCost (1 / 2) (![1, 3 / 2] k)) = ![1, 1 / 3] := by
    funext k; fin_cases k <;> norm_num [returnCost]
  rw [hc]
  have hρ : IsBestRatio ![(1 : ℝ), 1 / 3] (fun _ => 1) (1 / 3) := by
    refine ⟨fun k => ?_, ⟨1, one_pos, by simp⟩⟩
    fin_cases k <;> norm_num
  have hmax := sqrt_isMaxOn (ρ := 1 / 3) (σ := 1) one_pos (by norm_num)
  refine (isOptimal_iff hρ fun _ => zero_le_one).mpr ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · fin_cases k <;> norm_num
  · fin_cases k
    · simp at hk
    · simp
  · have : aggregate (fun _ : Fin 2 => (1 : ℝ)) ![0, 9 / 16] = (1 / (1 + 1 / 3)) ^ 2 := by
      simp [aggregate, Fin.sum_univ_two]; norm_num
    rw [this]; exact hmax

/-- Nosal and Rocheteau (2011), §10.2.1, p. 264, non-vacuity of `exchangeRate_indeterminate`:
with `r = 1`, `σ = 1`, `M₁ = M₂ = 1` and `u = 2√q`, `c = q`, every exchange rate `ε ≥ 0` gives an
optimal portfolio `(εφ₂, φ₂)` with `φ₂ = (1/4)/(ε + 1)`. -/
theorem exchangeRate_instance {ε : ℝ} (hε : 0 ≤ ε) :
    IsOptimal (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 1 (tioliSurplus sqrtLinear)
      ![ε * (1 / 4 / (ε * 1 + 1)) * 1, 1 / 4 / (ε * 1 + 1) * 1] :=
  exchangeRate_indeterminate (by norm_num) sqrt_isMaxOn_quarter hε zero_le_one one_pos

/-- Nosal and Rocheteau (2011), (10.41) p. 273, non-vacuity of `illiquidBond_rate`: with `r = 1`,
`g = 1/2`, `r_b = 1/3 = r(1 − g)/(1 + gr)`, `σ = 1`, `M = 1`, `B = 2` and `u = 2√q`, `c = q`,
money and bonds are both held at `φ = 1/8`. -/
theorem illiquidBond_instance :
    IsOptimal ![1, (1 - 1 / 3) / (1 + 1 / 3)] ![1, 1 / 2] 1 (tioliSurplus sqrtLinear)
      ![1 / 4 / (1 + 1 / 2 * 2) * 1, 1 / 4 / (1 + 1 / 2 * 2) * 2] :=
  bonds_isOptimal (by norm_num) (by norm_num) (by norm_num) sqrt_isMaxOn_quarter zero_le_one
    (by norm_num) (by norm_num)

/-- Nosal and Rocheteau (2011), p. 272, non-vacuity of `bond_rate_nonpos`: with fully liquid
bonds at `r_b = 0`, money is held in an optimum (`r = 1`, `σ = 1`, `M = B = 1`). -/
theorem liquidBond_instance :
    IsOptimal ![1, (1 - 0) / (1 + 0)] ![1, 1] 1 (tioliSurplus sqrtLinear)
      ![1 / 4 / (1 + 1 * 1) * 1, 1 / 4 / (1 + 1 * 1) * 1] :=
  bonds_isOptimal (by norm_num) (by norm_num) (by norm_num) sqrt_isMaxOn_quarter zero_le_one
    zero_le_one (by norm_num)

/-- Nosal and Rocheteau (2011), (11.33) p. 302, non-vacuity of `assetPricing_tie`: money (cost
`i = 1`) and a Lucas tree with `r = 2`, `κ = 1`, `ν = 1/2` priced at
`p = (1 + iν)κ/(r − iν) = 1` are both held in an optimum (`σ = 1`, `u = 2√q`, `c = q`). -/
theorem lucasTree_instance :
    IsOptimal ![1, 2 * 1 - 1] ![1, 1 / 2 * (1 + 1)] 1 (tioliSurplus sqrtLinear)
      ![1 / 8, 1 / 8] := by
  have hc : (![1, 2 * 1 - 1] : Fin 2 → ℝ) = fun _ => 1 := by
    funext k; fin_cases k <;> norm_num
  have hg : (![1, 1 / 2 * (1 + 1)] : Fin 2 → ℝ) = fun _ => 1 := by
    funext k; fin_cases k <;> norm_num
  rw [hc, hg]
  have hρ : IsBestRatio (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 1 :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  refine (isOptimal_iff hρ fun _ => zero_le_one).mpr ⟨fun k => ?_, fun _ _ => by simp, ?_⟩
  · fin_cases k <;> norm_num
  · have : aggregate (fun _ : Fin 2 => (1 : ℝ)) ![1 / 8, 1 / 8] = 1 / 4 := by
      simp [aggregate, Fin.sum_univ_two]; norm_num
    rw [this]; exact sqrt_isMaxOn_quarter

/-- Nosal and Rocheteau (2011), (11.33) p. 302: the instance price `p = 1` solves (11.33) with
`i = 1`, `r = 2`, `κ = 1`, `ν = 1/2`. -/
theorem lucasTree_price : (1 : ℝ) = (1 + 1 * (1 / 2)) * 1 / (2 - 1 * (1 / 2)) := by norm_num

/-- Nosal and Rocheteau (2011), (6.18) p. 135, non-vacuity of `interestOnCurrency_sat_iff`: with
`u = 2√q`, `c = q` the left-derivative hypothesis holds, and at `β = 1/2`, `i_m = 0`, `γ = 1/2`
satiation real balances `Ω* = c(q*)` are optimal. -/
theorem interestOnCurrency_instance :
    IsOptimal (fun _ : Fin 1 => currencyCost (1 / 2) (1 / 2) 0) (fun _ => 1) 1
      (tioliSurplus sqrtLinear) (fun _ => sqrtLinear.c sqrtLinear.qstar) :=
  (interestOnCurrency_sat_iff (tioliSurplus_shape sqrtLinear)
    (tioliSurplus_hasDerivWithinAt_sat sqrtLinear_smooth) one_pos (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num)

end NosalRocheteau.MoneyInEquilibrium.PortfolioExamples

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Linking the money-demand shapes with the portfolio lemma

Nosal and Rocheteau (2011), Chapter 4, (4.12)–(4.14), pp. 66–67, and Section 4.2.3, pp. 82–84,
with the portfolio problem of Chapter 10, (10.4)–(10.7), pp. 255–256.

The money core has two shapes of a buyer surplus: `Protocol.DemandShape` (money demand,
Chapter 4) and `PortfolioSurplus.SurplusShape` (portfolio lemma, Chapters 6, 10, 11).
* The take-it-or-leave-it surplus `TakeItOrLeaveIt.tS` equals
  `PortfolioExamples.tioliSurplus` on `[0, ∞)` (`tS_eq_tioliSurplus`), so the TIOLI money demand
  `MoneyDemand.zD` solves the reduced portfolio problem with `tioliSurplus`
  (`zD_isMaxOn_reduced`).
* `DemandShape` together with monotonicity on `[0, z̄]` gives `SurplusShape`
  (`surplusShape_of_demandShape`), and `SurplusShape` with `S(0) = 0` and the Inada condition
  gives `DemandShape` (`demandShape_of_surplusShape`). Without monotonicity the implication
  `DemandShape → SurplusShape` is false: `S(z) = √(min(z, 1)) − min(z, 1)` is a `DemandShape`
  and a `DemandSmooth` with threshold `1`, but it is not monotone, hence not a `SurplusShape`
  (`cex_demandShape`, `cex_demandSmooth`, `cex_not_surplusShape`).
* Hence the portfolio lemma applies to take-it-or-leave-it (`tS_surplusShape`,
  `tioli_exists_isOptimal_iff`) and to proportional bargaining for every `θ ∈ (0, 1]`
  (`Proportional.propSb_surplusShape`, `prop_exists_isOptimal_iff`, `prop_aggregate_eq`), but
  not to Nash bargaining with `θ < 1` (`NashDemand.nashSb_not_surplusShape`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.PortfolioLink

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma NosalRocheteau.MoneyInEquilibrium.Proportional
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66, and Ch 10, pp. 254–255: the
take-it-or-leave-it surplus of the money core equals the portfolio chapter's
`tioliSurplus` on `[0, ∞)`. -/
theorem tS_eq_tioliSurplus {z : ℝ} (hz : 0 ≤ z) : tS P z = tioliSurplus P z := by
  unfold tioliSurplus
  rcases le_total z (P.c P.qstar) with h | h
  · rw [min_eq_left h, tS_eq_g hz h, g]
  · rw [min_eq_right h, tS_of_le h, P.cinv_c P.qstar_pos.le, DMPrefs.surplus]

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, and Ch 10, (10.4), p. 255: the money-demand
objective with `tS` and the reduced portfolio objective with `tioliSurplus` agree on `[0, ∞)`. -/
theorem demandObj_eq_reduced_tioli {σ ρ z : ℝ} (hz : 0 ≤ z) :
    demandObj (tS P) σ ρ z = reduced ρ σ (tioliSurplus P) z := by
  unfold demandObj reduced
  rw [tS_eq_tioliSurplus hz]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, and Ch 10, (10.4), p. 255: an aggregate is
optimal for the money-demand problem with `tS` iff it is optimal for the reduced portfolio
problem with `tioliSurplus`. -/
theorem isMaxOn_tS_iff {σ ρ z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (tS P) σ ρ) (Set.Ici 0) z ↔
      IsMaxOn (reduced ρ σ (tioliSurplus P)) (Set.Ici 0) z := by
  constructor
  · intro h y (hy : 0 ≤ y)
    have := h (Set.mem_Ici.mpr hy)
    change demandObj (tS P) σ ρ y ≤ demandObj (tS P) σ ρ z at this
    change reduced ρ σ (tioliSurplus P) y ≤ reduced ρ σ (tioliSurplus P) z
    rwa [demandObj_eq_reduced_tioli hy, demandObj_eq_reduced_tioli hz] at this
  · intro h y (hy : 0 ≤ y)
    have := h (Set.mem_Ici.mpr hy)
    change reduced ρ σ (tioliSurplus P) y ≤ reduced ρ σ (tioliSurplus P) z at this
    change demandObj (tS P) σ ρ y ≤ demandObj (tS P) σ ρ z
    rwa [demandObj_eq_reduced_tioli hy, demandObj_eq_reduced_tioli hz]

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67, and Ch 10, (10.7), p. 256: the
take-it-or-leave-it money demand `z(i)` of the money core solves the reduced portfolio problem
with `tioliSurplus`. -/
theorem zD_isMaxOn_reduced {σ i : ℝ} (hi : 0 < i) :
    IsMaxOn (reduced i σ (tioliSurplus P)) (Set.Ici 0) (zD (tS P) σ i) :=
  (isMaxOn_tS_iff (zD_spec tS_demandShape hi).1).mp (zD_spec tS_demandShape hi).2

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, and Ch 10, p. 255: a `DemandShape` that is
monotone on `[0, z̄]` is a `SurplusShape`. -/
theorem surplusShape_of_demandShape {S : ℝ → ℝ} {zbar : ℝ} (h : DemandShape S zbar)
    (hm : MonotoneOn S (Set.Icc 0 zbar)) : SurplusShape S zbar where
  sat_pos := h.zbar_pos
  strictConcaveOn := h.strictConcaveOn
  monotoneOn := hm
  continuousOn := h.continuousOn
  const := h.eq_of_le

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, and Ch 10, p. 255: a `SurplusShape` with
`S(0) = 0` and the Inada condition `S(z)/z → ∞` is a `DemandShape`. -/
theorem demandShape_of_surplusShape {S : ℝ → ℝ} {zbar : ℝ} (h : SurplusShape S zbar)
    (h0 : S 0 = 0) (hi : Tendsto (fun z => S z / z) (𝓝[>] 0) atTop) : DemandShape S zbar where
  zbar_pos := h.sat_pos
  map_zero := h0
  continuousOn := h.continuousOn
  strictConcaveOn := h.strictConcaveOn
  eq_of_le := h.const
  inada := hi

/-- Nosal and Rocheteau (2011), Ch 4, p. 66: the counterexample surplus
`S(z) = √(min(z, 1)) − min(z, 1)`. -/
noncomputable def cexSurplus (z : ℝ) : ℝ := Real.sqrt (min z 1) - min z 1

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66: `cexSurplus` is a `DemandShape` with
threshold `1`. -/
theorem cex_demandShape : DemandShape cexSurplus 1 where
  zbar_pos := one_pos
  map_zero := by simp [cexSurplus]
  continuousOn := ((Real.continuous_sqrt.comp (continuous_id.min continuous_const)).sub
    (continuous_id.min continuous_const)).continuousOn
  strictConcaveOn := by
    have h : StrictConcaveOn ℝ (Set.Icc 0 1) (fun z => Real.sqrt z - z) :=
      (Real.strictConcaveOn_sqrt.subset Set.Icc_subset_Ici_self (convex_Icc 0 1)).sub_convexOn
        (convexOn_id (convex_Icc 0 1))
    refine h.congr fun z hz => ?_
    simp only [cexSurplus, min_eq_left hz.2]
  eq_of_le z hz := by simp only [cexSurplus, min_eq_right hz, min_self]
  inada := by
    have h := tendsto_atTop_add_const_right _ (-1)
      (tendsto_inv_nhdsGT_zero.comp Examples.tendsto_sqrt_nhdsGT)
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with z hz
    have hs := Real.sqrt_pos.mpr hz.1
    have hss := Real.sq_sqrt hz.1.le
    simp only [Function.comp_apply, cexSurplus, min_eq_left hz.2.le]
    rw [eq_div_iff hz.1.ne', add_mul, inv_mul_eq_div, Real.div_sqrt]
    ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: `cexSurplus` is also a `DemandSmooth`
(left derivative `1/2 − 1 = −1/2 ≤ 0` at `1`). -/
theorem cex_demandSmooth : DemandSmooth cexSurplus 1 where
  differentiableAt z hz hz1 := by
    have h : HasDerivAt (fun x => Real.sqrt x - x) (1 / (2 * Real.sqrt z) - 1) z :=
      (Real.hasDerivAt_sqrt hz.ne').sub (hasDerivAt_id z)
    refine (h.congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [Iio_mem_nhds hz1] with x hx
    simp only [cexSurplus, min_eq_left (le_of_lt (Set.mem_Iio.mp hx))]
  leftDeriv_nonpos := by
    refine ⟨1 / (2 * Real.sqrt 1) - 1, by rw [Real.sqrt_one]; norm_num, ?_⟩
    have h : HasDerivAt (fun x => Real.sqrt x - x) (1 / (2 * Real.sqrt 1) - 1) 1 :=
      (Real.hasDerivAt_sqrt one_ne_zero).sub (hasDerivAt_id 1)
    refine h.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
      simp only [cexSurplus, min_eq_left hx.le]
    · simp only [cexSurplus, min_self]

/-- Nosal and Rocheteau (2011), Ch 4, p. 66, and Ch 10, p. 255: `cexSurplus` is not a
`SurplusShape` with satiation point `1` (`S(1/4) = 1/4 > 0 = S(1)`): `DemandShape` (even with
`DemandSmooth`) does not imply `SurplusShape`. -/
theorem cex_not_surplusShape : ¬ SurplusShape cexSurplus 1 := by
  intro h
  have hm := h.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
    (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have h4 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [cexSurplus, min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1), min_self, h4,
    Real.sqrt_one] at hm
  norm_num at hm

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66, and Ch 10, p. 255: the take-it-or-leave-it
surplus is a `SurplusShape` with satiation point `c(q*)`. -/
theorem tS_surplusShape : SurplusShape (tS P) (P.c P.qstar) :=
  surplusShape_of_demandShape tS_demandShape tS_strictMonoOn.monotoneOn

/-- Nosal and Rocheteau (2011), Ch 10, (10.4)–(10.6), p. 255, with take-it-or-leave-it offers
(Ch 4, (4.12)): for `σ > 0` and nonnegative liquidity weights, a portfolio optimum exists iff
all holding costs are nonnegative. -/
theorem tioli_exists_isOptimal_iff {ι : Type*} [Fintype ι] {c g : ι → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hg : ∀ k, 0 ≤ g k) : (∃ x, IsOptimal c g σ (tS P) x) ↔ ∀ k, 0 ≤ c k :=
  exists_isOptimal_iff tS_surplusShape hσ hg

/-- Nosal and Rocheteau (2011), Ch 10, (10.4)–(10.6), p. 255, with proportional bargaining
(Ch 4, Section 4.2.3): for `θ ∈ (0, 1]`, `σ > 0` and nonnegative liquidity weights, a portfolio
optimum exists iff all holding costs are nonnegative. -/
theorem prop_exists_isOptimal_iff {ι : Type*} [Fintype ι] {c g : ι → ℝ} {θ σ : ℝ} (h0 : 0 < θ)
    (h1 : θ ≤ 1) (hσ : 0 < σ) (hg : ∀ k, 0 ≤ g k) :
    (∃ x, IsOptimal c g σ (propSb P θ) x) ↔ ∀ k, 0 ≤ c k :=
  exists_isOptimal_iff (propSb_surplusShape h0 h1) hσ hg

/-- Nosal and Rocheteau (2011), Ch 10, (10.7), p. 256, with proportional bargaining (Ch 4,
Section 4.2.3): with a positive best ratio all optimal portfolios have the same liquid
wealth. -/
theorem prop_aggregate_eq {ι : Type*} [Fintype ι] {c g x y : ι → ℝ} {θ ρ σ : ℝ} (h0 : 0 < θ)
    (h1 : θ ≤ 1) (hσ : 0 < σ) (hρ : IsBestRatio c g ρ) (hρ0 : 0 < ρ) (hg : ∀ k, 0 ≤ g k)
    (hx : IsOptimal c g σ (propSb P θ) x) (hy : IsOptimal c g σ (propSb P θ) y) :
    aggregate g x = aggregate g y :=
  hx.aggregate_eq (propSb_surplusShape h0 h1) hσ hρ hρ0 hg hy

end NosalRocheteau.MoneyInEquilibrium.PortfolioLink

set_option linter.style.longLine false
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.mk
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.q
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.d
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.q_nonneg
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.d_le
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.seller_ir
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.buyer_ir
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.Sb
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.d_nonneg
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.Sb_nonneg
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.Sb_le_surplus
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.Sb_le_surplus_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.d_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.q_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.Sb_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.surplus_eq_add
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.SatiatesAt
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.QMonotone
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.TermsContinuous
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.Sb_eq_of_satiates
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.TradingProtocol.Sb_continuousOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandShape
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandShape.mk
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandShape.zbar_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandShape.map_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandShape.continuousOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandShape.strictConcaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandShape.eq_of_le
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandShape.inada
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandSmooth
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandSmooth.mk
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandSmooth.differentiableAt
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandSmooth.leftDeriv_nonpos
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandShape.eq_min
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandShape.concaveOn_Ici
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandShape.continuousOn_Ici
#print axioms NosalRocheteau.MoneyInEquilibrium.Protocol.DemandShape.deriv_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tq
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.zbar_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tq_eq_min
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tq_nonneg
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tq_le_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tq_of_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tq_of_le
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.c_tq_le
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.c_le_u_of_le_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tioli
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tS
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.g
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tS_eq_surplus
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.g_c
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tS_eq_g
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.g_le
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tS_of_le
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tioli_satiates
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tioli_qMonotone
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tq_continuousOn
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tioli_termsContinuous
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tS_strictConcaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tS_strictMonoOn
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tS_demandShape
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tS_concaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.hasDerivAt_tS
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.hasDerivAt_g_zbar
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tS_demandSmooth
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.Feasible
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tioli_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.tioli_unique
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.OfferSet
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.offer
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.offer_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.offer_unique
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.inner_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt.Vb_tioli
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.demandObj
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.not_exists_isMaxOn_of_neg
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.le_zbar_value
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.isMaxOn_zero_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.demandObj_lt_of_gt
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.demandObj_strictConcaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.exists_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.le_zbar_of_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.pos_of_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.lt_zbar_of_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.isMaxOn_unique
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.existsUnique_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.foc_of_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.isMaxOn_of_hasDerivAt
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.le_of_isMaxOn_of_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.zD
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.zD_spec
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.zD_mem
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.zD_foc
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.zD_eq_of_hasDerivAt
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.zD_strictAntiOn
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.iD
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.iD_zD
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.zD_iD
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.iD_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.tendsto_zD
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.deriv_strictAntiOn
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.zD_strictMonoOn_sigma
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.ratio
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.qD
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.iq
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.ratio_strictAntiOn
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.ratio_le_one
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.one_lt_ratio
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.iD_tS
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.qD_mem
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.ratio_qD
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.eq_qD_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.qD_strictAntiOn
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.qD_strictMonoOn_sigma
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.tendsto_qD
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.iq_qD
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.qD_iq
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.tioli_not_exists_of_neg
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.tioli_isMaxOn_zero_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.tioli_isMaxOn_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.MoneyDemand.sqrtLinear_qD
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.cm_linear
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.buyerObj
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.cm_objective_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.buyerObj_eq_demandObj
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.rate_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.buyerArgmax
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.mem_buyerArgmax_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.buyerArgmax_of_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.buyerArgmax_of_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.buyerArgmax_of_gt
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.foc_eq_414
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.sellerObj
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.sellerArgmax
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.Vs_tioli
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.sellerArgmax_of_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.sellerArgmax_of_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.sellerArgmax_of_gt
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.aggDemand
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.aggDemand_of_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.aggDemand_of_gt
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.aggDemand_of_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.MarketClears
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.Gamma
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.Gamma_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.le_Gamma
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.Gamma_of_le
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.Gamma_of_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.marketClears_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.IsEquilibrium
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.isEquilibrium_iff_marketClears
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.IsEquilibrium.eq_zero_or_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.Equilibrium.feasibility_bound
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.qss
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.phiss
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.ratio_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.tendsto_ratio_atTop
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.qss_mem
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.ratio_qss
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.existsUnique_qss
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.qss_strictMonoOn_sigma
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.qss_strictAntiOn_r
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.tendsto_qss
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.phiss_mul
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.phiss_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.phiss_neutral
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.inv_phiss
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.isSteady_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.isEquilibrium_const_phiss
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.isEquilibrium_const_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.feasibility_hyps_phiss
#print axioms NosalRocheteau.MoneyInEquilibrium.SteadyState.sqrtLinear_qss
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.IsPath
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.path_strictAnti_of_below
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.path_tendsto_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.exists_path
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.path_unbounded_of_above
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.isPath_const_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.le_of_monotoneOn
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.le_xss_of_bounded
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.q_deriv_u_le
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.c_le_q_deriv_c
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.c_mul_ratio_le
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.Gamma_nonneg
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.Gamma_le
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.tendsto_Gamma_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.lt_Gamma_self
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.Gamma_lt_self
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.C2Prefs
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.C2Prefs.mk
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.C2Prefs.u2
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.C2Prefs.c2
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.C2Prefs.hasDerivAt_deriv_u
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.C2Prefs.hasDerivAt_deriv_c
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.C2Prefs.u2_neg
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.C2Prefs.c2_nonneg
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.C2Prefs.continuousOn_ratio
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.Gamma_continuousOn
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.hasDerivAt_Gamma_phiss
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.slope_phiss_lt_one
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.sqrtLinear_deriv_u
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.sqrtLinear_deriv_c
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.sqrtLinear_C2
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.tioli_exists_equilibrium
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.tioli_tendsto_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.tioli_unbounded
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.eq419
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.rpow_identity
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.eq419_lt_self_of_nonpos
#print axioms NosalRocheteau.MoneyInEquilibrium.PhaseLine.eq419_fixed
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.prefs
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.prefs_c
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.prefs_cinv
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.prefs_deriv_u
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.prefs_deriv_c
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.prefs_ratio
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.prefs_smooth
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.prefs_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.prefs_C2
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.Gamma_eq_eq419
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.isEquilibrium_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.branch
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.branch_strictMonoOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.branch_inv
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.eq419_eq_branch
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.eq419_strictMonoOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.Gamma_monotoneOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.eq419_strictConcaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.eq419_not_concaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.phiss_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.exists_equilibrium
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.tendsto_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.price_level_strictMono
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.eq_phiss_of_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.unbounded
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.unique_nonvanishing
#print axioms NosalRocheteau.MoneyInEquilibrium.Example419.existsUnique_nonvanishing
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.eq420
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.phaseLine
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.hasDerivAt_u
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.u_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.u_strictMonoOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.u_strictConcaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.deriv_u_eq_one_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.not_inada
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.not_dmPrefs
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.eq420_eq_phaseLine
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.phiss
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.phiss_pos_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.phiss_mul
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.rpow_one_div_rpow
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.rpow_one_div_lt_one
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.le_rpow_one_div
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.phiss_mul_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.eq420_phiss
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.eq_phiss_of_fixed
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.slopeSS
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.hasStrictDerivAt_phiss
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.slope_lt_one
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.slope_neg_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.one_lt_abs_slope_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.abs_slope_lt_one_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.tendsto_slope
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.eventually_slope_lt_neg_one
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.eventually_abs_slope_lt_one
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.not_monotoneOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.slopeSS_strictAntiOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.fig47_phiss_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.fig47_a15
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.fig47_a22
#print axioms NosalRocheteau.MoneyInEquilibrium.Example420.fig47_a4
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.eventually_taylor
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.eventually_abs_le
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.exists_path_tendsto
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.exists_leave
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.eventually_sign_flip
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.ne_xss_of_ne
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.oscillates
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.linear_path_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.printed_linear_solution_false
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.eq420_stable
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.eq420_unstable
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.fig47_a4_stable
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.fig47_a22_unstable
#print axioms NosalRocheteau.MoneyInEquilibrium.LocalStability.fig47_a15_unstable
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.IsTwoCycle
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.alternating
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.isPath_alternating
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.phiL
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.phiH
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.phiL_mul_add
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.phiH_div_phiL
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.eq420_twoCycle
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.eq_of_twoCycle
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.qL_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.qH_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.sqrt_bounds
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.fig47_phiL
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.fig47_phiL_bounds
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.fig47_phiH_bounds
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.fig47_phiH_ne
#print axioms NosalRocheteau.MoneyInEquilibrium.Cycles.fig47_twoCycle
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.IsSunspotEq
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.isSunspotEq_iff_marketClears
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.isSunspotEq_const
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.isSunspotEq_one_one_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.residual
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.residual_eq_zero_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.residual_hasStrictFDerivAt
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.sunspot_persistence
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.improper_of_sum_ne
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.persistence_fails_without_regularity
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.hasStrictDerivAt_nonlinear
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.hasStrictDerivAt_linear
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.hasStrictDerivAt_phiH
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.hasStrictDerivAt_phiL
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.eq420_regular
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.eq420_sunspot_persistence
#print axioms NosalRocheteau.MoneyInEquilibrium.Sunspots.fig47_sunspot_persistence
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.bargainingSet
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.ParetoFeasible
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.frontierB
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.frontierB_of_sat
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.frontierB_of_unsat
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.frontierB_eq_tS
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.pareto_le
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.pareto_sat
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.pareto_unsat
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.not_paretoFeasible
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.frontierB_isGreatest
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.frontier_eq_425
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.frontierB_add_of_sat
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.frontierB_strictConcaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.frontierB_concaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.frontierB_strictAntiOn
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.bargainingSet_mono
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.bargainingSet_ssubset
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.surplus_lt_of_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.BargainingSet.frontier_mem
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.mk
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.sat_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.strictConcaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.monotoneOn
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.continuousOn
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.const
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.eq_min
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.min_mem_Icc
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.monotoneOn_Ici
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.le_sat
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.strictMonoOn
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.concaveOn_Ici
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.continuousOn_Ici
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.SurplusShape.of_comp_min
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.reduced
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.isMaxOn_reduced_iff_supergradient
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.mul_rightDeriv_le_of_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.le_mul_leftDeriv_of_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.isMaxOn_reduced_of_oneSided
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.isMaxOn_reduced_iff_oneSided
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.isMaxOn_reduced_zero_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.isMaxOn_reduced_iff_deriv
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.exists_isMaxOn_reduced
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.le_sat_of_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.isMaxOn_reduced_unique
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.existsUnique_isMaxOn_reduced
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.isMaxOn_reduced_zero_cost_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.not_isMaxOn_reduced_of_neg
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.le_of_isMaxOn_of_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.antitoneOn_of_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.le_of_isMaxOn_of_sigma_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.lt_sat_of_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus.isMaxOn_reduced_sat_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse.invQ
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse.invQ_exists_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse.invQ_fa_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse.invQ_mem
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse.f_invQ
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse.f_invQ_of_mem
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse.invQ_f
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse.invQ_of_le
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse.invQ_monotone
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse.invQ_strictMonoOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse.invQ_continuous
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.zP
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qP
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propSb
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.zP_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.zP_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.u_sub_zP
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.zP_strictMonoOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.zP_continuousOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.c_le_zP_le_u
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.zP_qstar_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.zP_strictMonoOn_Icc
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.zP_continuousOn_Icc
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qP_mem
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.zP_qP
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.zP_qP_of_le
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qP_of_le
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qP_zP
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qP_monotone
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qP_continuous
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qP_strictMonoOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.PropFeasible
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_problem_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_unique
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_binds_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_Sb
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_satiates
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_qMonotone_termsContinuous
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propSb_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propSb_strictMonoOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propSb_of_le
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propSb_strictConcaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propSb_surplusShape
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propSb_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propSb_le
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.not_demandShape
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qP_one
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propSb_one
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propSb_one_demandShape
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propObj
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propObj_eq_431
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propObj_eq_442
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.wedge_pos_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propObj_isMaxOn_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qProp
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qProp_mem
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.ratio_qProp
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propObj_strictConcaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.hasDerivAt_propObj
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propObj_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.propObj_isMaxOn_unique
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_foc_443
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_foc_432
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qProp_strictMonoOn_theta
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.tendsto_qProp
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qProp_sqrtLinear
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.qProp_sqrtLinear_half
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.demandObj_eq_propObj
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.demandObj_eq_reduced
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_existsUnique_demand
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_isMaxOn_demand_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_isMaxOn_demand_zero_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Proportional.prop_binds_iff_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.Theta
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.zN
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.u_sub_zN
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.zN_sub_c
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.zN_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.Theta_theta_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.zN_theta_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.Theta_den_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.Theta_eq_ratio
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.ratio_den_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.Theta_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.zN_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.zN_eq_428
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.Theta_mem
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.Theta_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.Theta_lt_one
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.Theta_theta_one
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.zN_theta_one
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.Theta_antitoneOn
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.Theta_strictAntiOn
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.theta_le_Theta
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.c_le_zN_le_u
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.zN_strictMonoOn
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.Theta_continuousAt
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.zN_continuousOn
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.dTheta
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.hasDerivAt_Theta
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.dTheta_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.dTheta_nonpos
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.dTheta_neg
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.dzN
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.hasDerivAt_zN
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.dzN_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.dzN_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.deriv_u_lt_dzN_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.hasDerivAt_nashSurplus_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.locally_decreasing_of_hasDerivAt_neg
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.nashSurplus_locally_decreasing
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.nashSurplus_strictAntiOn
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.qN
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.nashSb
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.qN_mem
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.zN_qN
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.qN_of_le
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.qN_zN
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.qN_monotone_continuous
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.qN_strictMonoOn
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.nash
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.nash_Sb
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.nashSb_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.nash_satiates
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.nash_qMonotone_termsContinuous
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.qN_one
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.nashSb_one
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.NashFeasible
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.logNash
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.nashProduct_eq_exp
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.foc_428
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.logNash_le
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.logNash_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.nash_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.NashLiquidity.nash_binds
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.nashObj
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.nashObj_exists
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.demandObj_eq_nashObj
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.nashSb_of_le
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.demandObj_le_min
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.exists_isMaxOn_demand
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.isMaxOn_demand_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.hasDerivAt_nashObj
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.foc_432
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.dzN_one
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.foc_one_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.isMaxOn_one_eq_qss
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.exists_nashObj_gt
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.isMaxOn_lt_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.demand_lt_zbar
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.le_of_isMaxOn_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.nash_bounded_away
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.nashSb_not_monotone
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.nashSb_not_concaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.nashSb_not_surplusShape
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.nashObj_theta_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.theta_zero_isMaxOn_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.theta_zero_r_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.sqrtLinear_Theta_half
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.sqrtLinear_zN_half
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.sqrtLinear_nonmonotone
#print axioms NosalRocheteau.MoneyInEquilibrium.NashDemand.sqrtLinear_isMaxOn_lt_one
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.supplyObj
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.buyerObjW
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.IsWalrasEq
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.phiW
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.isMaxOn_of_hasDerivAt_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.supplyObj_concaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.buyerObjW_concaveOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.supply_isMaxOn_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.buyer_isMaxOn_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.buyer_pos_of_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.ratio_of_isWalrasEq
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.isWalrasEq_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.exists_isWalrasEq
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.phiW_mul
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.phiss_le_phiW
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.phiss_lt_phiW
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.phiW_eq_phiss_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.phiW_eq_phiss_of_linear
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.sqrtLinear_phiW
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.sqrtLinear_isWalrasEq
#print axioms NosalRocheteau.MoneyInEquilibrium.Walrasian.powerPrefs_phiss_lt_phiW
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.postBuyer
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.postSeller
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.PostFeasible
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.IsPostingSol
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.ubarObj
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.Ubar
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.zPost
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.IsPostingEq
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.min_of_le_one
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.min_of_one_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.postBuyer_c_one
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.demandObj_c
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.ubarObj_lt_qstar
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.ubarObj_isMaxOn_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.ubarObj_le_Ubar
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.eq_qss_of_Ubar_le
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.Ubar_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.Ubar_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.zPost_sub_c
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.postBuyer_zPost
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.postBuyer_le
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.u_sub_pos_of_feasible
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.postSeller_neg_of_gt
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.postSeller_nonpos_of_le
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.isPostingSol_Ubar_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.postSeller_eq_451
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.postSeller_le
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.isPostingSol_iff_of_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.postSeller_zPost_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.zPost_Ubar_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.zPost_mem
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.IsPostingEq.U_le_Ubar
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.IsPostingEq.of_lt_Ubar
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.IsPostingEq.of_eq_Ubar
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.IsPostingEq.of_one_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.IsPostingEq.of_lt_one
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.IsPostingEq.of_eq_one
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.isPostingEq_of_one_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.isPostingEq_of_lt_one
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.isPostingEq_of_eq_one
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.setOf_U_eq_one
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.setOf_zPost_eq_one
#print axioms NosalRocheteau.MoneyInEquilibrium.CompetitivePosting.sqrtLinear_Ubar
#print axioms NosalRocheteau.MoneyInEquilibrium.LargeHousehold.householdObj
#print axioms NosalRocheteau.MoneyInEquilibrium.LargeHousehold.IsShiEq
#print axioms NosalRocheteau.MoneyInEquilibrium.LargeHousehold.hasDerivAt_householdObj_d
#print axioms NosalRocheteau.MoneyInEquilibrium.LargeHousehold.foc_d_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.LargeHousehold.hasDerivAt_householdObj_m
#print axioms NosalRocheteau.MoneyInEquilibrium.LargeHousehold.ratio_of_isShiEq
#print axioms NosalRocheteau.MoneyInEquilibrium.LargeHousehold.isShiEq_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.LargeHousehold.isShiEq_qss
#print axioms NosalRocheteau.MoneyInEquilibrium.LargeHousehold.lt_qstar_of_isShiEq
#print axioms NosalRocheteau.MoneyInEquilibrium.LargeHousehold.sqrtLinear_isShiEq
#print axioms NosalRocheteau.MoneyInEquilibrium.LargeHousehold.powerPrefs_exists_isShiEq
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.aggregate
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.objective
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsOptimal
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsOptimalBelow
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsBestRatio
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.HoldsOnlyBest
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.bestRatio
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.bestRatio_le
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.exists_ratio_eq_bestRatio
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.isBestRatio_bestRatio
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsBestRatio.unique
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.isBestRatio_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsBestRatio.nonneg_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsBestRatio.pos_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.aggregate_nonneg
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.mul_aggregate_le_cost
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.objective_le_reduced
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.objective_eq_reduced_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.holding
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.sum_mul_holding
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.objective_single
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.isOptimal_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsOptimal.holdsOnlyBest
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsOptimal.isMaxOn_aggregate
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsOptimal.ratio_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsOptimal.liquid_of_held
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsOptimal.cost_mul_le
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsOptimal.ratio_tie
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsOptimal.cost_illiquid
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsOptimalBelow.cost_mul_le
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsOptimal.of_aggregate_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.isOptimal_split
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.not_isOptimal_of_neg_cost
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.isOptimal_iff_of_illiquid
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.exists_isOptimal_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.IsOptimal.aggregate_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.isOptimal_iff_of_bestRatio_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLemma.aggregate_le_of_bestRatio_lt
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.returnCost
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.returnCost_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.returnCost_one
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.returnCost_lt_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.returnCost_eq_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.returnCost_nonneg_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.coexist_returns_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.return_le_of_held
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.exists_isOptimal_returns_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.moneyCapital_coexist
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.moneyCapital_money_zero
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.exchangeRate_price_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.exchangeRate_indeterminate
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.twoCurrency_total_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.bond_rate_nonpos
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.money_zero_of_bond_rate_pos
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.illiquidBond_rate
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.bonds_isOptimal
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.bonds_isOptimal_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.assetPricing_tie
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.assetPrice_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.rate_gt_of_held
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.assetReturn_eq
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.assetReturn_ratio_gt_one
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.isOptimal_of_supplies
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.currencyCost
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.interestOnCurrency_exists_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.interestOnCurrency_sat_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.tioliSurplus
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.tioliSurplus_shape
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.tioliSurplus_hasDerivWithinAt_sat
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.sqrtSurplus_of_le
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.sqrtSurplus_of_ge
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.sqrt_isMaxOn
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.sqrt_isMaxOn_quarter
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.twoAsset_isOptimal_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.threeAsset_isOptimal_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.threeAsset_indeterminate
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.moneyCapital_coexist_instance
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.moneyCapital_capital_instance
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.exchangeRate_instance
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.illiquidBond_instance
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.liquidBond_instance
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.lucasTree_instance
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.lucasTree_price
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioExamples.interestOnCurrency_instance
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.tS_eq_tioliSurplus
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.demandObj_eq_reduced_tioli
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.isMaxOn_tS_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.zD_isMaxOn_reduced
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.surplusShape_of_demandShape
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.demandShape_of_surplusShape
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.cexSurplus
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.cex_demandShape
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.cex_demandSmooth
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.cex_not_surplusShape
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.tS_surplusShape
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.tioli_exists_isOptimal_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.prop_exists_isOptimal_iff
#print axioms NosalRocheteau.MoneyInEquilibrium.PortfolioLink.prop_aggregate_eq
