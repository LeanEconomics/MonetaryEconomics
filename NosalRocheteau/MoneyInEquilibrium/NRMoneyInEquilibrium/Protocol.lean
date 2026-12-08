/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Prefs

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
