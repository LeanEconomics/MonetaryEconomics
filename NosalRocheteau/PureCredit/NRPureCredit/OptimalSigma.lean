/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRPureCredit.Reputation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRight

/-!
# Welfare with reputation and the optimal matching friction

Nosal and Rocheteau (2011), Chapter 2, Section 2.4 "Credit with Reputation", pp. 43–44.

Steady-state welfare is the measure of matches `ē(σ)` (2.30) times the match surplus; its
maximum over `A^R` (2.46) is `W*(σ) = ē(σ)·(u − c)(min(q*, q̂(β(1 − λ)(1 − σ))))`, where `q̂(k)`
is the core root of `c = k u` (`q̂(0) = 0`). We prove that this is the maximum (`isGreatest_Wstar`),
that `W*(0) = W*(1) = 0` and `W* > 0` on `(0, 1)`, so `W*` is not monotone (p. 44), that `W*` is
continuous on `[0, 1]` and attains its maximum there, and the planner's result of p. 44: every
maximiser `σ°` of `W*` on `[0, 1]` satisfies `σ° > σ*`, the repayment constraint binds and
`q(σ°) < q*` (`optimal_sigma_binds`).

The book's argument ("a first-order effect on the number of matches, but only a second-order
effect on match surplus") needs differentiability of `u` and `c` at `q*`; we assume the core
mixin `NosalRocheteau.Environment.Prefs.DMPrefs.Smooth`, which `u = 2√q`, `c = q` satisfies. The
proof parametrises by the quantity: for `q < q*` near `q*`, the `σ` at which the constraint binds
at `q` gives welfare `φ(q) = ē(1 − g(q)/(β(1 − λ)))·(u − c)(q)`, `g = c/u`, and `φ'(q*) < 0`
because `(u − c)'(q*) = 0` while `g'(q*) > 0` and `ē' > 0`.

Printed error (p. 44): `σ*`, defined by `c(q*) = β(1 − λ)(1 − σ*)u(q*)`, lies in `[0, 1)` only if
`c(q*) ≤ β(1 − λ)u(q*)`. Otherwise `σ* < 0` and the constraint binds for every `σ ∈ [0, 1]`
(`binds_everywhere_of_lt`), a case the book omits; `printed_sigmaStar_not_mem` is an instance.
-/

namespace NosalRocheteau.PureCredit.OptimalSigma

open Filter Topology
open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Allocations
open NosalRocheteau.Environment.Examples NosalRocheteau.PureCredit.Partnership
open NosalRocheteau.PureCredit.Reputation

/-- Nosal and Rocheteau (2011), p. 42 (`A^R = {(0, 0)}` when `σ = 1`): `q̂(k) = 0` for `k ≤ 0`,
since `c = k u` has no positive root. -/
theorem qhat_of_nonpos (P : DMPrefs) {k : ℝ} (hk : k ≤ 0) : P.qhat k = 0 := by
  unfold DMPrefs.qhat
  split_ifs with h
  · exfalso
    obtain ⟨q, hq, e⟩ := h
    have h1 := P.c_pos hq
    have h2 : k * P.u q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (P.u_nonneg hq.le)
    linarith
  · rfl

/-- Nosal and Rocheteau (2011), p. 43: `q̂(k) ≥ 0` for every `k`. -/
theorem qhat_nonneg (P : DMPrefs) (k : ℝ) : 0 ≤ P.qhat k := by
  unfold DMPrefs.qhat
  split_ifs with h
  · exact h.choose_spec.1.le
  · exact le_rfl

/-- Nosal and Rocheteau (2011), p. 43: `q̂(k) < q̄` for `k ∈ (0, 1)`. -/
theorem qhat_lt_qbar (P : DMPrefs) {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : P.qhat k < P.qbar := by
  have h := (P.qhat_strictMono hk0 hk1 ⟨P.qbar, P.qbar_pos, by rw [one_mul, P.c_qbar]⟩).2
  rwa [P.qhat_one] at h

/-- Nosal and Rocheteau (2011), p. 44: every `q ∈ (0, q̄)` is `q̂(k)` for `k = c(q)/u(q) ∈ (0, 1)`
(the constraint binds at `q` for that `k`). -/
theorem qhat_c_div_u (P : DMPrefs) {q : ℝ} (hq : 0 < q) (hqb : q < P.qbar) :
    0 < P.c q / P.u q ∧ P.c q / P.u q < 1 ∧ P.qhat (P.c q / P.u q) = q := by
  have hu := P.u_pos hq
  refine ⟨div_pos (P.c_pos hq) hu, (div_lt_one hu).mpr ((P.c_lt_u_iff hq).mpr hqb), ?_⟩
  exact (P.eq_qhat hq ((P.c_eq_mul_u_iff hq).mpr rfl)).symm

/-- Nosal and Rocheteau (2011), p. 43: `q̂` is continuous at every `k ∈ (0, 1)` (inverse of the
continuous strictly increasing `c/u`). -/
theorem qhat_continuousAt_pos (P : DMPrefs) {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ContinuousAt P.qhat k := by
  have hmono : StrictMonoOn P.qhat (Set.Ioo 0 1) := by
    intro a ha b hb hab
    exact (P.qhat_strictMono ha.1 hab (P.exists_root_of_le_one hb.1 hb.2.le)).2
  refine hmono.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hk0 hk1) ?_
  have hpos := (P.qhat_spec (P.exists_root_of_le_one hk0 hk1.le)).1
  refine Filter.mem_of_superset (Ioo_mem_nhds hpos (qhat_lt_qbar P hk0 hk1)) ?_
  intro q hq
  obtain ⟨h0, h1, he⟩ := qhat_c_div_u P hq.1 hq.2
  exact ⟨_, ⟨h0, h1⟩, he⟩

/-- Nosal and Rocheteau (2011), p. 44 (`q → 0` as `σ → 1`): `q̂` is continuous at `k = 0`. -/
theorem qhat_continuousAt_zero (P : DMPrefs) : ContinuousAt P.qhat 0 := by
  refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
  · exact (continuousWithinAt_const (b := (0 : ℝ))).congr (fun x hx => qhat_of_nonpos P hx)
      (qhat_of_nonpos P le_rfl)
  · have hmono : MonotoneOn P.qhat (Set.Ico 0 1) := by
      intro a ha b hb hab
      rcases ha.1.lt_or_eq with ha0 | ha0
      · rcases hab.lt_or_eq with h | h
        · exact (P.qhat_strictMono ha0 h (P.exists_root_of_le_one (ha0.trans h) hb.2.le)).2.le
        · rw [h]
      · rw [← ha0, qhat_of_nonpos P le_rfl]
        exact qhat_nonneg P b
    refine continuousWithinAt_right_of_monotoneOn_of_exists_between hmono
      (Ico_mem_nhdsGE zero_lt_one) (fun b hb => ?_)
    rw [qhat_of_nonpos P le_rfl] at hb ⊢
    set q := min b P.qbar / 2 with hqdef
    have hm : 0 < min b P.qbar := lt_min hb P.qbar_pos
    have hq0 : 0 < q := by positivity
    have hqb : q < P.qbar := by
      have := min_le_right b P.qbar
      linarith
    have hqb' : q < b := by
      have := min_le_left b P.qbar
      linarith
    obtain ⟨h0, h1, he⟩ := qhat_c_div_u P hq0 hqb
    exact ⟨_, ⟨h0.le, h1⟩, by rw [he]; exact ⟨hq0, hqb'⟩⟩

/-- Nosal and Rocheteau (2011), p. 43: the welfare-maximising quantity in `A^R`,
`q(σ) = min(q*, q̂(β(1 − λ)(1 − σ)))`. -/
noncomputable def qR (P : DMPrefs) (β σ l : ℝ) : ℝ := min P.qstar (P.qhat (kR β σ l))

/-- Nosal and Rocheteau (2011), p. 43: maximum steady-state welfare over `A^R`,
`W*(σ) = ē(σ)·[u(q(σ)) − c(q(σ))]`. -/
noncomputable def Wstar (P : DMPrefs) (β σ l : ℝ) : ℝ := ebar σ l * P.surplus (qR P β σ l)

/-- Nosal and Rocheteau (2011), p. 43: `q(σ) ≥ 0`. -/
theorem qR_nonneg (P : DMPrefs) (β σ l : ℝ) : 0 ≤ qR P β σ l :=
  le_min P.qstar_pos.le (qhat_nonneg P _)

/-- Nosal and Rocheteau (2011), p. 43: on `[0, b]` the surplus is maximised at `min(q*, b)`. -/
theorem surplus_le_surplus_min (P : DMPrefs) {q b : ℝ} (hq : 0 ≤ q) (hqb : q ≤ b) :
    P.surplus q ≤ P.surplus (min P.qstar b) := by
  rcases le_total P.qstar b with h | h
  · rw [min_eq_left h]
    exact P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
  · rw [min_eq_right h]
    exact P.surplus_strictMonoOn.monotoneOn ⟨hq, hqb.trans h⟩ ⟨hq.trans hqb, h⟩ hqb

/-- Nosal and Rocheteau (2011), p. 43: `W*(σ)` is the maximum of `ē(σ)[u(q) − c(q)]` over
`(q, y) ∈ A^R` (`β ∈ (0, 1)`, `λ ∈ (0, 1)`, `σ ∈ [0, 1]`). -/
theorem isGreatest_Wstar (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {w | ∃ x ∈ AR P β σ l, w = ebar σ l * (P.u x.1 - P.c x.1)} (Wstar P β σ l) := by
  have he := ebar_nonneg hσ.1 hl0 hl1.le
  rcases hσ.2.lt_or_eq with hσ1 | hσ1
  · have hk := (kR_pos_iff h0 hσ.2 hl1.le).mpr ⟨hl1, hσ1⟩
    have hk1 := kR_lt_one h1 hσ.1 hσ.2 hl0.le hl1.le
    have hroot := P.exists_root_of_le_one hk hk1.le
    have hset := P.setOf_c_le_mul_u hroot
    refine ⟨⟨(qR P β σ l, P.c (qR P β σ l)), ⟨qR_nonneg P β σ l, le_rfl, ?_⟩, rfl⟩, ?_⟩
    · have hmem : qR P β σ l ∈ {q | 0 ≤ q ∧ P.c q ≤ kR β σ l * P.u q} := by
        rw [hset]
        exact ⟨qR_nonneg P β σ l, min_le_right _ _⟩
      exact hmem.2
    · rintro w ⟨⟨q, y⟩, ⟨hq, hc, hu⟩, rfl⟩
      have hmem : q ∈ {q | 0 ≤ q ∧ P.c q ≤ kR β σ l * P.u q} := ⟨hq, hc.trans hu⟩
      rw [hset] at hmem
      exact mul_le_mul_of_nonneg_left (surplus_le_surplus_min P hq hmem.2) he
  · subst hσ1
    have hAR := AR_eq_singleton P (β := β) (l := l) (σ := 1) (Or.inr rfl)
    have hq0 : qR P β 1 l = 0 := by
      unfold qR
      rw [qhat_of_nonpos P (by simp [kR]), min_eq_right P.qstar_pos.le]
    refine ⟨⟨(0, 0), by rw [hAR]; rfl, ?_⟩, ?_⟩
    · simp [Wstar, hq0, DMPrefs.surplus]
    · rintro w ⟨x, hx, rfl⟩
      rw [hAR, Set.mem_singleton_iff] at hx
      simp [Wstar, hq0, DMPrefs.surplus, hx]

/-- Nosal and Rocheteau (2011), p. 43: `W*(σ)` is the supremum of steady-state welfare over
`A^R`. -/
theorem Wstar_eq_sSup (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    sSup {w | ∃ x ∈ AR P β σ l, w = ebar σ l * (P.u x.1 - P.c x.1)} = Wstar P β σ l :=
  (isGreatest_Wstar P h0 h1 hl0 hl1 hσ).csSup_eq

/-- Nosal and Rocheteau (2011), p. 44: `W*(0) = 0` (no matches). -/
theorem Wstar_zero (P : DMPrefs) (β l : ℝ) : Wstar P β 0 l = 0 := by
  simp [Wstar, ebar_zero]

/-- Nosal and Rocheteau (2011), p. 44: `W*(1) = 0` (`A^R = {(0, 0)}`). -/
theorem Wstar_one (P : DMPrefs) (β l : ℝ) : Wstar P β 1 l = 0 := by
  have hq0 : qR P β 1 l = 0 := by
    unfold qR
    rw [qhat_of_nonpos P (by simp [kR]), min_eq_right P.qstar_pos.le]
  simp [Wstar, hq0, P.surplus_zero]

/-- Nosal and Rocheteau (2011), p. 44: `W*(σ) > 0` for `σ ∈ (0, 1)` (`β ∈ (0, 1)`,
`λ ∈ (0, 1)`). -/
theorem Wstar_pos (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) : 0 < Wstar P β σ l := by
  have hk := (kR_pos_iff h0 hσ1.le hl1.le).mpr ⟨hl1, hσ1⟩
  have hk1 := kR_lt_one h1 hσ0.le hσ1.le hl0.le hl1.le
  have hq := (P.qhat_spec (P.exists_root_of_le_one hk hk1.le)).1
  have hqR : 0 < qR P β σ l := lt_min P.qstar_pos hq
  have hqb : qR P β σ l < P.qbar := (min_le_left _ _).trans_lt P.qstar_lt_qbar
  exact mul_pos (ebar_pos hσ0 hl0 hl1.le) (P.surplus_pos hqR hqb)

/-- Nosal and Rocheteau (2011), p. 44: `W*` is not monotone nondecreasing on `[0, 1]`. -/
theorem Wstar_not_monotoneOn (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) : ¬ MonotoneOn (fun σ => Wstar P β σ l) (Set.Icc 0 1) := by
  intro h
  have := h ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num : (1 / 2 : ℝ) ≤ 1)
  simp only [Wstar_one] at this
  linarith [Wstar_pos P h0 h1 hl0 hl1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]

/-- Nosal and Rocheteau (2011), p. 44: `W*` is not monotone nonincreasing on `[0, 1]`. -/
theorem Wstar_not_antitoneOn (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) : ¬ AntitoneOn (fun σ => Wstar P β σ l) (Set.Icc 0 1) := by
  intro h
  have := h ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simp only [Wstar_zero] at this
  linarith [Wstar_pos P h0 h1 hl0 hl1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]

/-- Nosal and Rocheteau (2011), p. 44: `W*` is continuous on `[0, 1]` (`β ∈ (0, 1)`,
`λ ∈ (0, 1)`). -/
theorem Wstar_continuousOn (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) : ContinuousOn (fun σ => Wstar P β σ l) (Set.Icc 0 1) := by
  intro σ hσ
  have hkc : ContinuousAt (fun s => kR β s l) σ := by
    unfold kR
    fun_prop
  have hqhat : ContinuousAt (fun s => P.qhat (kR β s l)) σ := by
    have hk0 := kR_nonneg h0.le hσ.2 hl1.le
    have hk1 := kR_lt_one h1 hσ.1 hσ.2 hl0.le hl1.le
    rcases hk0.lt_or_eq with hk | hk
    · exact ContinuousAt.comp (g := P.qhat) (f := fun s => kR β s l)
        (qhat_continuousAt_pos P hk hk1) hkc
    · have := qhat_continuousAt_zero P
      rw [hk] at this
      exact ContinuousAt.comp (g := P.qhat) (f := fun s => kR β s l) this hkc
  have hqRat : ContinuousAt (fun s => qR P β s l) σ := continuousAt_const.min hqhat
  have hqR : ContinuousWithinAt (fun s => qR P β s l) (Set.Icc 0 1) σ :=
    hqRat.continuousWithinAt
  have hS : ContinuousWithinAt (fun s => P.surplus (qR P β s l)) (Set.Icc 0 1) σ :=
    ContinuousWithinAt.comp (g := P.surplus) (f := fun s => qR P β s l)
      (P.surplus_continuousOn _ (qR_nonneg P β σ l)) hqR
      (fun s _ => Set.mem_Ici.mpr (qR_nonneg P β s l))
  exact (ebar_continuousOn hl0 hl1.le σ hσ).mul hS

/-- Nosal and Rocheteau (2011), p. 44: a welfare-maximising `σ° ∈ [0, 1]` exists. -/
theorem exists_isMaxOn_Wstar (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) : ∃ σ ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (fun σ => Wstar P β σ l) (Set.Icc 0 1) σ :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (Wstar_continuousOn P h0 h1 hl0 hl1)

/-- Nosal and Rocheteau (2011), p. 44: `σ*`, the solution of
`c(q*) = β(1 − λ)(1 − σ*)u(q*)`, i.e. `σ* = 1 − [c(q*)/u(q*)]/[β(1 − λ)]`. -/
noncomputable def sigmaStar (P : DMPrefs) (β l : ℝ) : ℝ :=
  1 - P.c P.qstar / P.u P.qstar / (β * (1 - l))

/-- Nosal and Rocheteau (2011), p. 44: `σ*` solves `c(q*) = β(1 − λ)(1 − σ*)u(q*)`, uniquely
(`β > 0`, `λ < 1`). -/
theorem sigmaStar_iff (P : DMPrefs) {β l σ : ℝ} (h0 : 0 < β) (hl1 : l < 1) :
    P.c P.qstar = kR β σ l * P.u P.qstar ↔ σ = sigmaStar P β l := by
  have hu := P.u_pos P.qstar_pos
  have hK : 0 < β * (1 - l) := mul_pos h0 (by linarith)
  unfold kR sigmaStar
  rw [div_div, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 44: for `q = q*`, the repayment constraint
`c(q*) ≤ β(1 − λ)(1 − σ)u(q*)` holds iff `σ ≤ σ*` (`β > 0`, `λ < 1`). -/
theorem constraint_qstar_iff (P : DMPrefs) {β l σ : ℝ} (h0 : 0 < β) (hl1 : l < 1) :
    P.c P.qstar ≤ kR β σ l * P.u P.qstar ↔ σ ≤ sigmaStar P β l := by
  have hu := P.u_pos P.qstar_pos
  have hK : 0 < β * (1 - l) := mul_pos h0 (by linarith)
  unfold kR sigmaStar
  rw [div_div, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 44: `σ* < 1`. -/
theorem sigmaStar_lt_one (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (hl1 : l < 1) :
    sigmaStar P β l < 1 := by
  have hK : 0 < β * (1 - l) := mul_pos h0 (by linarith)
  unfold sigmaStar
  have := div_pos (div_pos (P.c_pos P.qstar_pos) (P.u_pos P.qstar_pos)) hK
  linarith

/-- Nosal and Rocheteau (2011), p. 44 (the book's implicit case): `σ* ≥ 0` iff
`c(q*) ≤ β(1 − λ)u(q*)`. -/
theorem sigmaStar_nonneg_iff (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (hl1 : l < 1) :
    0 ≤ sigmaStar P β l ↔ P.c P.qstar ≤ β * (1 - l) * P.u P.qstar := by
  rw [← constraint_qstar_iff P h0 hl1]
  unfold kR
  simp

/-- Nosal and Rocheteau (2011), p. 44: for `σ ∈ [0, σ*]` the constraint does not bind at `q*`:
`q(σ) = q*`. -/
theorem qR_eq_qstar (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (hσ0 : 0 ≤ σ) (hσ : σ ≤ sigmaStar P β l) : qR P β σ l = P.qstar := by
  have hσ1 := hσ.trans_lt (sigmaStar_lt_one P h0 hl1)
  have h := (constraint_qstar_iff P h0 hl1).mpr hσ
  rw [eq_2_47_iff_le_qhat P h0 h1 hσ0 hσ1 hl0.le hl1] at h
  exact min_eq_left h

/-- Nosal and Rocheteau (2011), p. 44: for `σ ∈ (σ*, 1]` the constraint binds and `q(σ) < q*`:
`q(σ) = q̂(β(1 − λ)(1 − σ))`, `c(q(σ)) = β(1 − λ)(1 − σ)u(q(σ))`. -/
theorem qR_binds (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hσ : sigmaStar P β l < σ) :
    qR P β σ l < P.qstar ∧ P.c (qR P β σ l) = kR β σ l * P.u (qR P β σ l) := by
  rcases hσ1.lt_or_eq with hσ1 | hσ1
  · have hk := (kR_pos_iff h0 hσ1.le hl1.le).mpr ⟨hl1, hσ1⟩
    have hk1 := kR_lt_one h1 hσ0 hσ1.le hl0.le hl1.le
    have hroot := P.exists_root_of_le_one hk hk1.le
    have hn : ¬ P.c P.qstar ≤ kR β σ l * P.u P.qstar := by
      rw [constraint_qstar_iff P h0 hl1]
      exact not_le.mpr hσ
    rw [← P.qstar_le_qhat_iff hroot] at hn
    have hlt := not_le.mp hn
    have hq : qR P β σ l = P.qhat (kR β σ l) := min_eq_right hlt.le
    rw [hq]
    exact ⟨hlt, (P.qhat_spec hroot).2⟩
  · subst hσ1
    have hq0 : qR P β 1 l = 0 := by
      unfold qR
      rw [qhat_of_nonpos P (by simp [kR]), min_eq_right P.qstar_pos.le]
    rw [hq0, P.c_zero, P.u_zero, mul_zero]
    exact ⟨P.qstar_pos, rfl⟩

/-- Nosal and Rocheteau (2011), p. 44: on `[0, σ*]` welfare is `ē(σ)[u(q*) − c(q*)]`, strictly
increasing ("a planner would never choose `σ < σ*`"). -/
theorem Wstar_strictMonoOn (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) : StrictMonoOn (fun σ => Wstar P β σ l) (Set.Icc 0 (sigmaStar P β l)) := by
  intro a ha b hb hab
  have hs1 := sigmaStar_lt_one P h0 hl1
  simp only [Wstar]
  rw [qR_eq_qstar P h0 h1 hl0 hl1 ha.1 ha.2, qR_eq_qstar P h0 h1 hl0 hl1 hb.1 hb.2]
  exact mul_lt_mul_of_pos_right (ebar_strictMonoOn_sigma hl0 hl1.le ⟨ha.1, by linarith [ha.2]⟩
    ⟨hb.1, by linarith [hb.2]⟩ hab) P.surplus_qstar_pos

/-- Nosal and Rocheteau (2011), p. 44: for `σ ∈ [0, σ*]`, `W*(σ) ≤ W*(σ*)`. -/
theorem Wstar_le_sigmaStar (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (hσ0 : 0 ≤ σ) (hσ : σ ≤ sigmaStar P β l) :
    Wstar P β σ l ≤ Wstar P β (sigmaStar P β l) l :=
  (Wstar_strictMonoOn P h0 h1 hl0 hl1).monotoneOn ⟨hσ0, hσ⟩ ⟨hσ0.trans hσ, le_rfl⟩ hσ

/-- Nosal and Rocheteau (2011), p. 44 ("a small increase of `σ` above `σ*` has a first-order
effect on the number of matches, but only a second-order effect on match surplus"): under
`DMPrefs.Smooth`, if `σ* ≥ 0` there is `σ ∈ (σ*, 1)` with `W*(σ) > W*(σ*)`. -/
theorem exists_Wstar_gt (P : DMPrefs) (hS : P.Smooth) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hl0 : 0 < l) (hl1 : l < 1) (hA : 0 ≤ sigmaStar P β l) :
    ∃ σ, sigmaStar P β l < σ ∧ σ < 1 ∧ Wstar P β (sigmaStar P β l) l < Wstar P β σ l := by
  set K := β * (1 - l) with hKdef
  have hK : 0 < K := mul_pos h0 (by linarith)
  set qs := P.qstar with hqs
  have hqs0 : 0 < qs := P.qstar_pos
  have hus : 0 < P.u qs := P.u_pos hqs0
  set u' := deriv P.u qs with hu'
  have hu : HasDerivAt P.u u' qs := (hS.u_differentiableAt qs hqs0).hasDerivAt
  have hc : HasDerivAt P.c u' qs := by
    have := (hS.c_differentiableAt qs hqs0).hasDerivAt
    rwa [← hS.deriv_u_qstar] at this
  have hu'pos : 0 < u' := hS.deriv_u_pos hqs0
  -- the binding `σ` as a function of `q`, and welfare along it
  have hg := hc.div hu hus.ne'
  have hsig := (hasDerivAt_const qs (1 : ℝ)).sub (hg.div_const K)
  have hD : sigmaStar P β l + l * (1 - sigmaStar P β l) ≠ 0 :=
    (ebar_denom_pos hA hl0 hl1.le).ne'
  have heb := hasDerivAt_ebar (l := l) hD
  have hsx : (fun q => (1 : ℝ) - P.c q / P.u q / K) qs = sigmaStar P β l := rfl
  rw [← hsx] at heb
  have hφ := (heb.comp qs hsig).mul (hu.sub hc)
  set φ' := l / (sigmaStar P β l + l * (1 - sigmaStar P β l)) ^ 2 *
      (0 - (u' * P.u qs - P.c qs * u') / P.u qs ^ 2 / K) * (P.u qs - P.c qs) +
    ((fun s => ebar s l) ∘ fun q => 1 - P.c q / P.u q / K) qs * (u' - u') with hφ'
  have hneg : φ' < 0 := by
    have hSs : 0 < P.u qs - P.c qs := P.surplus_qstar_pos
    have hg' : 0 < (u' * P.u qs - P.c qs * u') / P.u qs ^ 2 / K := by
      have : u' * P.u qs - P.c qs * u' = u' * (P.u qs - P.c qs) := by ring
      rw [this]
      positivity
    have hl2 : 0 < l / (sigmaStar P β l + l * (1 - sigmaStar P β l)) ^ 2 := by
      have := ebar_denom_pos hA hl0 hl1.le
      positivity
    rw [hφ', sub_self, mul_zero, add_zero, zero_sub, mul_neg, neg_mul]
    exact neg_neg_of_pos (mul_pos (mul_pos hl2 hg') hSs)
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hφ).1
  have hev := hslope.eventually_lt_const hneg
  obtain ⟨q, hq_slope, hq⟩ := (hev.and (Ioo_mem_nhdsLT hqs0)).exists
  -- the corresponding `σ`
  set σ := 1 - P.c q / P.u q / K with hσdef
  have hq0 : 0 < q := hq.1
  have hqlt : q < qs := hq.2
  have hgq : P.c q / P.u q < P.c qs / P.u qs :=
    P.c_div_u_strictMonoOn (Set.mem_Ioi.mpr hq0) (Set.mem_Ioi.mpr hqs0) hqlt
  have hgq0 : 0 < P.c q / P.u q := div_pos (P.c_pos hq0) (P.u_pos hq0)
  have hσgt : sigmaStar P β l < σ := by
    simp only [hσdef, sigmaStar, ← hKdef, ← hqs]
    have := div_lt_div_of_pos_right hgq hK
    linarith
  have hσlt : σ < 1 := by
    have := div_pos hgq0 hK
    simp only [hσdef]
    linarith
  have hkσ : kR β σ l = P.c q / P.u q := by
    simp only [kR, hσdef]
    field_simp
    ring
  have hqR : qR P β σ l = q := by
    unfold qR
    rw [hkσ, ← P.eq_qhat hq0 ((P.c_eq_mul_u_iff hq0).mpr rfl)]
    exact min_eq_right hqlt.le
  have hqRs : qR P β (sigmaStar P β l) l = qs :=
    qR_eq_qstar P h0 h1 hl0 hl1 hA le_rfl
  refine ⟨σ, hσgt, hσlt, ?_⟩
  rw [slope_def_field] at hq_slope
  have hdiff : 0 < ((fun q => ((fun s => ebar s l) ∘ fun q => 1 - P.c q / P.u q / K) q *
      (P.u q - P.c q)) q - (fun q => ((fun s => ebar s l) ∘ fun q => 1 - P.c q / P.u q / K) q *
      (P.u q - P.c q)) qs) := by
    by_contra hle
    push Not at hle
    exact absurd hq_slope (not_lt.mpr (div_nonneg_of_nonpos hle (by linarith)))
  simp only [Function.comp_apply] at hdiff
  simp only [Wstar, hqR, hqRs, DMPrefs.surplus]
  rw [hsx.symm]
  linarith

/-- Nosal and Rocheteau (2011), p. 44: "the optimal `σ` would have the repayment constraint bind
and `q < q*`": under `DMPrefs.Smooth`, every maximiser `σ°` of `W*` on `[0, 1]` satisfies
`σ° > σ*`, `q(σ°) < q*` and `c(q(σ°)) = β(1 − λ)(1 − σ°)u(q(σ°))`; both when `σ* ∈ [0, 1)` and
in the case `σ* < 0` the book omits (`β ∈ (0, 1)`, `λ ∈ (0, 1)`). -/
theorem optimal_sigma_binds (P : DMPrefs) (hS : P.Smooth) {β l σo : ℝ} (h0 : 0 < β)
    (h1 : β < 1) (hl0 : 0 < l) (hl1 : l < 1) (hσo : σo ∈ Set.Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (fun σ => Wstar P β σ l) (Set.Icc 0 1) σo) :
    sigmaStar P β l < σo ∧ qR P β σo l < P.qstar ∧
      P.c (qR P β σo l) = kR β σo l * P.u (qR P β σo l) := by
  have hgt : sigmaStar P β l < σo := by
    by_cases hA : 0 ≤ sigmaStar P β l
    · obtain ⟨σ, hσgt, hσlt, hW⟩ := exists_Wstar_gt P hS h0 h1 hl0 hl1 hA
      by_contra hle
      push Not at hle
      have h2 : Wstar P β σ l ≤ Wstar P β σo l := hmax ⟨hA.trans hσgt.le, hσlt.le⟩
      have h3 := Wstar_le_sigmaStar P h0 h1 hl0 hl1 hσo.1 hle
      linarith
    · exact (not_le.mp hA).trans_le hσo.1
  exact ⟨hgt, qR_binds P h0 h1 hl0 hl1 hσo.1 hσo.2 hgt⟩

/-- Nosal and Rocheteau (2011), p. 44, the case the book omits: if `c(q*) > β(1 − λ)u(q*)` then
`σ* < 0` and the repayment constraint binds with `q(σ) < q*` for every `σ ∈ [0, 1]`. -/
theorem binds_everywhere_of_lt (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (h : β * (1 - l) * P.u P.qstar < P.c P.qstar) :
    sigmaStar P β l < 0 ∧ ∀ σ ∈ Set.Icc (0 : ℝ) 1, qR P β σ l < P.qstar ∧
      P.c (qR P β σ l) = kR β σ l * P.u (qR P β σ l) := by
  have hneg : sigmaStar P β l < 0 := by
    by_contra hle
    exact absurd ((sigmaStar_nonneg_iff P h0 hl1).mp (not_lt.mp hle)) (not_le.mpr h)
  exact ⟨hneg, fun σ hσ => qR_binds P h0 h1 hl0 hl1 hσ.1 hσ.2 (hneg.trans_le hσ.1)⟩

/-- Nosal and Rocheteau (2011), p. 44, printed error: `σ*` need not lie in `[0, 1]`; with
`u = 2√q`, `c = q` (`q* = 1`), `β = λ = 1/2`, `σ* = −1`. -/
theorem printed_sigmaStar_not_mem :
    sigmaStar sqrtLinear (1 / 2) (1 / 2) = -1 ∧
      sigmaStar sqrtLinear (1 / 2) (1 / 2) ∉ Set.Icc (0 : ℝ) 1 := by
  have h : sigmaStar sqrtLinear (1 / 2) (1 / 2) = -1 := by
    unfold sigmaStar
    rw [sqrtLinear_qstar]
    change 1 - 1 / (2 * Real.sqrt 1) / (1 / 2 * (1 - 1 / 2)) = (-1 : ℝ)
    rw [Real.sqrt_one]
    norm_num
  refine ⟨h, ?_⟩
  rw [h]
  intro hm
  linarith [hm.1]

/-- Nosal and Rocheteau (2011), p. 44, instance: with `u = 2√q`, `c = q`, `β = 9/10`,
`λ = 1/10`, `σ* = 31/81`, a welfare-maximising `σ°` exists, and every one has `σ° > 31/81` and
`q(σ°) < q* = 1` with the constraint binding. -/
theorem sqrtLinear_optimal_sigma :
    sigmaStar sqrtLinear (9 / 10) (1 / 10) = 31 / 81 ∧
      (∃ σ ∈ Set.Icc (0 : ℝ) 1,
        IsMaxOn (fun σ => Wstar sqrtLinear (9 / 10) σ (1 / 10)) (Set.Icc 0 1) σ) ∧
      ∀ σo ∈ Set.Icc (0 : ℝ) 1,
        IsMaxOn (fun σ => Wstar sqrtLinear (9 / 10) σ (1 / 10)) (Set.Icc 0 1) σo →
          31 / 81 < σo ∧ qR sqrtLinear (9 / 10) σo (1 / 10) < 1 ∧
            sqrtLinear.c (qR sqrtLinear (9 / 10) σo (1 / 10)) =
              kR (9 / 10) σo (1 / 10) * sqrtLinear.u (qR sqrtLinear (9 / 10) σo (1 / 10)) := by
  have hs : sigmaStar sqrtLinear (9 / 10) (1 / 10) = 31 / 81 := by
    unfold sigmaStar
    rw [sqrtLinear_qstar]
    change 1 - 1 / (2 * Real.sqrt 1) / (9 / 10 * (1 - 1 / 10)) = (31 / 81 : ℝ)
    rw [Real.sqrt_one]
    norm_num
  refine ⟨hs, exists_isMaxOn_Wstar sqrtLinear (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), fun σo hσo hmax => ?_⟩
  have := optimal_sigma_binds sqrtLinear sqrtLinear_smooth (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hσo hmax
  rw [hs, sqrtLinear_qstar] at this
  exact this

end NosalRocheteau.PureCredit.OptimalSigma
