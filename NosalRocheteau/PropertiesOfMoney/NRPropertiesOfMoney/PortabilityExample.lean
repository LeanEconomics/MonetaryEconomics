/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRPropertiesOfMoney.Portability
import NRMoneyInEquilibrium.Example419
import Mathlib.Analysis.MeanInequalities

/-!
# Portability of money: the power-utility example

Nosal and Rocheteau (2011), Chapter 5, Section 5.2, pp. 113–115, eqs. (5.26)–(5.27)
(T5.10–T5.13).

With `c(q) = q`, `σ = 1` and `u(q) = q^(1−a)/(1−a)` (`Example419.prefs`), the steady-state
condition (5.25) is (5.26), `q^(1−a) = (1 + r) q + κ M` (`steady_iff_526`). Write
`N(q) = q^(1−a) − (1 + r) q` (`net`); it is strictly concave (`net_strictConcaveOn`) with its
maximum `κ̄ = a q_{m}^(1−a)` at `q_{m} = ((1 − a)/(1 + r))^(1/a)` (`net_le_kbar`, `net_qm`).

* For `0 < a < 1`: (5.26) has at most two positive roots (`not_three_roots`); for `κ M > 0` it has
  two iff `κ M < κ̄` (`two_roots_iff`), exactly one (`q_{m}`) if `κ M = κ̄` (`roots_of_eq_kbar`) and
  none if `κ M > κ̄` (`no_root_of_gt`). **The book's "otherwise there is no monetary equilibrium"
  fails at `κ M = κ̄`.** The low root lies below `q_{m}`, the high root above, both below `q* = 1`
  (`exists_roots`, `lowRoot_unique`, `highRoot_unique`).
* `a = 1/2`: `κ̄ = 1/(4(1 + r))` (`kbar_half`) and the roots are the printed closed forms
  `q_{H,L} = ((1 ± √(1 − 4(1+r)κM))/(2(1+r)))²` (`sqrt_root_iff`); two positive roots iff
  `4(1 + r) κ M < 1` (`two_roots_iff_half`). A steady state with `u = 2√q` exists iff
  `4(1 + r) κ M ≤ 1` (`existsSS_iff`); the two-object corollary (`two_objects`) and the failure
  of its converse (`two_objects_converse_false`).
* Comparative statics (p. 114): `q_{H}` strictly decreases in `κ` and `M`, `q_{L}` strictly
  increases (`highRoot_anti`, `lowRoot_mono`, `highRoot_anti_kappa`, `highRoot_anti_M`,
  `lowRoot_mono_kappa`, `lowRoot_mono_M`).
* Dynamics (5.27), `q_t = G(q_{t+1}) = β q_{t+1}^(1−a) − β κ M` (`eq_527`, `isPortPath_iff_527`):
  `G'(q_{L}) > 1 > G'(q_{H})` (`one_lt_deriv_G_low`, `deriv_G_high_lt_one`); every nonnegative
  path with `q_0 < q_{H}` converges to `q_{L}` (`tendsto_lowRoot`), and every `q_0 ∈ (0, q_{H})`
  starts one (`exists_path`), a continuum; paths from above `q_{H}` are strictly increasing and
  unbounded (`unbounded_of_gt_high`); only the stationary path reaches `q_{H}`
  (`tendsto_highRoot_iff`).
* Commodity money `κ < 0` (pp. 114–115): (5.26) has a unique positive root (`commodity_root`),
  below `q* = 1` iff `−κ M < r` (`commodity_root_lt_one`), and the unique bounded nonnegative path
  of (5.27) is the stationary one (`commodity_unique_path`).
* **Printed error (p. 113): "`a < 1`" must be `0 < a < 1`.** For `a ≤ 0` the left side of (5.26)
  is convex and for every `κ M > 0` there is at most one positive root (`printed_at_most_one_root`);
  for `a = 0` there is none (`printed_a_zero_no_root`), and for `a = −1` the left side is not
  concave (`printed_a_neg_one_not_concave`), so "two solutions if `κ` is small" fails.
-/

namespace NosalRocheteau.PropertiesOfMoney.PortabilityExample

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand NosalRocheteau.MoneyInEquilibrium.Equilibrium
open NosalRocheteau.MoneyInEquilibrium NosalRocheteau.MoneyInEquilibrium.PhaseLine
open NosalRocheteau.PropertiesOfMoney.Portability

/-! ### Concave and convex functions on `[0, ∞)` -/

/-- Nosal and Rocheteau (2011), p. 113 (the strict-concavity argument for (5.26)): for a strictly
concave `f` on `[0, ∞)` and `0 ≤ x < y < z`, `f(y)` lies strictly above the chord. -/
theorem chord_lt {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Ici 0) f) {x y z : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) (hyz : y < z) : (z - y) / (z - x) * f x + (y - x) / (z - x) * f z < f y := by
  have hd : 0 < z - x := by linarith
  have ha : 0 < (z - y) / (z - x) := div_pos (by linarith) hd
  have hb : 0 < (y - x) / (z - x) := div_pos (by linarith) hd
  have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by field_simp; ring
  have key := hf.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (by linarith)) (by linarith : x ≠ z)
    ha hb hab
  have hpt : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hpt] at key
  simpa only [smul_eq_mul] using key

/-- Nosal and Rocheteau (2011), p. 113 (the printed error, case `a ≤ 0`): for a convex `f` on
`[0, ∞)` and `0 ≤ x < y < z`, `f(y)` lies weakly below the chord. -/
theorem le_chord {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {x y z : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) (hyz : y < z) : f y ≤ (z - y) / (z - x) * f x + (y - x) / (z - x) * f z := by
  have hd : 0 < z - x := by linarith
  have ha : 0 ≤ (z - y) / (z - x) := (div_pos (by linarith) hd).le
  have hb : 0 ≤ (y - x) / (z - x) := (div_pos (by linarith) hd).le
  have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by field_simp; ring
  have key := hf.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ z)) ha hb hab
  have hpt : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hpt] at key
  simpa only [smul_eq_mul] using key

/-! ### The steady-state equation (5.26) -/

/-- Nosal and Rocheteau (2011), p. 113, eq. (5.26): `N(q) = q^(1−a) − (1 + r) q`, so that (5.26)
reads `N(q) = κ M`. -/
noncomputable def net (a r q : ℝ) : ℝ := q ^ (1 - a) - (1 + r) * q

/-- Nosal and Rocheteau (2011), p. 113: the peak `q_{m} = ((1 − a)/(1 + r))^(1/a)` of `N`. -/
noncomputable def qm (a r : ℝ) : ℝ := ((1 - a) / (1 + r)) ^ (1 / a)

/-- Nosal and Rocheteau (2011), p. 113: the threshold `κ̄ = a q_{m}^(1−a)` for `κ M`
(the maximum of `N`). -/
noncomputable def kbar (a r : ℝ) : ℝ := a * qm a r ^ (1 - a)

/-- Nosal and Rocheteau (2011), p. 113, eq. (5.26): `q` solves (5.26) iff `N(q) = κ M`. -/
theorem eq_526_iff {a r x q : ℝ} : q ^ (1 - a) = (1 + r) * q + x ↔ net a r q = x := by
  unfold net
  constructor <;> intro h <;> linarith

variable {a r : ℝ}

/-- Nosal and Rocheteau (2011), p. 113: `N(0) = 0`. -/
theorem net_zero (ha1 : a < 1) : net a r 0 = 0 := by
  simp [net, Real.zero_rpow (by linarith : (1 - a) ≠ 0)]

/-- Nosal and Rocheteau (2011), p. 113: `N(1) = −r`. -/
theorem net_one : net a r 1 = -r := by simp [net]

/-- Nosal and Rocheteau (2011), p. 113: `N` is continuous for `a < 1`. -/
theorem net_continuous (ha1 : a < 1) : Continuous (net a r) :=
  (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 1 - a)).sub
    (continuous_const.mul continuous_id)

/-- Nosal and Rocheteau (2011), p. 113: "the left side [of (5.26)] is a strictly concave function"
for `0 < a < 1`, hence so is `N`. -/
theorem net_strictConcaveOn (ha0 : 0 < a) (ha1 : a < 1) :
    StrictConcaveOn ℝ (Set.Ici 0) (net a r) := by
  have h1 := Real.strictConcaveOn_rpow (p := 1 - a) (by linarith) (by linarith)
  refine ⟨h1.1, fun x hx y hy hxy s t hs ht hst => ?_⟩
  have := h1.2 hx hy hxy hs ht hst
  simp only [net, smul_eq_mul] at this ⊢
  have hlin : (1 + r) * (s * x + t * y) = s * ((1 + r) * x) + t * ((1 + r) * y) := by ring
  nlinarith [hlin]

/-- Nosal and Rocheteau (2011), p. 113: `q_{m} > 0`. -/
theorem qm_pos (ha1 : a < 1) (hr : 0 < r) : 0 < qm a r :=
  Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

/-- Nosal and Rocheteau (2011), p. 113: `q_{m}^a = (1 − a)/(1 + r)`. -/
theorem qm_rpow (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) : qm a r ^ a = (1 - a) / (1 + r) := by
  rw [qm, ← Real.rpow_mul (div_pos (by linarith) (by linarith)).le, one_div,
    inv_mul_cancel₀ ha0.ne', Real.rpow_one]

/-- Nosal and Rocheteau (2011), p. 113: `q_{m} < 1 = q*`. -/
theorem qm_lt_one (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) : qm a r < 1 :=
  Real.rpow_lt_one (div_pos (by linarith) (by linarith)).le
    ((div_lt_one (by linarith)).mpr (by linarith)) (by positivity)

/-- Nosal and Rocheteau (2011), p. 113: `q^(1−a) = q / q^a` for `q > 0`. -/
theorem rpow_one_sub {q : ℝ} (hq : 0 < q) : q ^ (1 - a) = q / q ^ a := by
  rw [Real.rpow_sub hq, Real.rpow_one]

/-- Nosal and Rocheteau (2011), p. 113: `κ̄ > 0`. -/
theorem kbar_pos (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) : 0 < kbar a r :=
  mul_pos ha0 (Real.rpow_pos_of_pos (qm_pos ha1 hr) _)

/-- Nosal and Rocheteau (2011), p. 113: `N(q_{m}) = κ̄`. -/
theorem net_qm (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) : net a r (qm a r) = kbar a r := by
  have hq := qm_pos ha1 hr
  have hpa := qm_rpow ha0 ha1 hr
  have hpa0 : 0 < qm a r ^ a := Real.rpow_pos_of_pos hq a
  rw [net, kbar, rpow_one_sub hq, hpa]
  have h1 : (1 : ℝ) - a ≠ 0 := by linarith
  have h2 : (1 : ℝ) + r ≠ 0 := by linarith
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 113: `N(q) ≤ κ̄` for `q ≥ 0` (weighted AM–GM:
`q^(1−a) q_{m}^a ≤ (1 − a) q + a q_{m}`). -/
theorem net_le_kbar (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    net a r q ≤ kbar a r := by
  have hm := qm_pos ha1 hr
  have hpa := qm_rpow ha0 ha1 hr
  have hpa0 : 0 < qm a r ^ a := Real.rpow_pos_of_pos hm a
  have amgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - a) (w₂ := a) (p₁ := q)
    (p₂ := qm a r) (by linarith) ha0.le hq hm.le (by ring)
  rw [hpa] at amgm
  have hk : kbar a r = a * qm a r / ((1 - a) / (1 + r)) := by
    rw [kbar, rpow_one_sub hm, hpa]
    ring
  rw [net, hk]
  have hb : 0 < (1 - a) / (1 + r) := div_pos (by linarith) (by linarith)
  rw [le_div_iff₀ hb]
  have h2 : (1 : ℝ) + r ≠ 0 := by linarith
  have : (q ^ (1 - a) - (1 + r) * q) * ((1 - a) / (1 + r)) =
      q ^ (1 - a) * ((1 - a) / (1 + r)) - (1 - a) * q := by
    field_simp
  rw [this]
  linarith

/-- Nosal and Rocheteau (2011), p. 113: `q_{m}` maximises `N` on `[0, ∞)`. -/
theorem net_isMaxOn (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) :
    IsMaxOn (net a r) (Set.Ici 0) (qm a r) := fun _ hq => by
  rw [Set.mem_ofPred_eq, net_qm ha0 ha1 hr]
  exact net_le_kbar ha0 ha1 hr hq

/-- Nosal and Rocheteau (2011), p. 113: `q_{m}` is the unique point where `N = κ̄`. -/
theorem eq_qm_of_net_eq (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q)
    (h : net a r q = kbar a r) : q = qm a r := by
  by_contra hne
  have := lt_of_isMaxOn_strictConcave (net_strictConcaveOn ha0 ha1) (net_isMaxOn ha0 ha1 hr)
    (Set.mem_Ici.mpr (qm_pos ha1 hr).le) (Set.mem_Ici.mpr hq) hne
  rw [h, net_qm ha0 ha1 hr] at this
  exact lt_irrefl _ this

/-- Nosal and Rocheteau (2011), p. 113: `N` is strictly increasing on `[0, q_{m}]`. -/
theorem net_strictMonoOn (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) :
    StrictMonoOn (net a r) {q | q ∈ Set.Ici 0 ∧ q ≤ qm a r} :=
  strictMonoOn_of_isMaxOn_strictConcave (net_strictConcaveOn ha0 ha1) (net_isMaxOn ha0 ha1 hr)
    (Set.mem_Ici.mpr (qm_pos ha1 hr).le)

/-- Nosal and Rocheteau (2011), p. 113: `N` is strictly decreasing on `[q_{m}, ∞)`. -/
theorem net_strictAntiOn (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) :
    StrictAntiOn (net a r) {q | q ∈ Set.Ici 0 ∧ qm a r ≤ q} :=
  strictAntiOn_of_isMaxOn_strictConcave (net_strictConcaveOn ha0 ha1) (net_isMaxOn ha0 ha1 hr)
    (Set.mem_Ici.mpr (qm_pos ha1 hr).le)

/-- Nosal and Rocheteau (2011), p. 113: (5.26) has at most two positive roots for `0 < a < 1`
(a strictly concave function cannot vanish three times). -/
theorem not_three_roots (ha0 : 0 < a) (ha1 : a < 1) {x q₁ q₂ q₃ : ℝ} (h1 : 0 ≤ q₁)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (e1 : net a r q₁ = x) (e2 : net a r q₂ = x)
    (e3 : net a r q₃ = x) : False := by
  have := chord_lt (net_strictConcaveOn (r := r) ha0 ha1) h1 h12 h23
  rw [e1, e2, e3] at this
  have hd : q₃ - q₁ ≠ 0 := (by linarith : 0 < q₃ - q₁).ne'
  have hab : (q₃ - q₂) / (q₃ - q₁) + (q₂ - q₁) / (q₃ - q₁) = 1 := by
    field_simp; ring
  have : (q₃ - q₂) / (q₃ - q₁) * x + (q₂ - q₁) / (q₃ - q₁) * x = x := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Nosal and Rocheteau (2011), p. 113: a root `q ≤ q_{m}` of `N = κ M` (the low steady state). -/
def IsLowRoot (a r x q : ℝ) : Prop := 0 ≤ q ∧ q ≤ qm a r ∧ net a r q = x

/-- Nosal and Rocheteau (2011), p. 113: a root `q ≥ q_{m}` of `N = κ M` (the high steady state). -/
def IsHighRoot (a r x q : ℝ) : Prop := qm a r ≤ q ∧ net a r q = x

/-- Nosal and Rocheteau (2011), p. 113: the low root is unique. -/
theorem lowRoot_unique (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x q q' : ℝ}
    (h : IsLowRoot a r x q) (h' : IsLowRoot a r x q') : q = q' :=
  (net_strictMonoOn ha0 ha1 hr).injOn ⟨h.1, h.2.1⟩ ⟨h'.1, h'.2.1⟩ (h.2.2.trans h'.2.2.symm)

/-- Nosal and Rocheteau (2011), p. 113: the high root is unique. -/
theorem highRoot_unique (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x q q' : ℝ}
    (h : IsHighRoot a r x q) (h' : IsHighRoot a r x q') : q = q' := by
  have hm := (qm_pos ha1 hr).le
  exact (net_strictAntiOn ha0 ha1 hr).injOn ⟨hm.trans h.1, h.1⟩ ⟨hm.trans h'.1, h'.1⟩
    (h.2.trans h'.2.symm)

/-- Nosal and Rocheteau (2011), p. 113: every nonnegative root of `N = κ M` is the low or the
high root. -/
theorem root_cases {a r x q : ℝ} (hq : 0 ≤ q) (h : net a r q = x) :
    IsLowRoot a r x q ∨ IsHighRoot a r x q := by
  rcases le_total q (qm a r) with h1 | h1
  · exact Or.inl ⟨hq, h1, h⟩
  · exact Or.inr ⟨h1, h⟩

/-- Nosal and Rocheteau (2011), p. 113 (T5.10): for `0 < κ M < κ̄`, (5.26) has a low root
`q_{L} ∈ (0, q_{m})` and a high root `q_{H} ∈ (q_{m}, 1)`, and no other nonnegative root. -/
theorem exists_roots (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x : ℝ} (hx : 0 < x)
    (hxk : x < kbar a r) :
    ∃ qL qH, 0 < qL ∧ qL < qm a r ∧ qm a r < qH ∧ qH < 1 ∧ IsLowRoot a r x qL ∧
      IsHighRoot a r x qH ∧ ∀ q, 0 ≤ q → net a r q = x → q = qL ∨ q = qH := by
  have hm := qm_pos ha1 hr
  have hm1 := qm_lt_one ha0 ha1 hr
  have hL : x ∈ Set.Ioo (net a r 0) (net a r (qm a r)) := by
    rw [net_zero ha1, net_qm ha0 ha1 hr]; exact ⟨hx, hxk⟩
  have hH : x ∈ Set.Ioo (net a r 1) (net a r (qm a r)) := by
    rw [net_one, net_qm ha0 ha1 hr]; exact ⟨by linarith, hxk⟩
  obtain ⟨qL, hqL, hqLx⟩ := intermediate_value_Ioo hm.le (net_continuous ha1).continuousOn hL
  obtain ⟨qH, hqH, hqHx⟩ := intermediate_value_Ioo' hm1.le (net_continuous ha1).continuousOn hH
  have hlow : IsLowRoot a r x qL := ⟨hqL.1.le, hqL.2.le, hqLx⟩
  have hhigh : IsHighRoot a r x qH := ⟨hqH.1.le, hqHx⟩
  refine ⟨qL, qH, hqL.1, hqL.2, hqH.1, hqH.2, hlow, hhigh, fun q hq hqx => ?_⟩
  rcases root_cases hq hqx with h | h
  · exact Or.inl (lowRoot_unique ha0 ha1 hr h hlow)
  · exact Or.inr (highRoot_unique ha0 ha1 hr h hhigh)

/-- Nosal and Rocheteau (2011), p. 113 (T5.10): for `κ M > κ̄`, (5.26) has no nonnegative root:
no monetary steady state. -/
theorem no_root_of_gt (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x q : ℝ} (hxk : kbar a r < x)
    (hq : 0 ≤ q) : net a r q ≠ x := by
  have := net_le_kbar ha0 ha1 hr hq
  intro h
  linarith

/-- Nosal and Rocheteau (2011), p. 113 (correction): at the threshold `κ M = κ̄`, (5.26) has
exactly one positive root, `q_{m}`; the book's "otherwise, there is no monetary equilibrium" fails
there. -/
theorem roots_of_eq_kbar (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    net a r q = kbar a r ↔ q = qm a r :=
  ⟨eq_qm_of_net_eq ha0 ha1 hr hq, fun h => h ▸ net_qm ha0 ha1 hr⟩

/-- Nosal and Rocheteau (2011), p. 113 (T5.10): for `κ M > 0`, (5.26) has two positive roots iff
`κ M < κ̄`. -/
theorem two_roots_iff (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    (∃ q₁ q₂, 0 < q₁ ∧ q₁ < q₂ ∧ q₁ ^ (1 - a) = (1 + r) * q₁ + x ∧
      q₂ ^ (1 - a) = (1 + r) * q₂ + x) ↔ x < kbar a r := by
  constructor
  · rintro ⟨q₁, q₂, h1, h12, e1, e2⟩
    rw [eq_526_iff] at e1 e2
    by_contra hge
    push Not at hge
    have hle1 := net_le_kbar ha0 ha1 hr h1.le
    have hle2 := net_le_kbar ha0 ha1 hr (h1.trans h12).le
    have k1 := eq_qm_of_net_eq ha0 ha1 hr h1.le (by linarith)
    have k2 := eq_qm_of_net_eq ha0 ha1 hr (h1.trans h12).le (by linarith)
    rw [k1, k2] at h12
    exact lt_irrefl _ h12
  · intro hxk
    obtain ⟨qL, qH, hL0, hLm, hmH, -, hL, hH, -⟩ := exists_roots ha0 ha1 hr hx hxk
    exact ⟨qL, qH, hL0, hLm.trans hmH, eq_526_iff.mpr hL.2.2, eq_526_iff.mpr hH.2⟩

/-! ### The model link -/

/-- Nosal and Rocheteau (2011), p. 113, eq. (5.26): with `c(q) = q`, `u(q) = q^(1−a)/(1−a)`
(`0 < a < 1`) and `σ = 1`, the steady-state condition (5.25) at `q > 0` is (5.26). -/
theorem eq_525_iff_526 {ha0 : 0 < a} {ha1 : a < 1} {x q : ℝ} (hq : 0 < q) :
    ratio (Example419.prefs a ha0 ha1) q = 1 + r / 1 + x / (1 * (Example419.prefs a ha0 ha1).c q)
      ↔ q ^ (1 - a) = (1 + r) * q + x := by
  rw [Example419.prefs_ratio hq, Example419.prefs_c, div_one, one_mul,
    Real.rpow_sub hq, Real.rpow_one]
  have hqa : 0 < q ^ a := Real.rpow_pos_of_pos hq a
  rw [Real.rpow_neg hq.le]
  constructor
  · intro h
    rw [div_eq_mul_inv, h, mul_add, mul_div_cancel₀ _ hq.ne']
    ring
  · intro h
    rw [div_eq_iff hqa.ne'] at h
    field_simp
    nlinarith [h]

/-- Nosal and Rocheteau (2011), p. 113, eqs. (5.24)–(5.26): in the example with `κ ≥ 0` and
`r = β⁻¹ − 1`, `φ > 0` is a steady state of (5.24) iff `q = φ M` solves (5.26) (and then
`q < q* = 1` automatically). -/
theorem steady_iff_526 (ha0 : 0 < a) (ha1 : a < 1) {β κ M φ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : 0 < M) (hκ : 0 ≤ κ) (hφ : 0 < φ) :
    φ = Gamma (Example419.prefs a ha0 ha1) β 1 M φ - β * κ ↔
      (φ * M) ^ (1 - a) = (1 + Env.rate β) * (φ * M) + κ * M := by
  have hS := Example419.prefs_smooth (a := a) (ha0 := ha0) (ha1 := ha1)
  have hq : 0 < φ * M := mul_pos hφ hM
  have hr := Env.rate_pos hβ0 hβ1
  rw [steady_iff_525 hS hβ0 hβ1 one_pos hM hκ hφ, Example419.prefs_cinv hq.le,
    Example419.prefs_qstar, Example419.prefs_c, ← one_mul (κ * M / (1 * _)),
    ← eq_525_iff_526 (ha0 := ha0) (ha1 := ha1) (x := κ * M) hq]
  constructor
  · rintro ⟨-, h⟩
    rw [h]
    simp [Example419.prefs_c]
  · intro h
    refine ⟨?_, ?_⟩
    · rw [eq_525_iff_526 hq] at h
      by_contra hge
      push Not at hge
      have h1 : (φ * M) ^ (1 - a) ≤ φ * M := by
        calc (φ * M) ^ (1 - a) ≤ (φ * M) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge (by linarith)
          _ = φ * M := Real.rpow_one _
      have : 0 ≤ κ * M := mul_nonneg hκ hM.le
      nlinarith
    · rw [h]
      simp [Example419.prefs_c]

/-! ### The case `a = 1/2` and the two-object example -/

/-- Nosal and Rocheteau (2011), p. 113: for `a = 1/2`, `q^(1−a) = √q`. -/
theorem rpow_half (q : ℝ) : q ^ (1 - 1 / 2 : ℝ) = Real.sqrt q := by
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- Nosal and Rocheteau (2011), p. 113: for `a = 1/2`, the threshold is `κ̄ = 1/(4(1 + r))`, so
"`κ M < κ̄`" is the printed `4(1 + r) κ M < 1`. -/
theorem kbar_half (hr : 0 < r) : kbar (1 / 2) r = 1 / (4 * (1 + r)) := by
  have hB : (0 : ℝ) ≤ (1 - 1 / 2) / (1 + r) := div_nonneg (by norm_num) (by linarith)
  rw [kbar, qm, show (1 : ℝ) / (1 / 2) = 2 by norm_num, rpow_half, Real.rpow_two,
    Real.sqrt_sq hB]
  have : (1 : ℝ) + r ≠ 0 := by linarith
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 113: the printed high root
`q_{H} = ((1 + √(1 − 4(1+r)κM))/(2(1+r)))²` (with `x = κ M`). -/
noncomputable def qHf (r x : ℝ) : ℝ := ((1 + Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r))) ^ 2

/-- Nosal and Rocheteau (2011), p. 113: the printed low root
`q_{L} = ((1 − √(1 − 4(1+r)κM))/(2(1+r)))²` (with `x = κ M`). -/
noncomputable def qLf (r x : ℝ) : ℝ := ((1 - Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r))) ^ 2

/-- Nosal and Rocheteau (2011), p. 113: if `4(1 + r) κ M ≤ 1`, the printed `q_{H}` solves (5.26)
with `a = 1/2`, `√q = (1 + r) q + κ M` (for any sign of `κ M`). -/
theorem qHf_spec (hr : 0 < r) {x : ℝ} (hD : 4 * (1 + r) * x ≤ 1) :
    Real.sqrt (qHf r x) = (1 + r) * qHf r x + x := by
  have hd := Real.sqrt_nonneg (1 - 4 * (1 + r) * x)
  have hd2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - 4 * (1 + r) * x)
  have hs : 0 ≤ (1 + Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r)) :=
    div_nonneg (by linarith) (by linarith)
  rw [qHf, Real.sqrt_sq hs]
  have : (1 : ℝ) + r ≠ 0 := by linarith
  field_simp
  nlinarith [hd2]

/-- Nosal and Rocheteau (2011), p. 113: if `0 ≤ κ M` and `4(1 + r) κ M ≤ 1`, the printed `q_{L}`
solves (5.26) with `a = 1/2`. -/
theorem qLf_spec (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) (hD : 4 * (1 + r) * x ≤ 1) :
    Real.sqrt (qLf r x) = (1 + r) * qLf r x + x := by
  have hd2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - 4 * (1 + r) * x)
  have hd1 : Real.sqrt (1 - 4 * (1 + r) * x) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith
  have hs : 0 ≤ (1 - Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r)) :=
    div_nonneg (by linarith) (by linarith)
  rw [qLf, Real.sqrt_sq hs]
  have : (1 : ℝ) + r ≠ 0 := by linarith
  field_simp
  nlinarith [hd2]

/-- Nosal and Rocheteau (2011), p. 113 (T5.10): for `a = 1/2`, `κ M ≥ 0` and
`4(1 + r) κ M ≤ 1`, the nonnegative solutions of (5.26), `√q = (1 + r) q + κ M`, are exactly the
printed `q_{H}` and `q_{L}`. -/
theorem sqrt_root_iff (hr : 0 < r) {x q : ℝ} (hx : 0 ≤ x) (hD : 4 * (1 + r) * x ≤ 1)
    (hq : 0 ≤ q) : Real.sqrt q = (1 + r) * q + x ↔ q = qHf r x ∨ q = qLf r x := by
  constructor
  · intro h
    set s := Real.sqrt q with hs
    have hsq : s ^ 2 = q := Real.sq_sqrt hq
    have hd2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - 4 * (1 + r) * x)
    have key : (2 * (1 + r) * s - 1) ^ 2 = Real.sqrt (1 - 4 * (1 + r) * x) ^ 2 := by
      rw [hd2]
      rw [← hsq] at h
      nlinarith [h]
    have h1 : (1 : ℝ) + r ≠ 0 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp key with k | k
    · left
      rw [qHf, ← hsq]
      congr 1
      field_simp
      linarith
    · right
      rw [qLf, ← hsq]
      congr 1
      field_simp
      linarith
  · rintro (h | h) <;> rw [h]
    · exact qHf_spec hr hD
    · exact qLf_spec hr hx hD

/-- Nosal and Rocheteau (2011), p. 113: for `κ M > 0` and `4(1 + r) κ M < 1`,
`0 < q_{L} < q_{H}`. -/
theorem qLf_pos_lt_qHf (hr : 0 < r) {x : ℝ} (hx : 0 < x) (hD : 4 * (1 + r) * x < 1) :
    0 < qLf r x ∧ qLf r x < qHf r x := by
  have hD0 : 0 < 1 - 4 * (1 + r) * x := by linarith
  have hd := Real.sqrt_pos.mpr hD0
  have hd1 : Real.sqrt (1 - 4 * (1 + r) * x) < 1 := by
    have := Real.sqrt_lt_sqrt hD0.le (by nlinarith : 1 - 4 * (1 + r) * x < 1)
    rwa [Real.sqrt_one] at this
  have h2 : 0 < 2 * (1 + r) := by linarith
  have hm : 0 < (1 - Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r)) :=
    div_pos (by linarith) h2
  refine ⟨by rw [qLf]; positivity, ?_⟩
  rw [qLf, qHf]
  have : (1 - Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r)) <
      (1 + Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r)) :=
    div_lt_div_of_pos_right (by linarith) h2
  exact pow_lt_pow_left₀ this hm.le two_ne_zero

/-- Nosal and Rocheteau (2011), p. 113 (T5.10): for `a = 1/2` and `κ M > 0`, (5.26) has two
positive roots iff `4(1 + r) κ M < 1`. -/
theorem two_roots_iff_half (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    (∃ q₁ q₂, 0 < q₁ ∧ q₁ < q₂ ∧ Real.sqrt q₁ = (1 + r) * q₁ + x ∧
      Real.sqrt q₂ = (1 + r) * q₂ + x) ↔ 4 * (1 + r) * x < 1 := by
  have h := two_roots_iff (a := 1 / 2) (r := r) (by norm_num) (by norm_num) hr hx
  simp only [rpow_half] at h
  rw [h, kbar_half hr, lt_div_iff₀ (by linarith)]
  constructor <;> intro h' <;> linarith

/-- Nosal and Rocheteau (2011), p. 113 (non-vacuity): with `a = 1/2`, `r = 1` and `κ M = 1/16`
there are two monetary steady states. -/
theorem two_roots_instance :
    ∃ q₁ q₂, 0 < q₁ ∧ q₁ < q₂ ∧ Real.sqrt q₁ = (1 + 1) * q₁ + 1 / 16 ∧
      Real.sqrt q₂ = (1 + 1) * q₂ + 1 / 16 :=
  (two_roots_iff_half one_pos (by norm_num)).mpr (by norm_num)

/-- Nosal and Rocheteau (2011), p. 114: a steady-state monetary equilibrium of the example
`u(q) = 2√q`, `c(q) = q`, `σ = 1` (that is, `a = 1/2`) in which an object with `x = κ M` is used
as money: a positive root of `√q = (1 + r) q + x`. -/
def ExistsSS (r x : ℝ) : Prop := ∃ q, 0 < q ∧ Real.sqrt q = (1 + r) * q + x

/-- Nosal and Rocheteau (2011), p. 114: such a steady state exists iff `4(1 + r) κ M ≤ 1` (the
book states the sufficient condition `4(1 + r) κ M < 1`). -/
theorem existsSS_iff (hr : 0 < r) {x : ℝ} : ExistsSS r x ↔ 4 * (1 + r) * x ≤ 1 := by
  constructor
  · rintro ⟨q, hq, h⟩
    have hsq := Real.sq_sqrt hq.le
    have key : (2 * (1 + r) * Real.sqrt q - 1) ^ 2 = 1 - 4 * (1 + r) * x := by
      linear_combination (-4 * (1 + r)) * h + (4 * (1 + r) ^ 2) * hsq
    nlinarith [sq_nonneg (2 * (1 + r) * Real.sqrt q - 1)]
  · intro hD
    refine ⟨qHf r x, ?_, qHf_spec hr hD⟩
    have hd := Real.sqrt_nonneg (1 - 4 * (1 + r) * x)
    have : 0 < (1 + Real.sqrt (1 - 4 * (1 + r) * x)) / (2 * (1 + r)) :=
      div_pos (by linarith) (by linarith)
    rw [qHf]
    positivity

/-- Nosal and Rocheteau (2011), p. 114 (the two-object corollary): if `κ₂ M₂ > κ₁ M₁`, whenever
there is an equilibrium where object 2 is money there is one where object 1 is money. -/
theorem two_objects (hr : 0 < r) {κ₁ M₁ κ₂ M₂ : ℝ} (h : κ₁ * M₁ < κ₂ * M₂)
    (h2 : ExistsSS r (κ₂ * M₂)) : ExistsSS r (κ₁ * M₁) := by
  rw [existsSS_iff hr] at h2 ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), p. 114 ("but the reverse is not true"): with `r = 1`,
`κ₁ M₁ = 1/16 < κ₂ M₂ = 1`, object 1 can be money and object 2 cannot. -/
theorem two_objects_converse_false :
    ∃ r κ₁ M₁ κ₂ M₂ : ℝ, 0 < r ∧ 0 < κ₁ ∧ 0 < M₁ ∧ 0 < κ₂ ∧ 0 < M₂ ∧ κ₁ * M₁ < κ₂ * M₂ ∧
      ExistsSS r (κ₁ * M₁) ∧ ¬ ExistsSS r (κ₂ * M₂) := by
  refine ⟨1, 1 / 16, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, (existsSS_iff one_pos).mpr (by norm_num), ?_⟩
  rw [existsSS_iff one_pos]
  norm_num

/-! ### Comparative statics -/

/-- Nosal and Rocheteau (2011), p. 114 (T5.11): the high steady state strictly decreases in
`κ M`. -/
theorem highRoot_anti (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x x' q q' : ℝ} (hxx : x < x')
    (h : IsHighRoot a r x q) (h' : IsHighRoot a r x' q') : q' < q := by
  by_contra hle
  push Not at hle
  have hm := (qm_pos ha1 hr).le
  have := (net_strictAntiOn ha0 ha1 hr).antitoneOn ⟨hm.trans h.1, h.1⟩ ⟨hm.trans h'.1, h'.1⟩ hle
  rw [h.2, h'.2] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 114 (T5.11): the low steady state strictly increases in
`κ M`. -/
theorem lowRoot_mono (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x x' q q' : ℝ} (hxx : x < x')
    (h : IsLowRoot a r x q) (h' : IsLowRoot a r x' q') : q < q' := by
  by_contra hle
  push Not at hle
  have := (net_strictMonoOn ha0 ha1 hr).monotoneOn ⟨h'.1, h'.2.1⟩ ⟨h.1, h.2.1⟩ hle
  rw [h.2.2, h'.2.2] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 114 (T5.11): `q_{H}^ss` strictly decreases in `κ`. -/
theorem highRoot_anti_kappa (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {κ κ' M q q' : ℝ}
    (hM : 0 < M) (hκ : κ < κ') (h : IsHighRoot a r (κ * M) q) (h' : IsHighRoot a r (κ' * M) q') :
    q' < q :=
  highRoot_anti ha0 ha1 hr (mul_lt_mul_of_pos_right hκ hM) h h'

/-- Nosal and Rocheteau (2011), p. 114 (T5.11, money is not neutral): `q_{H}^ss` strictly
decreases in `M`. -/
theorem highRoot_anti_M (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {κ M M' q q' : ℝ}
    (hκ : 0 < κ) (hM : M < M') (h : IsHighRoot a r (κ * M) q) (h' : IsHighRoot a r (κ * M') q') :
    q' < q :=
  highRoot_anti ha0 ha1 hr (mul_lt_mul_of_pos_left hM hκ) h h'

/-- Nosal and Rocheteau (2011), p. 114 (T5.11): `q_{L}^ss` strictly increases in `κ`. -/
theorem lowRoot_mono_kappa (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {κ κ' M q q' : ℝ}
    (hM : 0 < M) (hκ : κ < κ') (h : IsLowRoot a r (κ * M) q) (h' : IsLowRoot a r (κ' * M) q') :
    q < q' :=
  lowRoot_mono ha0 ha1 hr (mul_lt_mul_of_pos_right hκ hM) h h'

/-- Nosal and Rocheteau (2011), p. 114 (T5.11): `q_{L}^ss` strictly increases in `M`. -/
theorem lowRoot_mono_M (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {κ M M' q q' : ℝ}
    (hκ : 0 < κ) (hM : M < M') (h : IsLowRoot a r (κ * M) q) (h' : IsLowRoot a r (κ * M') q') :
    q < q' :=
  lowRoot_mono ha0 ha1 hr (mul_lt_mul_of_pos_left hM hκ) h h'

/-- Nosal and Rocheteau (2011), p. 113: for `κ M < κ̄` the low root lies strictly below `q_{m}`. -/
theorem lowRoot_lt_qm (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x q : ℝ} (hxk : x < kbar a r)
    (h : IsLowRoot a r x q) : q < qm a r := by
  refine lt_of_le_of_ne h.2.1 (fun he => ?_)
  have := h.2.2
  rw [he, net_qm ha0 ha1 hr] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 113: for `κ M < κ̄` the high root lies strictly above `q_{m}`. -/
theorem qm_lt_highRoot (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x q : ℝ} (hxk : x < kbar a r)
    (h : IsHighRoot a r x q) : qm a r < q := by
  refine lt_of_le_of_ne h.1 (fun he => ?_)
  have := h.2
  rw [← he, net_qm ha0 ha1 hr] at this
  linarith

/-! ### Dynamics (5.27) -/

/-- Nosal and Rocheteau (2011), p. 114, eq. (5.27): the right side
`G(q_{t+1}) = β q_{t+1}^(1−a) − β κ M` (with `x = κ M`). -/
noncomputable def G (a β x q : ℝ) : ℝ := β * q ^ (1 - a) - β * x

/-- Nosal and Rocheteau (2011), p. 114, eq. (5.27): in the example (`σ = 1`), multiplying (5.24)
by `M` gives (5.27) in `q = φ M`, as long as `q_{t+1} < q* = 1`. -/
theorem eq_527 (ha0 : 0 < a) (ha1 : a < 1) {β κ M φ1 : ℝ} (hM : 0 < M) (hφ1 : 0 < φ1)
    (hlt : φ1 * M < 1) :
    (Gamma (Example419.prefs a ha0 ha1) β 1 M φ1 - β * κ) * M = G a β (κ * M) (φ1 * M) := by
  have hS := Example419.prefs_smooth (a := a) (ha0 := ha0) (ha1 := ha1)
  have hq : 0 < φ1 * M := mul_pos hφ1 hM
  have hc : φ1 * M < (Example419.prefs a ha0 ha1).c (Example419.prefs a ha0 ha1).qstar := by
    rw [Example419.prefs_qstar, Example419.prefs_c]; exact hlt
  rw [Gamma_of_lt hS hq hc, Example419.prefs_cinv hq.le, Example419.prefs_ratio hq, G]
  have hsplit : (φ1 * M) ^ (1 - a) = (φ1 * M) * (φ1 * M) ^ (-a) := by
    rw [show (1 : ℝ) - a = 1 + -a by ring, Real.rpow_add hq, Real.rpow_one]
  rw [hsplit]
  ring

/-- Nosal and Rocheteau (2011), pp. 113–114, eqs. (5.24) and (5.27): for prices with
`0 < φ_t M < 1` the solutions of (5.24) are exactly the paths `q_t = φ_t M` of (5.27). -/
theorem isPortPath_iff_527 (ha0 : 0 < a) (ha1 : a < 1) {β κ M : ℝ} (hM : 0 < M) {φ : ℕ → ℝ}
    (hφ : ∀ t, 0 < φ t ∧ φ t * M < 1) :
    IsPortPath (Example419.prefs a ha0 ha1) β 1 κ M φ ↔
      IsPath (G a β (κ * M)) (fun t => φ t * M) := by
  constructor
  · intro h t
    rw [← eq_527 ha0 ha1 hM (hφ (t + 1)).1 (hφ (t + 1)).2, ← (h t).2]
  · intro h t
    refine ⟨(hφ t).1.le, ?_⟩
    have := h t
    rw [← eq_527 ha0 ha1 hM (hφ (t + 1)).1 (hφ (t + 1)).2] at this
    exact mul_right_cancel₀ hM.ne' this

/-- Nosal and Rocheteau (2011), p. 114: `β (1 + r) = 1` with `r = β⁻¹ − 1`. -/
theorem beta_mul_one_add_rate {β : ℝ} (hβ0 : 0 < β) : β * (1 + Env.rate β) = 1 := by
  rw [Env.rate]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 114: `G(q) − q = β (N(q) − κ M)`, so the fixed points of (5.27)
are the roots of (5.26). -/
theorem G_sub_self {β x q : ℝ} (hβ0 : 0 < β) : G a β x q - q = β * (net a (Env.rate β) q - x) := by
  have := beta_mul_one_add_rate hβ0
  unfold G net
  linear_combination q * this

/-- Nosal and Rocheteau (2011), p. 114: `G` is strictly increasing on `[0, ∞)`. -/
theorem G_strictMonoOn (ha1 : a < 1) {β x : ℝ} (hβ0 : 0 < β) :
    StrictMonoOn (G a β x) (Set.Ici 0) := by
  intro q (hq : 0 ≤ q) q' _ hlt
  have := Real.rpow_lt_rpow hq hlt (by linarith : (0 : ℝ) < 1 - a)
  unfold G
  nlinarith

/-- Nosal and Rocheteau (2011), p. 114: `G` is continuous. -/
theorem G_continuous (ha1 : a < 1) {β x : ℝ} : Continuous (G a β x) :=
  (continuous_const.mul (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 1 - a))).sub
    continuous_const

/-- Nosal and Rocheteau (2011), p. 114, Fig. 5.5: `G(0) = −β κ M`. -/
theorem G_zero (ha1 : a < 1) {β x : ℝ} : G a β x 0 = -(β * x) := by
  simp [G, Real.zero_rpow (by linarith : (1 - a) ≠ 0)]

/-- Nosal and Rocheteau (2011), p. 114: `G'(q) = β (1 − a) q^(−a)` for `q > 0`. -/
theorem hasDerivAt_G {β x q : ℝ} (hq : 0 < q) :
    HasDerivAt (G a β x) (β * (1 - a) * q ^ (-a)) q := by
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl hq.ne')).const_mul β).sub_const
    (β * x)
  rw [show (1 : ℝ) - a - 1 = -a by ring] at h
  change HasDerivAt (fun y => β * y ^ (1 - a) - β * x) _ q
  convert h using 1
  ring

/-- Nosal and Rocheteau (2011), p. 114: `(1 − a) q_{m}^(−a) = 1 + r`. -/
theorem one_sub_mul_qm_rpow (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) :
    (1 - a) * qm a r ^ (-a) = 1 + r := by
  rw [Real.rpow_neg (qm_pos ha1 hr).le, qm_rpow ha0 ha1 hr]
  have : (1 : ℝ) - a ≠ 0 := by linarith
  field_simp

/-- Nosal and Rocheteau (2011), p. 114 (T5.12): `G'(q) > 1` below the peak `q_{m}`; in particular
`G'(q_{L}) > 1`. -/
theorem one_lt_deriv_G_low (ha0 : 0 < a) (ha1 : a < 1) {β q : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hq : 0 < q) (hqm : q < qm a (Env.rate β)) : 1 < β * (1 - a) * q ^ (-a) := by
  have hr := Env.rate_pos hβ0 hβ1
  have h1 := Real.rpow_lt_rpow_of_neg hq hqm (by linarith : -a < 0)
  have h2 := one_sub_mul_qm_rpow ha0 ha1 hr
  have h3 := beta_mul_one_add_rate hβ0
  have : (1 - a) * qm a (Env.rate β) ^ (-a) < (1 - a) * q ^ (-a) :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  nlinarith

/-- Nosal and Rocheteau (2011), p. 114 (T5.12): `G'(q) < 1` above the peak `q_{m}`; in particular
`G'(q_{H}) < 1`. -/
theorem deriv_G_high_lt_one (ha0 : 0 < a) (ha1 : a < 1) {β q : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hqm : qm a (Env.rate β) < q) : β * (1 - a) * q ^ (-a) < 1 := by
  have hr := Env.rate_pos hβ0 hβ1
  have h1 := Real.rpow_lt_rpow_of_neg (qm_pos ha1 hr) hqm (by linarith : -a < 0)
  have h2 := one_sub_mul_qm_rpow ha0 ha1 hr
  have h3 := beta_mul_one_add_rate hβ0
  have : (1 - a) * q ^ (-a) < (1 - a) * qm a (Env.rate β) ^ (-a) :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  nlinarith

/-- Nosal and Rocheteau (2011), p. 114: `N < κ M` strictly below the low root. -/
theorem net_lt_of_lt_low (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x qL q : ℝ}
    (hL : IsLowRoot a r x qL) (hq : 0 ≤ q) (hlt : q < qL) : net a r q < x := by
  have := (net_strictMonoOn ha0 ha1 hr) ⟨hq, (hlt.trans_le hL.2.1).le⟩ ⟨hL.1, hL.2.1⟩ hlt
  rwa [hL.2.2] at this

/-- Nosal and Rocheteau (2011), p. 114: `N < κ M` strictly above the high root. -/
theorem net_lt_of_gt_high (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x qH q : ℝ}
    (hH : IsHighRoot a r x qH) (hlt : qH < q) : net a r q < x := by
  have hm := (qm_pos ha1 hr).le
  have := (net_strictAntiOn ha0 ha1 hr) ⟨hm.trans hH.1, hH.1⟩
    ⟨(hm.trans hH.1).trans hlt.le, hH.1.trans hlt.le⟩ hlt
  rwa [hH.2] at this

/-- Nosal and Rocheteau (2011), p. 114: `N ≥ κ M` between the roots. -/
theorem le_net_of_mem (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x qL qH q : ℝ}
    (hL : IsLowRoot a r x qL) (hH : IsHighRoot a r x qH) (h1 : qL ≤ q) (h2 : q ≤ qH) :
    x ≤ net a r q := by
  have hq : 0 ≤ q := hL.1.trans h1
  rcases le_total q (qm a r) with hm | hm
  · have := (net_strictMonoOn ha0 ha1 hr).monotoneOn ⟨hL.1, hL.2.1⟩ ⟨hq, hm⟩ h1
    rwa [hL.2.2] at this
  · have := (net_strictAntiOn ha0 ha1 hr).antitoneOn ⟨hq, hm⟩ ⟨hq.trans h2, hm.trans h2⟩ h2
    rwa [hH.2] at this

/-- Nosal and Rocheteau (2011), p. 114: `N > κ M` strictly between the roots. -/
theorem lt_net_of_mem (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x qL qH q : ℝ}
    (hL : IsLowRoot a r x qL) (hH : IsHighRoot a r x qH) (h1 : qL < q) (h2 : q < qH) :
    x < net a r q := by
  have hq : 0 ≤ q := hL.1.trans h1.le
  rcases le_total q (qm a r) with hm | hm
  · have := (net_strictMonoOn ha0 ha1 hr) ⟨hL.1, hL.2.1⟩ ⟨hq, hm⟩ h1
    rwa [hL.2.2] at this
  · have := (net_strictAntiOn ha0 ha1 hr) ⟨hq, hm⟩ ⟨hq.trans h2.le, hm.trans h2.le⟩ h2
    rwa [hH.2] at this

/-- Nosal and Rocheteau (2011), p. 114: the roots of (5.26) are fixed points of (5.27). -/
theorem G_root {β x q : ℝ} (hβ0 : 0 < β) (h : net a (Env.rate β) q = x) : G a β x q = q := by
  have := G_sub_self (a := a) (x := x) (q := q) hβ0
  rw [h, sub_self, mul_zero] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 114: the limit of a convergent path of (5.27) is a fixed
point. -/
theorem limit_fixed (ha1 : a < 1) {β x L : ℝ} {p : ℕ → ℝ} (hp : IsPath (G a β x) p)
    (hL : Tendsto p atTop (𝓝 L)) : G a β x L = L := by
  have hshift : Tendsto (fun t => p (t + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have hG : Tendsto (fun t => G a β x (p (t + 1))) atTop (𝓝 (G a β x L)) :=
    ((G_continuous ha1).tendsto L).comp hshift
  exact (tendsto_nhds_unique hL (hG.congr (fun t => (hp t).symm))).symm

/-- Nosal and Rocheteau (2011), p. 114, Fig. 5.5 (T5.12): for `0 < κ M < κ̄`, every nonnegative
path of (5.27) with `q_0 < q_{H}` converges to the low steady state `q_{L}`. -/
theorem tendsto_lowRoot (ha0 : 0 < a) (ha1 : a < 1) {β x qL qH : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hx : 0 < x) (hL : IsLowRoot a (Env.rate β) x qL)
    (hH : IsHighRoot a (Env.rate β) x qH) {p : ℕ → ℝ} (hp : IsPath (G a β x) p)
    (hnn : ∀ t, 0 ≤ p t) (h0 : p 0 < qH) : Tendsto p atTop (𝓝 qL) := by
  have hr := Env.rate_pos hβ0 hβ1
  have hGL := G_root hβ0 hL.2.2
  have hGH := G_root hβ0 hH.2
  have hmono := G_strictMonoOn (x := x) ha1 hβ0
  have hLH : qL ≤ qH := hL.2.1.trans hH.1
  rcases le_or_gt qL (p 0) with hA | hB
  · -- the path decreases to `q_L`
    have hall : ∀ t, qL ≤ p t ∧ p t < qH := by
      intro t
      induction t with
      | zero => exact ⟨hA, h0⟩
      | succ n ih =>
        refine ⟨?_, ?_⟩
        · by_contra hlt
          push Not at hlt
          have := hmono (Set.mem_Ici.mpr (hnn (n + 1))) (Set.mem_Ici.mpr hL.1) hlt
          rw [hGL, ← hp n] at this
          linarith [ih.1]
        · by_contra hge
          push Not at hge
          have := hmono.monotoneOn (Set.mem_Ici.mpr (hL.1.trans hLH)) (Set.mem_Ici.mpr (hnn _)) hge
          rw [hGH, ← hp n] at this
          linarith [ih.2]
    have hanti : Antitone p := antitone_nat_of_succ_le (fun t => by
      have h1 := le_net_of_mem ha0 ha1 hr hL hH (hall (t + 1)).1 (hall (t + 1)).2.le
      have h2 := G_sub_self (a := a) (x := x) (q := p (t + 1)) hβ0
      rw [← hp t] at h2
      nlinarith)
    have hbdd : BddBelow (Set.range p) := ⟨qL, by rintro _ ⟨t, rfl⟩; exact (hall t).1⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ t, p t
    have hL1 : qL ≤ L := le_ciInf (fun t => (hall t).1)
    have hL2 : L < qH := (ciInf_le hbdd 0).trans_lt h0
    have hfix := limit_fixed ha1 hp hlim
    have hnet : net a (Env.rate β) L = x := by
      have := G_sub_self (a := a) (x := x) (q := L) hβ0
      rw [hfix, sub_self] at this
      have : net a (Env.rate β) L - x = 0 := by
        rcases mul_eq_zero.mp this.symm with h | h
        · exact absurd h hβ0.ne'
        · exact h
      linarith
    rcases hL1.lt_or_eq with hlt | heq
    · exact absurd hnet (lt_net_of_mem ha0 ha1 hr hL hH hlt hL2).ne'
    · rw [heq]; exact hlim
  · -- the path increases to `q_L`
    have hall : ∀ t, p t ≤ qL := by
      intro t
      induction t with
      | zero => exact hB.le
      | succ n ih =>
        by_contra hlt
        push Not at hlt
        have := hmono (Set.mem_Ici.mpr hL.1) (Set.mem_Ici.mpr (hnn _)) hlt
        rw [hGL, ← hp n] at this
        linarith
    have hmon : Monotone p := monotone_nat_of_le_succ (fun t => by
      have h1 : net a (Env.rate β) (p (t + 1)) ≤ x := by
        rcases (hall (t + 1)).lt_or_eq with hlt | heq
        · exact (net_lt_of_lt_low ha0 ha1 hr hL (hnn _) hlt).le
        · rw [heq]; exact hL.2.2.le
      have h2 := G_sub_self (a := a) (x := x) (q := p (t + 1)) hβ0
      rw [← hp t] at h2
      nlinarith)
    have hp1 : 0 < p 1 := by
      refine lt_of_le_of_ne (hnn 1) (fun he => ?_)
      have := hp 0
      rw [← he, G_zero ha1] at this
      have := hnn 0
      nlinarith [mul_pos hβ0 hx]
    have hbdd : BddAbove (Set.range p) := ⟨qL, by rintro _ ⟨t, rfl⟩; exact hall t⟩
    have hlim := tendsto_atTop_ciSup hmon hbdd
    set L := ⨆ t, p t
    have hL1 : L ≤ qL := ciSup_le hall
    have hL0 : 0 < L := hp1.trans_le (le_ciSup hbdd 1)
    have hfix := limit_fixed ha1 hp hlim
    have hnet : net a (Env.rate β) L = x := by
      have := G_sub_self (a := a) (x := x) (q := L) hβ0
      rw [hfix, sub_self] at this
      have : net a (Env.rate β) L - x = 0 := by
        rcases mul_eq_zero.mp this.symm with h | h
        · exact absurd h hβ0.ne'
        · exact h
      linarith
    rcases hL1.lt_or_eq with hlt | heq
    · exact absurd hnet (net_lt_of_lt_low ha0 ha1 hr hL hL0.le hlt).ne
    · rw [heq] at hlim; exact hlim

/-- Nosal and Rocheteau (2011), p. 114, Fig. 5.5 (T5.12, a continuum of equilibria): for
`0 < κ M < κ̄`, every `q_0 ∈ (0, q_{H})` starts a path of (5.27) with values in `(0, q_{H})`. -/
theorem exists_path (ha1 : a < 1) {β x qH : ℝ} (hβ0 : 0 < β) (hx : 0 < x)
    (hH : IsHighRoot a (Env.rate β) x qH) (hqH : 0 < qH) {y : ℝ} (hy : y ∈ Set.Ioo 0 qH) :
    ∃ p : ℕ → ℝ, p 0 = y ∧ IsPath (G a β x) p ∧ ∀ t, p t ∈ Set.Ioo 0 qH := by
  have hGH := G_root hβ0 hH.2
  have hpre : ∀ w : Set.Ioo 0 qH, ∃ v : Set.Ioo 0 qH, G a β x v = w := by
    intro w
    have himg := intermediate_value_Ioo hqH.le (G_continuous (β := β) (x := x) ha1).continuousOn
    rw [G_zero ha1, hGH] at himg
    have hw : (w : ℝ) ∈ Set.Ioo (-(β * x)) qH := ⟨by linarith [w.2.1, mul_pos hβ0 hx], w.2.2⟩
    obtain ⟨v, hv, hvw⟩ := himg hw
    exact ⟨⟨v, hv⟩, hvw⟩
  choose f hf using hpre
  refine ⟨fun n => (f^[n] ⟨y, hy⟩ : Set.Ioo 0 qH), rfl, fun t => ?_,
    fun t => (f^[t] ⟨y, hy⟩).2⟩
  change ((f^[t] ⟨y, hy⟩ : Set.Ioo 0 qH) : ℝ) = G a β x (f^[t + 1] ⟨y, hy⟩)
  rw [Function.iterate_succ_apply', hf]

/-- Nosal and Rocheteau (2011), p. 114, Fig. 5.5 (T5.12): for `0 < κ M < κ̄`, a nonnegative path of
(5.27) starting above `q_{H}` is strictly increasing and unbounded (core
`PhaseLine.path_unbounded_of_above`). -/
theorem unbounded_of_gt_high (ha0 : 0 < a) (ha1 : a < 1) {β x qH : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hH : IsHighRoot a (Env.rate β) x qH) {p : ℕ → ℝ} (hp : IsPath (G a β x) p)
    (hnn : ∀ t, 0 ≤ p t) (h0 : qH < p 0) : StrictMono p ∧ Tendsto p atTop atTop := by
  have hr := Env.rate_pos hβ0 hβ1
  have hGH := G_root hβ0 hH.2
  have hqH : 0 ≤ qH := (qm_pos ha1 hr).le.trans hH.1
  refine path_unbounded_of_above (xss := qH) (fun y hy => ?_) (fun y hy => ?_)
    (G_continuous ha1).continuousOn hp hnn h0
  · have := (G_strictMonoOn (x := x) ha1 hβ0).monotoneOn (Set.mem_Ici.mpr hy.1)
      (Set.mem_Ici.mpr hqH) hy.2
    rwa [hGH] at this
  · have h1 := net_lt_of_gt_high ha0 ha1 hr hH hy
    have h2 := G_sub_self (a := a) (x := x) (q := y) hβ0
    nlinarith

/-- Nosal and Rocheteau (2011), p. 114, Fig. 5.5 (T5.12): for `0 < κ M < κ̄`, a nonnegative path
of (5.27) converges to the high steady state `q_{H}` iff it is the stationary path `q_t = q_{H}`. -/
theorem tendsto_highRoot_iff (ha0 : 0 < a) (ha1 : a < 1) {β x qL qH : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hx : 0 < x) (hxk : x < kbar a (Env.rate β))
    (hL : IsLowRoot a (Env.rate β) x qL) (hH : IsHighRoot a (Env.rate β) x qH) {p : ℕ → ℝ}
    (hp : IsPath (G a β x) p) (hnn : ∀ t, 0 ≤ p t) :
    Tendsto p atTop (𝓝 qH) ↔ ∀ t, p t = qH := by
  have hr := Env.rate_pos hβ0 hβ1
  have hGH := G_root hβ0 hH.2
  have hqLH : qL < qH := (lowRoot_lt_qm ha0 ha1 hr hxk hL).trans_le hH.1
  have hqH : 0 ≤ qH := hL.1.trans hqLH.le
  constructor
  · intro hlim
    rcases lt_trichotomy (p 0) qH with hlt | heq | hgt
    · have := tendsto_nhds_unique (tendsto_lowRoot ha0 ha1 hβ0 hβ1 hx hL hH hp hnn hlt) hlim
      linarith
    · intro t
      induction t with
      | zero => exact heq
      | succ n ih =>
        have := hp n
        rw [ih, ← hGH] at this
        exact ((G_strictMonoOn (x := x) ha1 hβ0).injOn (Set.mem_Ici.mpr (hnn _))
          (Set.mem_Ici.mpr hqH) this.symm)
    · exact absurd (unbounded_of_gt_high ha0 ha1 hβ0 hβ1 hH hp hnn hgt).2
        (not_tendsto_atTop_of_tendsto_nhds hlim)
  · intro h
    rw [show p = fun _ => qH from funext h]
    exact tendsto_const_nhds

/-! ### Commodity money, `κ < 0` -/

/-- Nosal and Rocheteau (2011), pp. 114–115 (T5.13): for `κ M < 0`, (5.26) has a unique positive
root. -/
theorem commodity_root (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) {x : ℝ} (hx : x < 0) :
    ∃! q, 0 < q ∧ net a r q = x := by
  set N := 1 + -x / r with hN
  have hN1 : 1 ≤ N := by
    have : 0 ≤ -x / r := div_nonneg (by linarith) hr.le
    linarith
  have hnetN : net a r N < x := by
    have h1 : N ^ (1 - a) ≤ N := by
      calc N ^ (1 - a) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N := Real.rpow_one N
    have h2 : r * N = r + -x := by rw [hN]; field_simp
    unfold net
    nlinarith
  have hmem : x ∈ Set.Ioo (net a r N) (net a r 0) := by
    rw [net_zero ha1]; exact ⟨hnetN, hx⟩
  obtain ⟨q, hq, hqx⟩ := intermediate_value_Ioo' (by linarith : (0 : ℝ) ≤ N)
    (net_continuous ha1).continuousOn hmem
  refine ⟨q, ⟨hq.1, hqx⟩, fun q' ⟨hq', hq'x⟩ => ?_⟩
  by_contra hne
  have key : ∀ y z : ℝ, 0 < y → y < z → net a r y = x → net a r z = x → False := by
    intro y z hy hyz ey ez
    have := chord_lt (net_strictConcaveOn (r := r) ha0 ha1) le_rfl hy hyz
    rw [net_zero ha1, ey, ez, mul_zero, zero_add] at this
    have hw : 0 < (y - 0) / (z - 0) := div_pos (by linarith) (by linarith)
    have hw1 : (y - 0) / (z - 0) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact key q' q hq' h hq'x hqx
  · exact key q q' hq.1 h hqx hq'x

/-- Nosal and Rocheteau (2011), p. 115: for `κ M < 0` and `q_{c}` the root of (5.26), `N > κ M` on
`[0, q_{c})`. -/
theorem commodity_lt_net (ha0 : 0 < a) (ha1 : a < 1) {x qc q : ℝ} (hx : x < 0)
    (hc : 0 < qc ∧ net a r qc = x) (hq : 0 ≤ q) (hlt : q < qc) : x < net a r q := by
  rcases hq.lt_or_eq with hq0 | hq0
  · have := chord_lt (net_strictConcaveOn (r := r) ha0 ha1) le_rfl hq0 hlt
    rw [net_zero ha1, hc.2, mul_zero, zero_add] at this
    have hw : 0 < (q - 0) / (qc - 0) := div_pos (by linarith) (by linarith)
    have hw1 : (q - 0) / (qc - 0) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  · rw [← hq0, net_zero ha1]; exact hx

/-- Nosal and Rocheteau (2011), p. 115: for `κ M < 0`, `N < κ M` above the root `q_{c}`. -/
theorem commodity_net_lt (ha0 : 0 < a) (ha1 : a < 1) {x qc q : ℝ} (hx : x < 0)
    (hc : 0 < qc ∧ net a r qc = x) (hlt : qc < q) : net a r q < x := by
  have := chord_lt (net_strictConcaveOn (r := r) ha0 ha1) le_rfl hc.1 hlt
  rw [net_zero ha1, hc.2, mul_zero, zero_add] at this
  have hw : 0 < (qc - 0) / (q - 0) := div_pos (by linarith [hc.1]) (by linarith [hc.1])
  have hw1 : (qc - 0) / (q - 0) < 1 := by rw [div_lt_one (by linarith [hc.1])]; linarith
  by_contra hge
  push Not at hge
  nlinarith

/-- Nosal and Rocheteau (2011), p. 115: the commodity-money steady state lies below `q* = 1`
(so (5.27) is the relevant branch of (5.24)) iff `−κ M < r`. -/
theorem commodity_root_lt_one (ha0 : 0 < a) (ha1 : a < 1) {x qc : ℝ} (hx : x < 0)
    (hc : 0 < qc ∧ net a r qc = x) : qc < 1 ↔ -x < r := by
  constructor
  · intro h
    have := commodity_net_lt ha0 ha1 hx hc h
    rw [net_one] at this
    linarith
  · intro h
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with hlt | heq
    · have := commodity_lt_net ha0 ha1 hx hc zero_le_one hlt
      rw [net_one] at this
      linarith
    · have := hc.2
      rw [← heq, net_one] at this
      linarith

/-- Nosal and Rocheteau (2011), p. 115 (T5.13): for `κ M < 0`, the unique bounded nonnegative path
of (5.27) is the stationary one, `q_t = q_{c}`. -/
theorem commodity_unique_path (ha0 : 0 < a) (ha1 : a < 1) {β x qc : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hx : x < 0) (hc : 0 < qc ∧ net a (Env.rate β) qc = x) {p : ℕ → ℝ}
    (hp : IsPath (G a β x) p) (hnn : ∀ t, 0 ≤ p t) (hB : ∃ B, ∀ t, p t ≤ B) (t : ℕ) :
    p t = qc := by
  have hr := Env.rate_pos hβ0 hβ1
  have hGc := G_root hβ0 hc.2
  have hmono := G_strictMonoOn (x := x) ha1 hβ0
  set p' : ℕ → ℝ := fun s => p (t + s) with hp'
  have hp'path : IsPath (G a β x) p' := fun s => by
    simp only [hp']
    rw [show t + (s + 1) = t + s + 1 by ring]
    exact hp (t + s)
  have hnn' : ∀ s, 0 ≤ p' s := fun s => hnn _
  have h0 : p' 0 = p t := by simp [hp']
  rw [← h0]
  rcases lt_trichotomy (p' 0) qc with hlt | heq | hgt
  · exfalso
    have hall : ∀ s, p' s < qc := by
      intro s
      induction s with
      | zero => exact hlt
      | succ n ih =>
        by_contra hge
        push Not at hge
        have := hmono.monotoneOn (Set.mem_Ici.mpr hc.1.le) (Set.mem_Ici.mpr (hnn' _)) hge
        rw [hGc, ← hp'path n] at this
        linarith
    have hanti : Antitone p' := antitone_nat_of_succ_le (fun s => by
      have h1 := commodity_lt_net ha0 ha1 hx hc (hnn' (s + 1)) (hall (s + 1))
      have h2 := G_sub_self (a := a) (x := x) (q := p' (s + 1)) hβ0
      rw [← hp'path s] at h2
      nlinarith)
    have hbdd : BddBelow (Set.range p') := ⟨0, by rintro _ ⟨s, rfl⟩; exact hnn' s⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ s, p' s
    have hL0 : 0 ≤ L := le_ciInf hnn'
    have hL1 : L < qc := (ciInf_le hbdd 0).trans_lt hlt
    have hfix := limit_fixed ha1 hp'path hlim
    have h1 := commodity_lt_net ha0 ha1 hx hc hL0 hL1
    have h2 := G_sub_self (a := a) (x := x) (q := L) hβ0
    rw [hfix, sub_self] at h2
    nlinarith
  · exact heq
  · exfalso
    obtain ⟨B, hB⟩ := hB
    have hu := (path_unbounded_of_above (xss := qc) (fun y hy => by
        have := hmono.monotoneOn (Set.mem_Ici.mpr hy.1) (Set.mem_Ici.mpr hc.1.le) hy.2
        rwa [hGc] at this) (fun y hy => by
        have h1 := commodity_net_lt ha0 ha1 hx hc hy
        have h2 := G_sub_self (a := a) (x := x) (q := y) hβ0
        nlinarith) (G_continuous ha1).continuousOn hp'path hnn' hgt).2
    obtain ⟨s, hs⟩ := (hu.eventually_gt_atTop B).exists
    exact absurd (hB (t + s)) (not_le.mpr hs)

/-! ### The printed error: "`a < 1`" must be `0 < a < 1` -/

/-- Nosal and Rocheteau (2011), p. 113 (printed error): for `a ≤ 0` the left side of (5.26) is
convex, so `N` is convex. -/
theorem net_convexOn_of_nonpos (ha : a ≤ 0) : ConvexOn ℝ (Set.Ici 0) (net a r) := by
  have h1 := convexOn_rpow (p := 1 - a) (by linarith)
  refine ⟨h1.1, fun x hx y hy s t hs ht hst => ?_⟩
  have := h1.2 hx hy hs ht hst
  simp only [net, smul_eq_mul] at this ⊢
  have hlin : (1 + r) * (s * x + t * y) = s * ((1 + r) * x) + t * ((1 + r) * y) := by ring
  nlinarith [hlin]

/-- Nosal and Rocheteau (2011), p. 113 (printed error, correction row): for `a ≤ 0` and any
`κ M > 0`, (5.26) never has two positive roots, so "if `κ` is below a threshold, then there are
two solutions" fails for the printed range `a < 1`. -/
theorem printed_at_most_one_root (ha : a ≤ 0) {x q₁ q₂ : ℝ} (hx : 0 < x) (h1 : 0 < q₁)
    (h12 : q₁ < q₂) (e1 : q₁ ^ (1 - a) = (1 + r) * q₁ + x)
    (e2 : q₂ ^ (1 - a) = (1 + r) * q₂ + x) : False := by
  rw [eq_526_iff] at e1 e2
  have := le_chord (net_convexOn_of_nonpos (r := r) ha) le_rfl h1 h12
  have h0 : net a r 0 = 0 := by
    simp [net, Real.zero_rpow (by linarith : (1 - a) ≠ 0)]
  rw [h0, e1, e2, mul_zero, zero_add] at this
  have hw1 : (q₁ - 0) / (q₂ - 0) < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith

/-- Nosal and Rocheteau (2011), p. 113 (printed error): for `a = 0`, (5.26) reads
`q = (1 + r) q + κ M` and has no positive root when `κ M > 0`. -/
theorem printed_a_zero_no_root {x q : ℝ} (hr : 0 < r) (hx : 0 < x) (hq : 0 < q) :
    q ^ (1 - 0 : ℝ) ≠ (1 + r) * q + x := by
  rw [sub_zero, Real.rpow_one]
  intro h
  nlinarith

/-- Nosal and Rocheteau (2011), p. 113 (printed error): for `a = 0`, `u(q) = q` is not strictly
concave. -/
theorem printed_a_zero_not_strictConcave :
    ¬ StrictConcaveOn ℝ (Set.Ici 0) (fun q : ℝ => q ^ (1 - 0 : ℝ)) := by
  intro h
  have := h.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_two) two_ne_zero.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  norm_num at this

/-- Nosal and Rocheteau (2011), p. 113 (printed error): for `a = −1`, the left side of (5.26),
`q^(1−a) = q²`, is not concave ("the left side is a strictly concave function" fails). -/
theorem printed_a_neg_one_not_concave :
    ¬ ConcaveOn ℝ (Set.Ici 0) (fun q : ℝ => q ^ (1 - (-1) : ℝ)) := by
  intro h
  have := h.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_two)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show (1 : ℝ) - (-1) = 2 by norm_num, Real.rpow_two] at this
  norm_num at this

end NosalRocheteau.PropertiesOfMoney.PortabilityExample
