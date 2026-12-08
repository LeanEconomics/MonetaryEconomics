import NREnvironment.Bargaining
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Investors' valuations in an over-the-counter market

Nosal and Rocheteau (2011), Chapter 12 "Liquidity and Trading Frictions", Sections 12.1–12.2,
pp. 318–323, eqs. (12.1)–(12.14).

Investors of productivity type `i ∈ ι` (a finite type; the book writes `{1, …, I}`) hold capital
`k ≥ 0` producing `f_i(k)`; types are redrawn at Poisson rate `δ` from `π`; investors meet dealers
at rate `σ` and dealers trade in a competitive interdealer market at price `p`; dealers have
bargaining power `θ ∈ [0, 1]`; the discount rate is `r > 0`. The flow Bellman equation (12.1) is
taken as the definition of the value functions (`Bellman121`).

* **Nash bargaining with transferable utility (12.5)–(12.7).** For every `θ ∈ [0, 1]` the feasible
  terms `(k', φ)` maximising `[V_i(k') − V_i(k) − p(k' − k) − φ]^(1−θ) φ^θ` are exactly those with
  `k'` maximising `V_i(k') − pk'` and `φ = θ × surplus` (`nash_isMax_iff`), using the core surplus
  split `NosalRocheteau.Environment.Bargaining.split_le_and_eq_iff`.
* **(12.8) and payoff equivalence.** With the Nash fee, (12.1) is (12.8), which is (12.1) with
  contact rate `σ(1 − θ)` and no fee (`bellman121_iff_bellman128`, `bellman128_iff_fee_zero`).
* **Closed form (12.9)–(12.12).** (12.8) is (12.9) (`bellman128_iff_sys129`); for every `k` the
  linear system (12.9) has the unique solution (12.11) with `f̄_i` of (12.12) (`sys129_iff`,
  `sum_sys129`). Given maximisers of `f̄_i − rpk` the value function exists and is unique
  (`value_exists`, `value_unique`); it is strictly concave and continuous
  (`closedV_strictConcaveOn`).
* **(12.13)–(12.14).** `k'` maximises `V_i − pk'` iff it maximises `f̄_i − rpk'`
  (`closedV_isMaxOn_iff`); `f̄_i` is strictly concave (`fbar_strictConcaveOn`) so the maximiser is
  unique (`isMaxOn_unique`); the fee is (12.14) (`fee_eq_1214`); `f̄_i → f_i` as `σ → ∞` if `θ < 1`
  (`tendsto_fbar_sigma`).
* **Interior demand.** With derivatives and Inada conditions (`SmoothTech`), `k_i = f̄_i'⁻¹(rp)`
  is the unique maximiser, positive, strictly decreasing and continuous in `p`
  (`demand_isMaxOn`, `demand_unique`, `demand_strictAntiOn`, `demand_continuousOn`).
* **Instances.** Cobb–Douglas `f_i(k) = A_i k^α`, `0 < α < 1`, is a `SmoothTech`
  (`cobbDouglasSmooth`); uniform type probabilities give an `Econ` (`uniformEcon`).

The state space printed on p. 323 as `ℝ₊ × {0, …, I}` should be `ℝ₊ × {1, …, I}` (cosmetic; here
the types are `ι` throughout).
-/

namespace NosalRocheteau.OTCMarkets.Valuation

open Filter Topology NosalRocheteau.Environment.Bargaining

/-! ### The environment (Section 12.1) -/

variable (ι : Type*) [Fintype ι]

/-- Nosal and Rocheteau (2011), Section 12.1, p. 319: the economy: discount rate `r > 0`, the
arrival rate `δ > 0` of productivity shocks and the type distribution `π_j > 0`, `Σ π_j = 1`. -/
structure Econ where
  r : ℝ
  δ : ℝ
  π : ι → ℝ
  r_pos : 0 < r
  δ_pos : 0 < δ
  π_pos : ∀ i, 0 < π i
  π_sum : ∑ i, π i = 1

/-- Nosal and Rocheteau (2011), Section 12.1, p. 319: the technologies `f_i`, strictly increasing,
strictly concave and continuous on `[0, ∞)` (the book also assumes `C²`; derivatives are the
separate mixin `SmoothTech`). -/
structure Tech where
  f : ι → ℝ → ℝ
  mono : ∀ i, StrictMonoOn (f i) (Set.Ici 0)
  concave : ∀ i, StrictConcaveOn ℝ (Set.Ici 0) (f i)
  cont : ∀ i, ContinuousOn (f i) (Set.Ici 0)

variable {ι}

/-- Nosal and Rocheteau (2011), Section 12.1, p. 319: the instance with uniform type
probabilities `π_j = 1/(n+1)` and `r = δ = 1`. -/
noncomputable def uniformEcon (n : ℕ) : Econ (Fin (n + 1)) where
  r := 1
  δ := 1
  π := fun _ => 1 / (n + 1)
  r_pos := one_pos
  δ_pos := one_pos
  π_pos := fun _ => by positivity
  π_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

variable (E : Econ ι)

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.10): the average `Σ_j π_j x_j`. -/
def avg (x : ι → ℝ) : ℝ := ∑ j, E.π j * x j

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.12): the expected productivity
`f̄_i(k) = [(r + s) f_i(k) + δ Σ_j π_j f_j(k)] / (r + s + δ)`, with `s = σ(1 − θ)` the investor's
effective contact rate. -/
noncomputable def fbar (f : ι → ℝ → ℝ) (s : ℝ) (i : ι) (k : ℝ) : ℝ :=
  ((E.r + s) * f i k + E.δ * avg E (fun j => f j k)) / (E.r + s + E.δ)

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.10): `Σ_j π_j c = c`. -/
theorem avg_const (c : ℝ) : avg E (fun _ => c) = c := by
  simp only [avg, ← Finset.sum_mul, E.π_sum, one_mul]

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.10): the average is additive. -/
theorem avg_add (x y : ι → ℝ) : avg E (fun j => x j + y j) = avg E x + avg E y := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.10): the average is homogeneous. -/
theorem avg_smul (c : ℝ) (x : ι → ℝ) : avg E (fun j => c * x j) = c * avg E x := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.10): the average of a difference. -/
theorem avg_sub (x y : ι → ℝ) : avg E (fun j => x j - y j) = avg E x - avg E y := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.12): `f̄` averages back to `Σ_j π_j f_j(k)`. -/
theorem avg_fbar (f : ι → ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (k : ℝ) :
    avg E (fun i => fbar E f s i k) = avg E (fun j => f j k) := by
  have hD : E.r + s + E.δ ≠ 0 := by have := E.r_pos; have := E.δ_pos; positivity
  have : (fun i => fbar E f s i k) =
      fun i => (1 / (E.r + s + E.δ)) * ((E.r + s) * f i k +
        E.δ * avg E (fun j => f j k)) := by
    funext i; simp only [fbar]; ring
  rw [this, avg_smul, avg_add, avg_smul, avg_const]
  field_simp

/-! ### Nash bargaining with transferable utility (12.3)–(12.7) -/

/-- Nosal and Rocheteau (2011), p. 321, eq. (12.5): the generalised Nash product
`[V_i(k') − V_i(k) − p(k' − k) − φ]^(1−θ) φ^θ` for terms `(k', φ)`. -/
noncomputable def nashObj (Vi : ℝ → ℝ) (p θ k k' φ : ℝ) : ℝ :=
  (Vi k' - Vi k - p * (k' - k) - φ) ^ (1 - θ) * φ ^ θ

/-- Nosal and Rocheteau (2011), p. 321, eqs. (12.3)–(12.5): individually rational terms: `k' ≥ 0`,
the dealer's gain `φ ≥ 0` and the investor's gain (12.3) minus `V_i(k)` nonnegative. -/
def NashFeasible (Vi : ℝ → ℝ) (p k k' φ : ℝ) : Prop :=
  0 ≤ k' ∧ 0 ≤ φ ∧ φ ≤ Vi k' - Vi k - p * (k' - k)

/-- Nosal and Rocheteau (2011), pp. 321, eqs. (12.5)–(12.7): if `V_i − pk'` has a maximiser on
`[0, ∞)` then, for every `θ ∈ [0, 1]`, a feasible `(k', φ)` maximises the Nash product over
feasible terms iff `k'` maximises `V_i(k') − pk'` (12.6) and `φ = θ[V_i(k') − V_i(k) − p(k' − k)]`
(12.7). -/
theorem nash_isMax_iff {Vi : ℝ → ℝ} {p θ k kmax k' φ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hk : 0 ≤ k) (hmax : IsMaxOn (fun x => Vi x - p * x) (Set.Ici 0) kmax)
    (hkmax : 0 ≤ kmax) (hf : NashFeasible Vi p k k' φ) :
    (∀ k'' φ', NashFeasible Vi p k k'' φ' → nashObj Vi p θ k k'' φ' ≤ nashObj Vi p θ k k' φ) ↔
      (IsMaxOn (fun x => Vi x - p * x) (Set.Ici 0) k' ∧
        φ = θ * (Vi k' - Vi k - p * (k' - k))) := by
  set S : ℝ → ℝ := fun x => Vi x - Vi k - p * (x - k) with hS
  have hSmax : ∀ x, 0 ≤ x → S x ≤ S kmax := by
    intro x hx
    have := hmax (Set.mem_Ici.mpr hx)
    simp only [Set.mem_ofPred_eq] at this
    simp only [hS]; linarith
  have hS0 : 0 ≤ S kmax := by
    have := hSmax k hk; simp only [hS, sub_self, mul_zero] at this; linarith
  have hobj : ∀ x φ', nashObj Vi p θ k x φ' = φ' ^ θ * (S x - φ') ^ (1 - θ) := by
    intro x φ'; simp only [nashObj, hS]; ring
  have hc := nashConst_pos h0 h1
  have hbound : ∀ x φ', NashFeasible Vi p k x φ' →
      nashObj Vi p θ k x φ' ≤ nashConst θ * S x := by
    intro x φ' ⟨_, hφ, hφS⟩
    rw [hobj]; exact (split_le_and_eq_iff h0 h1 hφ hφS).1
  have hatt : nashObj Vi p θ k kmax (θ * S kmax) = nashConst θ * S kmax := by
    rw [hobj]
    exact (split_le_and_eq_iff h0 h1 (mul_nonneg h0 hS0)
      (by nlinarith)).2.2 rfl
  have hfeas : NashFeasible Vi p k kmax (θ * S kmax) :=
    ⟨hkmax, mul_nonneg h0 hS0, by simp only [hS] at *; nlinarith⟩
  obtain ⟨hk', hφ, hφS⟩ := hf
  constructor
  · intro hall
    have h1' := hall _ _ hfeas
    have h2' := hbound k' φ ⟨hk', hφ, hφS⟩
    have h3' := hSmax k' hk'
    have hSeq : S k' = S kmax := by
      by_contra hne
      have : S k' < S kmax := lt_of_le_of_ne h3' hne
      have := mul_lt_mul_of_pos_left this hc
      linarith
    refine ⟨?_, ?_⟩
    · intro x hx
      have := hSmax x hx
      simp only [Set.mem_ofPred_eq]
      simp only [hS] at this hSeq; linarith
    · have heq : nashObj Vi p θ k k' φ = nashConst θ * S k' := by
        apply le_antisymm h2'; rw [hSeq]; linarith
      rw [hobj] at heq
      exact (split_le_and_eq_iff h0 h1 hφ hφS).2.1 heq
  · rintro ⟨hmax', hφeq⟩ k'' φ' hf''
    have hSeq : S k' = S kmax := by
      apply le_antisymm (hSmax k' hk')
      have := hmax' (Set.mem_Ici.mpr hkmax)
      simp only [Set.mem_ofPred_eq] at this
      simp only [hS]; linarith
    have hv : nashObj Vi p θ k k' φ = nashConst θ * S k' := by
      rw [hobj]; exact (split_le_and_eq_iff h0 h1 hφ hφS).2.2 hφeq
    rw [hv, hSeq]
    calc nashObj Vi p θ k k'' φ' ≤ nashConst θ * S k'' := hbound _ _ hf''
      _ ≤ nashConst θ * S kmax := mul_le_mul_of_nonneg_left (hSmax _ hf''.1) hc.le

/-! ### The flow Bellman equations (12.1), (12.8), (12.9) -/

/-- Nosal and Rocheteau (2011), p. 320, eq. (12.1): the flow Bellman equation of investors given
the price `p`, the targets `kt i` and the fees `φ i k`, at every `k ≥ 0`. -/
def Bellman121 (f : ι → ℝ → ℝ) (σ p : ℝ) (V : ι → ℝ → ℝ) (kt : ι → ℝ)
    (φ : ι → ℝ → ℝ) : Prop :=
  ∀ i k, 0 ≤ k → E.r * V i k = f i k + σ * (V i (kt i) - V i k - p * (kt i - k) - φ i k) +
    E.δ * (avg E (fun j => V j k) - V i k)

/-- Nosal and Rocheteau (2011), p. 321, eq. (12.8): the flow Bellman equation after substituting
the Nash fee, with effective contact rate `s = σ(1 − θ)`. -/
def Bellman128 (f : ι → ℝ → ℝ) (s p : ℝ) (V : ι → ℝ → ℝ) (kt : ι → ℝ) : Prop :=
  ∀ i k, 0 ≤ k → E.r * V i k = f i k + s * (V i (kt i) - V i k - p * (kt i - k)) +
    E.δ * (avg E (fun j => V j k) - V i k)

/-- Nosal and Rocheteau (2011), p. 321, eq. (12.7): the Nash fee
`φ_i(k) = θ[V_i(k_i) − V_i(k) − p(k_i − k)]`. -/
def nashFee (θ p : ℝ) (V : ι → ℝ → ℝ) (kt : ι → ℝ) (i : ι) (k : ℝ) : ℝ :=
  θ * (V i (kt i) - V i k - p * (kt i - k))

/-- Nosal and Rocheteau (2011), p. 321, eqs. (12.1), (12.7)–(12.8): with the Nash fee (12.7), the
Bellman equation (12.1) is (12.8) with contact rate `σ(1 − θ)`. -/
theorem bellman121_iff_bellman128 (f : ι → ℝ → ℝ) (σ θ p : ℝ) (V : ι → ℝ → ℝ) (kt : ι → ℝ) :
    Bellman121 E f σ p V kt (nashFee θ p V kt) ↔ Bellman128 E f (σ * (1 - θ)) p V kt := by
  unfold Bellman121 Bellman128 nashFee
  refine forall_congr' fun i => forall_congr' fun k => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> rw [h] <;> ring

/-- Nosal and Rocheteau (2011), p. 322 (payoff equivalence): (12.8) at rate `s` is (12.1) at
contact rate `s` with zero fees: the investor gets the whole surplus but meets dealers at rate
`σ(1 − θ)`. -/
theorem bellman128_iff_fee_zero (f : ι → ℝ → ℝ) (s p : ℝ) (V : ι → ℝ → ℝ) (kt : ι → ℝ) :
    Bellman128 E f s p V kt ↔ Bellman121 E f s p V kt (fun _ _ => 0) := by
  unfold Bellman121 Bellman128
  simp only [sub_zero]

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.9): the linear system
`(r + δ + s) v_i = f_i(k) + spk + δ Σ_j π_j v_j + Ω_i` for a vector `v` at a given `k`. -/
def Sys129 (f : ι → ℝ → ℝ) (s p k : ℝ) (Ω : ι → ℝ) (v : ι → ℝ) : Prop :=
  ∀ i, (E.r + E.δ + s) * v i = f i k + s * p * k + E.δ * avg E v + Ω i

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.9): `Ω_i = s · (V_i(k_i) − p k_i)`, which is
`σ(1 − θ) max_{k'} [V_i(k') − pk']` when `k_i` is the maximiser. -/
def omega (s p : ℝ) (V : ι → ℝ → ℝ) (kt : ι → ℝ) (i : ι) : ℝ := s * (V i (kt i) - p * kt i)

/-- Nosal and Rocheteau (2011), p. 322, eqs. (12.8)–(12.9): (12.8) is the rearranged (12.9) at every
`k ≥ 0`. -/
theorem bellman128_iff_sys129 (f : ι → ℝ → ℝ) (s p : ℝ) (V : ι → ℝ → ℝ) (kt : ι → ℝ) :
    Bellman128 E f s p V kt ↔
      ∀ k, 0 ≤ k → Sys129 E f s p k (omega s p V kt) (fun j => V j k) := by
  unfold Bellman128 Sys129 omega
  constructor
  · intro h k hk i; have := h i k hk; linarith
  · intro h i k hk; have := h k hk i; linarith

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.11): the constant
`Γ_i = Ω_i/(r + δ + s) + δΩ̄/[(r + δ + s)(r + s)]`. -/
noncomputable def gam (s : ℝ) (Ω : ι → ℝ) (i : ι) : ℝ :=
  Ω i / (E.r + E.δ + s) + E.δ * avg E Ω / ((E.r + E.δ + s) * (E.r + s))

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.11): the closed form
`V_i(k) = [f̄_i(k) + spk]/(r + s) + Γ_i`. -/
noncomputable def closedV (f : ι → ℝ → ℝ) (s p : ℝ) (Γ : ι → ℝ) (i : ι) (k : ℝ) : ℝ :=
  (fbar E f s i k + s * p * k) / (E.r + s) + Γ i

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.10): every solution of (12.9) has
`Σ_i π_i v_i = [Σ_i π_i f_i(k) + spk + Ω̄]/(r + s)`. -/
theorem sum_sys129 (f : ι → ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (p k : ℝ) (Ω v : ι → ℝ)
    (h : Sys129 E f s p k Ω v) :
    avg E v = (avg E (fun j => f j k) + s * p * k + avg E Ω) / (E.r + s) := by
  have hrs : E.r + s ≠ 0 := by have := E.r_pos; positivity
  have h' : (fun i => (E.r + E.δ + s) * v i) =
      fun i => f i k + (s * p * k + E.δ * avg E v) + Ω i := by
    funext i; rw [h i]; ring
  have := congrArg (avg E) h'
  rw [avg_smul, avg_add, avg_add, avg_const] at this
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), p. 322, eqs. (12.9)–(12.12): for every `k` the linear system
(12.9) has the closed form (12.11) as its unique solution. -/
theorem sys129_iff (f : ι → ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (p k : ℝ) (Ω v : ι → ℝ) :
    Sys129 E f s p k Ω v ↔ ∀ i, v i = closedV E f s p (gam E s Ω) i k := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have hrs : E.r + s ≠ 0 := by positivity
  have hrds : E.r + E.δ + s ≠ 0 := by positivity
  have hrsd : E.r + s + E.δ ≠ 0 := by positivity
  constructor
  · intro h i
    have hsum := sum_sys129 E f hs p k Ω v h
    have hi := h i
    rw [hsum] at hi
    have hvi : v i = ((f i k + s * p * k) * (E.r + s) + E.δ * (avg E (fun j => f j k) +
        s * p * k + avg E Ω) + (E.r + s) * Ω i) / ((E.r + E.δ + s) * (E.r + s)) := by
      rw [eq_div_iff (mul_ne_zero hrds hrs)]
      field_simp at hi
      linarith
    rw [hvi]
    simp only [closedV, gam, fbar]
    field_simp
    ring
  · intro h i
    have hv : v = fun i => closedV E f s p (gam E s Ω) i k := funext h
    have hav : avg E v = (avg E (fun j => f j k) + s * p * k + avg E Ω) / (E.r + s) := by
      have : v = fun i => (1 / (E.r + s)) * (fbar E f s i k) +
          ((s * p * k / (E.r + s) + E.δ * avg E Ω / ((E.r + E.δ + s) * (E.r + s))) +
          (1 / (E.r + E.δ + s)) * Ω i) := by
        rw [hv]; funext i; simp only [closedV, gam]; ring
      rw [this, avg_add, avg_smul, avg_fbar E f hs, avg_add, avg_const, avg_smul]
      field_simp
      ring
    rw [hav, h i]
    simp only [closedV, gam, fbar]
    field_simp
    ring

/-! ### Existence and uniqueness of the value function -/

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.11):
`V_i(k) − pk = [f̄_i(k) − rpk]/(r + s) + Γ_i`. -/
theorem closedV_sub_eq (f : ι → ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (p : ℝ) (Γ : ι → ℝ) (i : ι)
    (x : ℝ) :
    closedV E f s p Γ i x - p * x = (fbar E f s i x - E.r * p * x) / (E.r + s) + Γ i := by
  have hrs : E.r + s ≠ 0 := by have := E.r_pos; positivity
  simp only [closedV]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 323, eqs. (12.6), (12.11), (12.13): `k'` maximises
`V_i(k') − pk'` iff it maximises `f̄_i(k') − rpk'`. -/
theorem closedV_isMaxOn_iff (f : ι → ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (p : ℝ) (Γ : ι → ℝ) (i : ι)
    (k : ℝ) :
    IsMaxOn (fun x => closedV E f s p Γ i x - p * x) (Set.Ici 0) k ↔
      IsMaxOn (fun x => fbar E f s i x - E.r * p * x) (Set.Ici 0) k := by
  have hrs : 0 < E.r + s := by have := E.r_pos; positivity
  simp only [isMaxOn_iff, closedV_sub_eq E f hs]
  refine forall₂_congr fun x _ => ?_
  rw [add_le_add_iff_right, div_le_div_iff_of_pos_right hrs]

/-- Nosal and Rocheteau (2011), pp. 321–322, eqs. (12.8)–(12.11): uniqueness of the value
function: two solutions of (12.8), each with targets maximising its own `V_i(k') − pk'`, agree on
`[0, ∞)`. -/
theorem value_unique (f : ι → ℝ → ℝ) {s p : ℝ} (hs : 0 ≤ s) {V W : ι → ℝ → ℝ}
    {kt kt' : ι → ℝ} (hV : Bellman128 E f s p V kt) (hW : Bellman128 E f s p W kt')
    (hkt : ∀ i, 0 ≤ kt i) (hkt' : ∀ i, 0 ≤ kt' i)
    (hmV : ∀ i, IsMaxOn (fun x => V i x - p * x) (Set.Ici 0) (kt i))
    (hmW : ∀ i, IsMaxOn (fun x => W i x - p * x) (Set.Ici 0) (kt' i)) :
    ∀ i k, 0 ≤ k → V i k = W i k := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have hV' := (bellman128_iff_sys129 E f s p V kt).1 hV
  have hW' := (bellman128_iff_sys129 E f s p W kt').1 hW
  have cV : ∀ i k, 0 ≤ k → V i k = closedV E f s p (gam E s (omega s p V kt)) i k :=
    fun i k hk => (sys129_iff E f hs p k _ _).1 (hV' k hk) i
  have cW : ∀ i k, 0 ≤ k → W i k = closedV E f s p (gam E s (omega s p W kt')) i k :=
    fun i k hk => (sys129_iff E f hs p k _ _).1 (hW' k hk) i
  set c : ι → ℝ := fun i => gam E s (omega s p V kt) i - gam E s (omega s p W kt') i with hc
  have hdiff : ∀ i k, 0 ≤ k → V i k = W i k + c i := by
    intro i k hk; rw [cV i k hk, cW i k hk]; simp only [closedV, hc]; ring
  have hM : ∀ i, V i (kt i) - p * kt i = W i (kt' i) - p * kt' i + c i := by
    intro i
    apply le_antisymm
    · have := hmW i (Set.mem_Ici.mpr (hkt i))
      simp only [Set.mem_ofPred_eq] at this
      rw [hdiff i (kt i) (hkt i)]; linarith
    · have := hmV i (Set.mem_Ici.mpr (hkt' i))
      simp only [Set.mem_ofPred_eq] at this
      rw [hdiff i (kt' i) (hkt' i)] at this; linarith
  have hΩ : omega s p V kt = fun i => omega s p W kt' i + s * c i := by
    funext i; simp only [omega]; rw [hM i]; ring
  have hci : ∀ i, (E.r + E.δ) * (E.r + s) * c i = E.δ * s * avg E c := by
    intro i
    have h1 : c i = gam E s (omega s p V kt) i - gam E s (omega s p W kt') i := rfl
    rw [hΩ] at h1
    simp only [gam] at h1
    rw [avg_add, avg_smul] at h1
    have hrds : E.r + E.δ + s ≠ 0 := by positivity
    have hrs : E.r + s ≠ 0 := by positivity
    field_simp at h1
    linear_combination h1
  have havg : avg E c = 0 := by
    have h2 : avg E (fun i => (E.r + E.δ) * (E.r + s) * c i) = E.δ * s * avg E c := by
      rw [show (fun i => (E.r + E.δ) * (E.r + s) * c i) = fun _ => E.δ * s * avg E c from
        funext hci, avg_const]
    rw [avg_smul] at h2
    have hpos : 0 < E.r * (E.r + s + E.δ) := by positivity
    have : E.r * (E.r + s + E.δ) * avg E c = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hc0 : ∀ i, c i = 0 := by
    intro i
    have := hci i
    rw [havg, mul_zero] at this
    have hpos : 0 < (E.r + E.δ) * (E.r + s) := by positivity
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  intro i k hk
  rw [hdiff i k hk, hc0 i, add_zero]

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.11): the constants of the closed form that make
it a solution of (12.8): `Γ_i = [s m_i/(r + s) + δ s m̄/(r(r + s))]/(r + δ)` with
`m_i = f̄_i(k_i) − rpk_i`. -/
noncomputable def gamSol (f : ι → ℝ → ℝ) (s p : ℝ) (kt : ι → ℝ) (i : ι) : ℝ :=
  (s * (fbar E f s i (kt i) - E.r * p * kt i) / (E.r + s) +
    E.δ * s * avg E (fun j => fbar E f s j (kt j) - E.r * p * kt j) / (E.r * (E.r + s))) /
    (E.r + E.δ)

/-- Nosal and Rocheteau (2011), pp. 322–323, eqs. (12.8)–(12.13): existence of the value function:
if each `k_i ≥ 0` maximises `f̄_i(k) − rpk` on `[0, ∞)`, the closed form (12.11) with the
constants `gamSol` solves (12.8) and `k_i` maximises `V_i(k) − pk`. -/
theorem value_exists (f : ι → ℝ → ℝ) {s p : ℝ} (hs : 0 ≤ s) (kt : ι → ℝ)
    (hmax : ∀ i, IsMaxOn (fun x => fbar E f s i x - E.r * p * x) (Set.Ici 0) (kt i)) :
    Bellman128 E f s p (closedV E f s p (gamSol E f s p kt)) kt ∧
      ∀ i, IsMaxOn (fun x => closedV E f s p (gamSol E f s p kt) i x - p * x) (Set.Ici 0)
        (kt i) := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have hrs : E.r + s ≠ 0 := by positivity
  have hrd : E.r + E.δ ≠ 0 := by positivity
  have hrds : E.r + E.δ + s ≠ 0 := by positivity
  refine ⟨?_, fun i => (closedV_isMaxOn_iff E f hs p _ i _).2 (hmax i)⟩
  set m : ι → ℝ := fun j => fbar E f s j (kt j) - E.r * p * kt j with hm
  have hΓ : gamSol E f s p kt = fun i => (1 / (E.r + E.δ)) * (s / (E.r + s) * m i) +
      E.δ * s * avg E m / (E.r * (E.r + s) * (E.r + E.δ)) := by
    funext i; simp only [gamSol, hm]; field_simp
  have havgΓ : avg E (gamSol E f s p kt) = s * avg E m / (E.r * (E.r + s)) := by
    rw [hΓ, avg_add, avg_smul, avg_smul, avg_const]
    field_simp
  have hΩ : omega s p (closedV E f s p (gamSol E f s p kt)) kt =
      fun i => s * (m i / (E.r + s) + gamSol E f s p kt i) := by
    funext i; simp only [omega]; rw [closedV_sub_eq E f hs]
  have hfix : gam E s (omega s p (closedV E f s p (gamSol E f s p kt)) kt) =
      gamSol E f s p kt := by
    funext i
    have havgΩ : avg E (omega s p (closedV E f s p (gamSol E f s p kt)) kt) =
        s * (avg E m / (E.r + s) + avg E (gamSol E f s p kt)) := by
      rw [hΩ, avg_smul, avg_add, show (fun j => m j / (E.r + s)) =
        fun j => (1 / (E.r + s)) * m j from funext fun j => by ring, avg_smul]
      ring
    simp only [gam]
    rw [havgΩ, havgΓ, hΩ]
    simp only [gamSol, hm]
    field_simp
    ring
  rw [bellman128_iff_sys129]
  intro k _
  rw [sys129_iff E f hs p k, hfix]
  intro i
  rfl

/-! ### The fee (12.14), concavity, uniqueness of `k_i` (12.13) -/

/-- Nosal and Rocheteau (2011), p. 323, eq. (12.14): with the closed form (12.11) the Nash fee
(12.7) is `φ_i(k) = θ/(r + s) [f̄_i(k_i) − f̄_i(k) − rp(k_i − k)]`. -/
theorem fee_eq_1214 (f : ι → ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (θ p : ℝ) (Γ kt : ι → ℝ) (i : ι)
    (k : ℝ) :
    nashFee θ p (closedV E f s p Γ) kt i k =
      θ / (E.r + s) * (fbar E f s i (kt i) - fbar E f s i k - E.r * p * (kt i - k)) := by
  have hrs : E.r + s ≠ 0 := by have := E.r_pos; positivity
  simp only [nashFee, closedV]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 323: a function strictly concave on `[0, ∞)` has at most one
maximiser there. -/
theorem isMaxOn_unique {F : ℝ → ℝ} (hF : StrictConcaveOn ℝ (Set.Ici 0) F) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hma : IsMaxOn F (Set.Ici 0) a) (hmb : IsMaxOn F (Set.Ici 0) b) :
    a = b := by
  by_contra hne
  have h := hF.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 := hma (Set.mem_Ici.mpr hb)
  have h3 := hmb (Set.mem_Ici.mpr ha)
  have h2 := hma ((convex_Ici (0 : ℝ)) (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  simp only [Set.mem_ofPred_eq, smul_eq_mul] at h h1 h2 h3
  linarith

/-- Nosal and Rocheteau (2011), p. 323: subtracting a linear cost preserves strict concavity. -/
theorem strictConcaveOn_sub_linear {F : ℝ → ℝ} (hF : StrictConcaveOn ℝ (Set.Ici 0) F) (c : ℝ) :
    StrictConcaveOn ℝ (Set.Ici 0) (fun x => F x - c * x) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have := hF.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at this ⊢
  have hlin : c * (a * x + b * y) = a * (c * x) + b * (c * y) := by ring
  linarith

variable {E}

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.12): `f̄_i` is strictly concave on `[0, ∞)`
(a positive weight on the strictly concave `f_i` plus a nonnegative weight on the concave
average). -/
theorem fbar_strictConcaveOn (T : Tech ι) {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    StrictConcaveOn ℝ (Set.Ici 0) (fbar E T.f s i) := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h1 := (T.concave i).2 hx hy hxy ha hb hab
  have h2 : ∀ j, a * T.f j x + b * T.f j y ≤ T.f j (a * x + b * y) := by
    intro j
    have := (T.concave j).concaveOn.2 hx hy ha.le hb.le hab
    simpa only [smul_eq_mul] using this
  have h3 : a * avg E (fun j => T.f j x) + b * avg E (fun j => T.f j y) ≤
      avg E (fun j => T.f j (a * x + b * y)) := by
    rw [← avg_smul, ← avg_smul, ← avg_add]
    apply Finset.sum_le_sum
    intro j _
    have := mul_le_mul_of_nonneg_left (h2 j) (E.π_pos j).le
    linarith
  simp only [smul_eq_mul] at h1 ⊢
  simp only [fbar]
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_lt_div_iff_of_pos_right
    (by positivity)]
  have := mul_lt_mul_of_pos_left h1 (show 0 < E.r + s by positivity)
  have := mul_le_mul_of_nonneg_left h3 hδ.le
  nlinarith

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.12): `f̄_i` is strictly increasing on `[0, ∞)`. -/
theorem fbar_strictMonoOn (T : Tech ι) {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    StrictMonoOn (fbar E T.f s i) (Set.Ici 0) := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  intro x hx y hy hxy
  have h1 := T.mono i hx hy hxy
  have h3 : avg E (fun j => T.f j x) ≤ avg E (fun j => T.f j y) :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((T.mono j hx hy hxy).le) (E.π_pos j).le
  simp only [fbar]
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  have := mul_lt_mul_of_pos_left h1 (show 0 < E.r + s by positivity)
  have := mul_le_mul_of_nonneg_left h3 hδ.le
  linarith

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.12): `f̄_i` is continuous on `[0, ∞)`. -/
theorem fbar_continuousOn (T : Tech ι) (s : ℝ) (i : ι) :
    ContinuousOn (fbar E T.f s i) (Set.Ici 0) := by
  unfold fbar avg
  exact ((continuousOn_const.mul (T.cont i)).add (continuousOn_const.mul
    (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (T.cont j)))).div_const _

/-- Nosal and Rocheteau (2011), p. 323, eq. (12.13): the maximiser `k_i` of `f̄_i(k) − rpk` on
`[0, ∞)` is unique ("from the strict concavity of `f̄_i`, `k_i` is uniquely determined"). -/
theorem fbar_argmax_unique (T : Tech ι) {s : ℝ} (hs : 0 ≤ s) (p : ℝ) (i : ι) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hma : IsMaxOn (fun x => fbar E T.f s i x - E.r * p * x) (Set.Ici 0) a)
    (hmb : IsMaxOn (fun x => fbar E T.f s i x - E.r * p * x) (Set.Ici 0) b) : a = b :=
  isMaxOn_unique (strictConcaveOn_sub_linear (fbar_strictConcaveOn T hs i) _) ha hb hma hmb

/-- Nosal and Rocheteau (2011), pp. 322–323: the value function (12.11) is strictly concave and
continuous in `k` on `[0, ∞)` ("it can be shown, from (12.11), that `V_i(k)` is continuous and
strictly concave"). -/
theorem closedV_strictConcaveOn (T : Tech ι) {s : ℝ} (hs : 0 ≤ s) (p : ℝ) (Γ : ι → ℝ)
    (i : ι) :
    StrictConcaveOn ℝ (Set.Ici 0) (closedV E T.f s p Γ i) ∧
      ContinuousOn (closedV E T.f s p Γ i) (Set.Ici 0) := by
  have hr := E.r_pos
  have hrs : 0 < E.r + s := by positivity
  refine ⟨⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩, ?_⟩
  · have := (fbar_strictConcaveOn (E := E) T hs i).2 hx hy hxy ha hb hab
    simp only [smul_eq_mul, closedV] at this ⊢
    have key : a * ((fbar E T.f s i x + s * p * x) / (E.r + s) + Γ i) +
        b * ((fbar E T.f s i y + s * p * y) / (E.r + s) + Γ i) =
        (a * fbar E T.f s i x + b * fbar E T.f s i y + s * p * (a * x + b * y)) / (E.r + s) +
          Γ i := by
      field_simp
      rw [show b = 1 - a by linarith]
      ring
    rw [key, add_lt_add_iff_right, div_lt_div_iff_of_pos_right hrs]
    linarith
  · exact (((fbar_continuousOn T s i).add (continuousOn_const.mul continuousOn_id)).div_const
      _).add continuousOn_const

variable (E) in
/-- Nosal and Rocheteau (2011), p. 322: as the effective contact rate `s → ∞`,
`f̄_i(k) → f_i(k)`. -/
theorem tendsto_fbar (f : ι → ℝ → ℝ) (i : ι) (k : ℝ) :
    Tendsto (fun s => fbar E f s i k) atTop (𝓝 (f i k)) := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have heq : ∀ᶠ s in atTop, f i k - E.δ * (f i k - avg E (fun j => f j k)) *
      (E.r + s + E.δ)⁻¹ = fbar E f s i k := by
    filter_upwards [eventually_ge_atTop 0] with s hs
    have : E.r + s + E.δ ≠ 0 := by positivity
    simp only [fbar]
    field_simp
    ring
  have hinv : Tendsto (fun s => (E.r + s + E.δ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ tendsto_id))
  have := (tendsto_const_nhds (x := f i k)).sub (hinv.const_mul
    (E.δ * (f i k - avg E (fun j => f j k))))
  rw [mul_zero, sub_zero] at this
  exact this.congr' heq

variable (E) in
/-- Nosal and Rocheteau (2011), p. 322: `f̄_i(k) → f_i(k)` as `σ → ∞`, for dealers' bargaining
power `θ < 1` (the effective contact rate is `σ(1 − θ)`). -/
theorem tendsto_fbar_sigma (f : ι → ℝ → ℝ) {θ : ℝ} (hθ : θ < 1) (i : ι) (k : ℝ) :
    Tendsto (fun σ => fbar E f (σ * (1 - θ)) i k) atTop (𝓝 (f i k)) :=
  (tendsto_fbar E f i k).comp (tendsto_id.atTop_mul_const (by linarith))

variable (E) in
/-- Nosal and Rocheteau (2011), p. 322 (correction): at `θ = 1` the effective contact rate is `0`
for every `σ`, so `f̄_i(k)` does not depend on `σ` and does not tend to `f_i(k)` unless
`f_i(k) = Σ_j π_j f_j(k)`. -/
theorem not_tendsto_fbar_theta_one (f : ι → ℝ → ℝ) (i : ι) (k : ℝ)
    (hne : f i k ≠ avg E (fun j => f j k)) :
    ¬ Tendsto (fun σ => fbar E f (σ * (1 - 1)) i k) atTop (𝓝 (f i k)) := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  intro h
  simp only [sub_self, mul_zero] at h
  have := tendsto_nhds_unique tendsto_const_nhds h
  simp only [fbar, add_zero] at this
  rw [div_eq_iff (by positivity)] at this
  apply hne
  have h2 : E.δ * (avg E (fun j => f j k) - f i k) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

/-! ### Interior demand with derivatives and Inada conditions -/

variable (g : ℝ → ℝ)

/-- Nosal and Rocheteau (2011), p. 325 ("assuming an interior solution, `k_i = f̄_i'⁻¹(rp)`"): a
marginal product `g` on `(0, ∞)`: continuous, strictly decreasing, with the Inada limits
`g → ∞` at `0⁺` and `g → 0` at `∞`. -/
structure IsMarginal where
  cont : ContinuousOn g (Set.Ioi 0)
  anti : StrictAntiOn g (Set.Ioi 0)
  lim0 : Tendsto g (𝓝[>] 0) atTop
  limInf : Tendsto g atTop (𝓝 0)

open Classical in
/-- Nosal and Rocheteau (2011), p. 325: the inverse `g⁻¹(y)` of a marginal product (the unique
`k > 0` with `g(k) = y`, for `y > 0`; `0` otherwise). -/
noncomputable def margInv (y : ℝ) : ℝ :=
  if h : ∃ k, 0 < k ∧ g k = y then Classical.choose h else 0

variable {g}

/-- Nosal and Rocheteau (2011), p. 325: a marginal product is positive on `(0, ∞)`. -/
theorem IsMarginal.pos (hg : IsMarginal g) {k : ℝ} (hk : 0 < k) : 0 < g k := by
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  have h1 : 0 ≤ g (k + 1) := by
    by_contra hneg
    push Not at hneg
    obtain ⟨x, hx1, hx2⟩ := ((hg.limInf.eventually (lt_mem_nhds hneg)).and
      (eventually_gt_atTop (k + 1))).exists
    have := hg.anti (Set.mem_Ioi.mpr hk1) (Set.mem_Ioi.mpr (by linarith)) hx2
    linarith
  exact lt_of_le_of_lt h1 (hg.anti (Set.mem_Ioi.mpr hk) (Set.mem_Ioi.mpr hk1) (by linarith))

/-- Nosal and Rocheteau (2011), p. 325: every `y > 0` is a value `g(k)`, `k > 0` (intermediate
value theorem with the Inada limits). -/
theorem IsMarginal.exists_eq (hg : IsMarginal g) {y : ℝ} (hy : 0 < y) :
    ∃ k, 0 < k ∧ g k = y := by
  obtain ⟨a, hga, ha⟩ := ((hg.lim0.eventually (eventually_gt_atTop y)).and
    eventually_mem_nhdsWithin).exists
  obtain ⟨b, hgb, hab⟩ := ((hg.limInf.eventually (gt_mem_nhds hy)).and
    (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn g (Set.Icc a b) :=
    hg.cont.mono fun x hx => lt_of_lt_of_le (Set.mem_Ioi.mp ha) hx.1
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hab.le hcont ⟨hgb.le, hga.le⟩
  exact ⟨c, lt_of_lt_of_le (Set.mem_Ioi.mp ha) hc.1, hgc⟩

/-- Nosal and Rocheteau (2011), p. 325: `g⁻¹(y) > 0` and `g(g⁻¹(y)) = y` for `y > 0`. -/
theorem margInv_spec (hg : IsMarginal g) {y : ℝ} (hy : 0 < y) :
    0 < margInv g y ∧ g (margInv g y) = y := by
  have h := hg.exists_eq hy
  simp only [margInv, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- Nosal and Rocheteau (2011), p. 325: `g⁻¹(y) = k` iff `g(k) = y`, for `y, k > 0`. -/
theorem margInv_eq_iff (hg : IsMarginal g) {y k : ℝ} (hy : 0 < y) (hk : 0 < k) :
    margInv g y = k ↔ g k = y := by
  obtain ⟨hp, hgy⟩ := margInv_spec hg hy
  constructor
  · rintro rfl; exact hgy
  · intro h
    exact hg.anti.injOn (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr hk) (hgy.trans h.symm)

/-- Nosal and Rocheteau (2011), p. 325: `g⁻¹(g(k)) = k` for `k > 0`. -/
theorem margInv_apply (hg : IsMarginal g) {k : ℝ} (hk : 0 < k) : margInv g (g k) = k :=
  (margInv_eq_iff hg (hg.pos hk) hk).2 rfl

/-- Nosal and Rocheteau (2011), p. 325: `g⁻¹` is strictly decreasing on `(0, ∞)`. -/
theorem margInv_strictAntiOn (hg : IsMarginal g) : StrictAntiOn (margInv g) (Set.Ioi 0) := by
  intro y1 hy1 y2 hy2 hlt
  obtain ⟨h1p, h1⟩ := margInv_spec hg hy1
  obtain ⟨h2p, h2⟩ := margInv_spec hg hy2
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with h | h
  · have := hg.anti (Set.mem_Ioi.mpr h1p) (Set.mem_Ioi.mpr h2p) h
    rw [h1, h2] at this; linarith
  · rw [h] at h1; linarith

/-- Nosal and Rocheteau (2011), p. 325: `g⁻¹` is continuous on `(0, ∞)` (monotone with an
interval as image). -/
theorem margInv_continuousOn (hg : IsMarginal g) : ContinuousOn (margInv g) (Set.Ioi 0) := by
  intro y hy
  have hmono : MonotoneOn (fun x => -margInv g x) (Set.Ioi 0) := fun a ha b hb hab =>
    neg_le_neg ((margInv_strictAntiOn hg).antitoneOn ha hb hab)
  have himg : (fun x => -margInv g x) '' Set.Ioi 0 = Set.Iio 0 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_Iio, Left.neg_neg_iff]
      exact (margInv_spec hg hx).1
    · intro hz
      have hz' : 0 < -z := by simp only [Set.mem_Iio] at hz; linarith
      refine ⟨g (-z), hg.pos hz', ?_⟩
      simp only [margInv_apply hg hz', neg_neg]
  have hca : ContinuousAt (fun x => -margInv g x) y :=
    continuousAt_of_monotoneOn_of_image_mem_nhds hmono (Ioi_mem_nhds hy)
      (by rw [himg]; exact Iio_mem_nhds (by simpa using (margInv_spec hg hy).1))
  have h2 : ContinuousAt (margInv g) y := by
    convert hca.neg using 1
    funext x
    exact (neg_neg _).symm
  exact h2.continuousWithinAt

/-- Nosal and Rocheteau (2011), p. 325: `g⁻¹(y) → ∞` as `y → 0⁺`. -/
theorem tendsto_margInv_zero (hg : IsMarginal g) : Tendsto (margInv g) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  have hK : (0 : ℝ) < max M 0 + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (hg.pos hK)] with y hy
  obtain ⟨hp, hgy⟩ := margInv_spec hg hy.1
  by_contra hlt
  push Not at hlt
  have hlt' : margInv g y < max M 0 + 1 := by linarith [le_max_left M 0]
  have := hg.anti (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr hK) hlt'
  rw [hgy] at this
  linarith [hy.2]

/-- Nosal and Rocheteau (2011), p. 325: `g⁻¹(y) → 0` as `y → ∞`. -/
theorem tendsto_margInv_atTop (hg : IsMarginal g) : Tendsto (margInv g) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with y hy
    linarith [(margInv_spec hg hy).1]
  · intro b hb
    filter_upwards [eventually_gt_atTop (g b)] with y hy
    have hy0 : 0 < y := lt_trans (hg.pos hb) hy
    obtain ⟨hp, hgy⟩ := margInv_spec hg hy0
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h | h
    · have := hg.anti (Set.mem_Ioi.mpr hb) (Set.mem_Ioi.mpr hp) h
      rw [hgy] at this; linarith
    · rw [← h] at hgy; linarith

/-- Nosal and Rocheteau (2011), p. 326 (limits of demands): if marginal products `G a` converge
pointwise to `g` and `y a → y₀ > 0`, then `(G a)⁻¹(y a) → g⁻¹(y₀)`. -/
theorem tendsto_margInv_of_tendsto {α : Type*} {l : Filter α} {G : α → ℝ → ℝ} {y : α → ℝ}
    {y0 : ℝ} (hG : ∀ᶠ a in l, IsMarginal (G a)) (hg : IsMarginal g)
    (hpt : ∀ k, 0 < k → Tendsto (fun a => G a k) l (𝓝 (g k))) (hy : Tendsto y l (𝓝 y0))
    (hy0 : 0 < y0) : Tendsto (fun a => margInv (G a) (y a)) l (𝓝 (margInv g y0)) := by
  obtain ⟨hk0, hgk⟩ := margInv_spec hg hy0
  have hypos : ∀ᶠ a in l, 0 < y a := hy.eventually (lt_mem_nhds hy0)
  rw [tendsto_order]
  constructor
  · intro a' ha'
    rcases le_or_gt a' 0 with h0 | h0
    · filter_upwards [hG, hypos] with a hGa hya
      exact lt_of_le_of_lt h0 (margInv_spec hGa hya).1
    · have hga : y0 < g a' := by
        have := hg.anti (Set.mem_Ioi.mpr h0) (Set.mem_Ioi.mpr hk0) ha'
        rwa [hgk] at this
      have hev : ∀ᶠ a in l, 0 < G a a' - y a :=
        ((hpt a' h0).sub hy).eventually (lt_mem_nhds (by linarith))
      filter_upwards [hG, hypos, hev] with a hGa hya hd
      obtain ⟨hp, hgy⟩ := margInv_spec hGa hya
      by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with h | h
      · have := hGa.anti (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr h0) h
        rw [hgy] at this; linarith
      · rw [h] at hgy; linarith
  · intro b hb
    have hb0 : 0 < b := lt_trans hk0 hb
    have hgb : g b < y0 := by
      have := hg.anti (Set.mem_Ioi.mpr hk0) (Set.mem_Ioi.mpr hb0) hb
      rwa [hgk] at this
    have hev : ∀ᶠ a in l, G a b - y a < 0 :=
      ((hpt b hb0).sub hy).eventually (gt_mem_nhds (by linarith))
    filter_upwards [hG, hypos, hev] with a hGa hya hd
    obtain ⟨hp, hgy⟩ := margInv_spec hGa hya
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h | h
    · have := hGa.anti (Set.mem_Ioi.mpr hb0) (Set.mem_Ioi.mpr hp) h
      rw [hgy] at this; linarith
    · rw [← h] at hgy; linarith

/-- Nosal and Rocheteau (2011), p. 323, eq. (12.13), interior case: if `F` is continuous on
`[0, ∞)` with derivative `g` (a marginal product) on `(0, ∞)` and `c > 0`, then `g⁻¹(c)` is the
strict maximiser of `F(k) − ck` on `[0, ∞)`. -/
theorem marginal_argmax {F : ℝ → ℝ} (hg : IsMarginal g) (hF : ContinuousOn F (Set.Ici 0))
    (hd : ∀ k, 0 < k → HasDerivAt F (g k) k) {c : ℝ} (hc : 0 < c) :
    ∀ x, 0 ≤ x → x ≠ margInv g c → F x - c * x < F (margInv g c) - c * margInv g c := by
  obtain ⟨hk0, hgk⟩ := margInv_spec hg hc
  set k := margInv g c with hkdef
  have hd' : ∀ x, 0 < x → HasDerivAt (fun x => F x - c * x) (g x - c) x := by
    intro x hx
    have h2 := (hasDerivAt_id' x).const_mul c
    rw [mul_one] at h2
    exact HasDerivAt.sub (hd x hx) h2
  have hcont : ContinuousOn (fun x => F x - c * x) (Set.Ici 0) :=
    hF.sub (continuousOn_const.mul continuousOn_id)
  have hinc : StrictMonoOn (fun x => F x - c * x) (Set.Icc 0 k) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 k) (hcont.mono Set.Icc_subset_Ici_self)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd' x hx.1).deriv]
    have := hg.anti (Set.mem_Ioi.mpr hx.1) (Set.mem_Ioi.mpr hk0) hx.2
    linarith
  have hdec : StrictAntiOn (fun x => F x - c * x) (Set.Ici k) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici k)
      (hcont.mono (Set.Ici_subset_Ici.mpr hk0.le))
    intro x hx
    rw [interior_Ici] at hx
    have hx' : k < x := hx
    rw [(hd' x (lt_trans hk0 hx')).deriv]
    have := hg.anti (Set.mem_Ioi.mpr hk0) (Set.mem_Ioi.mpr (lt_trans hk0 hx')) hx'
    linarith
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hinc ⟨hx, hlt.le⟩ ⟨hk0.le, le_rfl⟩ hlt
  · exact hdec (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt

variable (T : Tech ι)

/-- Nosal and Rocheteau (2011), Section 12.1, p. 319 (the `C²` assumption) and p. 325 (interior
solutions): derivatives `f_i'` of the technologies on `(0, ∞)`, continuous, with the Inada limits
`f_i'(0⁺) = ∞`, `f_i'(∞) = 0`. -/
structure SmoothTech where
  f' : ι → ℝ → ℝ
  hasDeriv : ∀ i k, 0 < k → HasDerivAt (T.f i) (f' i k) k
  cont' : ∀ i, ContinuousOn (f' i) (Set.Ioi 0)
  inada0 : ∀ i, Tendsto (f' i) (𝓝[>] 0) atTop
  inadaInf : ∀ i, Tendsto (f' i) atTop (𝓝 0)

variable {T}

omit [Fintype ι] in
/-- Nosal and Rocheteau (2011), p. 319: each `f_i'` is a marginal product (strictly decreasing by
strict concavity). -/
theorem SmoothTech.isMarginal (S : SmoothTech T) (i : ι) : IsMarginal (S.f' i) where
  cont := S.cont' i
  anti := by
    have hc := ((T.concave i).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv
      (fun x hx => (S.hasDeriv i x hx).differentiableAt)
    intro x hx y hy hxy
    have := hc hx hy hxy
    rwa [(S.hasDeriv i x hx).deriv, (S.hasDeriv i y hy).deriv] at this
  lim0 := S.inada0 i
  limInf := S.inadaInf i

/-- Nosal and Rocheteau (2011), p. 322, eq. (12.12): `f̄_i` has derivative
`f̄_i'(k) = [(r + s) f_i'(k) + δ Σ_j π_j f_j'(k)]/(r + s + δ)`, i.e. `f̄` applied to the `f_j'`. -/
theorem fbar_hasDerivAt (S : SmoothTech T) (s : ℝ) (i : ι) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fbar E T.f s i) (fbar E S.f' s i k) k := by
  unfold fbar avg
  have h1 := (S.hasDeriv i k hk).const_mul (E.r + s)
  have h2 := (HasDerivAt.sum (u := Finset.univ) (A := fun j y => E.π j * T.f j y)
    (fun j _ => (S.hasDeriv j k hk).const_mul (E.π j))).const_mul E.δ
  have h3 := (h1.add h2).div_const (E.r + s + E.δ)
  convert h3 using 1
  funext y
  simp only [Pi.add_apply, Finset.sum_apply]

/-- Nosal and Rocheteau (2011), p. 325: for `s ≥ 0`, `f̄_i'` is a marginal product. -/
theorem fbar_isMarginal (S : SmoothTech T) {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    IsMarginal (fbar E S.f' s i) where
  cont := by
    unfold fbar avg
    exact ((continuousOn_const.mul (S.cont' i)).add (continuousOn_const.mul
      (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (S.cont' j)))).div_const _
  anti := by
    have hr := E.r_pos
    have hδ := E.δ_pos
    intro x hx y hy hxy
    have h1 := (S.isMarginal i).anti hx hy hxy
    have h3 : avg E (fun j => S.f' j y) ≤ avg E (fun j => S.f' j x) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (((S.isMarginal j).anti hx hy hxy).le) (E.π_pos j).le
    simp only [fbar]
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    have := mul_lt_mul_of_pos_left h1 (show 0 < E.r + s by positivity)
    have := mul_le_mul_of_nonneg_left h3 hδ.le
    linarith
  lim0 := by
    have hr := E.r_pos
    have hδ := E.δ_pos
    have hw : 0 < (E.r + s) / (E.r + s + E.δ) := by positivity
    refine tendsto_atTop_mono' _ ?_ ((S.inada0 i).const_mul_atTop hw)
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    have havg : 0 ≤ avg E (fun j => S.f' j x) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (E.π_pos j).le ((S.isMarginal j).pos hx).le
    simp only [fbar]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  limInf := by
    have h := ((((S.inadaInf i).const_mul (E.r + s)).add ((tendsto_finsetSum Finset.univ
      fun j _ => (S.inadaInf j).const_mul (E.π j)).const_mul E.δ)).div_const (E.r + s + E.δ))
    simp only [mul_zero, Finset.sum_const_zero, add_zero, zero_div] at h
    exact h

variable (E) in
/-- Nosal and Rocheteau (2011), p. 325: the demand `k_i = f̄_i'⁻¹(rp)` of an investor of type
`i`, given the effective contact rate `s` and the price `p`. -/
noncomputable def demand (S : SmoothTech T) (s p : ℝ) (i : ι) : ℝ :=
  margInv (fbar E S.f' s i) (E.r * p)

/-- Nosal and Rocheteau (2011), p. 325: for `p > 0` the demand is positive and solves
`f̄_i'(k_i) = rp`. -/
theorem demand_spec (S : SmoothTech T) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (i : ι) :
    0 < demand E S s p i ∧ fbar E S.f' s i (demand E S s p i) = E.r * p :=
  margInv_spec (fbar_isMarginal S hs i) (mul_pos E.r_pos hp)

/-- Nosal and Rocheteau (2011), p. 323, eq. (12.13) and p. 325: for `p > 0`, `k_i = f̄_i'⁻¹(rp)`
strictly maximises `f̄_i(k) − rpk` on `[0, ∞)`. -/
theorem demand_strict_max (S : SmoothTech T) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (i : ι) :
    ∀ x, 0 ≤ x → x ≠ demand E S s p i →
      fbar E T.f s i x - E.r * p * x <
        fbar E T.f s i (demand E S s p i) - E.r * p * demand E S s p i :=
  marginal_argmax (fbar_isMarginal S hs i) (fbar_continuousOn T s i)
    (fun _ hk => fbar_hasDerivAt S s i hk) (mul_pos E.r_pos hp)

/-- Nosal and Rocheteau (2011), p. 323, eq. (12.13): `k_i` maximises `f̄_i(k) − rpk` on `[0, ∞)`. -/
theorem demand_isMaxOn (S : SmoothTech T) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (i : ι) :
    IsMaxOn (fun x => fbar E T.f s i x - E.r * p * x) (Set.Ici 0) (demand E S s p i) := by
  intro x hx
  simp only [Set.mem_ofPred_eq]
  by_cases h : x = demand E S s p i
  · rw [h]
  · exact (demand_strict_max S hs hp i x hx h).le

/-- Nosal and Rocheteau (2011), p. 323, eq. (12.13): the maximiser is unique: any maximiser of
`f̄_i(k) − rpk` on `[0, ∞)` is `k_i`. -/
theorem demand_unique (S : SmoothTech T) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (i : ι) {x : ℝ}
    (hx : 0 ≤ x) (hmax : IsMaxOn (fun x => fbar E T.f s i x - E.r * p * x) (Set.Ici 0) x) :
    x = demand E S s p i := by
  by_contra hne
  have h1 := demand_strict_max S hs hp i x hx hne
  have h2 := hmax (Set.mem_Ici.mpr (demand_spec (E := E) S hs hp i).1.le)
  simp only [Set.mem_ofPred_eq] at h2
  linarith

/-- Nosal and Rocheteau (2011), p. 325: "the individual choices of asset holdings depend
negatively on `p`": `k_i` is strictly decreasing in `p > 0`. -/
theorem demand_strictAntiOn (S : SmoothTech T) {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    StrictAntiOn (fun p => demand E S s p i) (Set.Ioi 0) := by
  intro p1 hp1 p2 hp2 hlt
  exact margInv_strictAntiOn (fbar_isMarginal S hs i)
    (Set.mem_Ioi.mpr (mul_pos E.r_pos hp1)) (Set.mem_Ioi.mpr (mul_pos E.r_pos hp2))
    (mul_lt_mul_of_pos_left hlt E.r_pos)

/-- Nosal and Rocheteau (2011), p. 325: `k_i` is continuous in `p > 0`. -/
theorem demand_continuousOn (S : SmoothTech T) {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    ContinuousOn (fun p => demand E S s p i) (Set.Ioi 0) := by
  have h := margInv_continuousOn (fbar_isMarginal (E := E) S hs i)
  exact h.comp (continuousOn_const.mul continuousOn_id)
    fun p hp => Set.mem_Ioi.mpr (mul_pos E.r_pos hp)

/-! ### Cobb–Douglas instance -/

/-- Nosal and Rocheteau (2011), p. 326: the Cobb–Douglas technologies `f_i(k) = A_i k^α`,
`A_i > 0`, `0 < α < 1`, satisfy the assumptions of Section 12.1. -/
noncomputable def cobbDouglas (A : ι → ℝ) (hA : ∀ i, 0 < A i) (α : ℝ) (h0 : 0 < α)
    (h1 : α < 1) : Tech ι where
  f i k := A i * k ^ α
  mono i := fun x hx y _ hxy =>
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Set.mem_Ici.mp hx) hxy h0) (hA i)
  concave i := by
    refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have := (Real.strictConcaveOn_rpow h0 h1).2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at this ⊢
    calc a * (A i * x ^ α) + b * (A i * y ^ α) = A i * (a * x ^ α + b * y ^ α) := by ring
      _ < A i * (a * x + b * y) ^ α := mul_lt_mul_of_pos_left this (hA i)
  cont i := (continuous_const.mul (Real.continuous_rpow_const h0.le)).continuousOn

/-- Nosal and Rocheteau (2011), p. 326: the Cobb–Douglas technologies are smooth with
`f_i'(k) = A_i α k^(α−1)` and satisfy the Inada conditions. -/
noncomputable def cobbDouglasSmooth (A : ι → ℝ) (hA : ∀ i, 0 < A i) (α : ℝ) (h0 : 0 < α)
    (h1 : α < 1) : SmoothTech (cobbDouglas A hA α h0 h1) where
  f' i k := A i * (α * k ^ (α - 1))
  hasDeriv i k hk := (Real.hasDerivAt_rpow_const (Or.inl hk.ne')).const_mul (A i)
  cont' i := fun x hx => (continuousAt_const.mul (continuousAt_const.mul
    (Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx))))).continuousWithinAt
  inada0 i := ((tendsto_rpow_neg_nhdsGT_zero (by linarith : α - 1 < 0)).const_mul_atTop
    h0).const_mul_atTop (hA i)
  inadaInf i := by
    have h := tendsto_rpow_neg_atTop (y := 1 - α) (by linarith)
    rw [neg_sub] at h
    simpa only [mul_zero] using (h.const_mul α).const_mul (A i)

end NosalRocheteau.OTCMarkets.Valuation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The steady state of the over-the-counter market

Nosal and Rocheteau (2011), Chapter 12, Section 12.2, pp. 323–326, eqs. (12.2), (12.15)–(12.20).

State `ij` means: holding `k_i` (chosen when last rebalancing as type `i`), current type `j`.

* **Flow balance (12.15)–(12.18).** For `σ > 0` the distribution (12.17)–(12.18) is the unique
  solution of (12.15)–(12.16) with total mass one (`flowBalance_iff`); its marginals are `π`
  (`nss_row_sum`, `nss_col_sum`) and it is symmetric (`nss_symm`).
* **Comparative statics in `σ`.** `∂n_ij/∂σ = −δπ_iπ_j/(σ + δ)² < 0` for `i ≠ j`
  (`hasDerivAt_nss_offdiag`); `∂n_ii/∂σ = δπ_i(1 − π_i)/(σ + δ)²`, positive iff `π_i < 1`
  (`hasDerivAt_nss_diag`, `deriv_nss_diag_pos_iff`). With a single type it is `0`
  (`nss_diag_const_of_subsingleton`): the book's "`∂n_ii/∂σ > 0`" needs at least two types.
* **Market clearing (12.19) and the price.** `Σ_ij n_ij k_i = Σ_i π_i k_i` (`clearing_1219`);
  aggregate demand `Σ_i π_i f̄_i'⁻¹(rp)` is continuous and strictly decreasing from `∞` to `0`
  (`aggDemand_strictAntiOn`, `aggDemand_continuousOn`, `tendsto_aggDemand_zero`,
  `tendsto_aggDemand_atTop`), so there is a unique market-clearing price for every `K > 0`
  (`existsUnique_clearing`, `steadyState_existsUnique`).
* **Frictionless limit (12.20).** For `θ < 1`, as `σ → ∞`: `k_i → f_i'⁻¹(rp)`
  (`tendsto_demand_sigma`), the price converges to the Walrasian price solving
  `Σ_i π_i f_i'⁻¹(rp) = K` (`tendsto_price_sigma`), equilibrium holdings converge
  (`tendsto_eqDemand_sigma`), fees vanish (`tendsto_fee_sigma`), `n_ii → π_i`, `n_ij → 0`
  (`tendsto_nss_diag`, `tendsto_nss_offdiag`). At `θ = 1` fees do not depend on `σ` and stay
  positive off the target (`fee_theta_one_const`, `not_tendsto_fee_theta_one`): the book's
  limits need `θ < 1`.
* **Dealers' value (12.2)** in the steady state (`dealerValue`, `dealerValue_nonneg`).
-/

namespace NosalRocheteau.OTCMarkets.SteadyState

open Filter Topology NosalRocheteau.OTCMarkets.Valuation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Econ ι)

/-! ### Flow balance (12.15)–(12.18) -/

/-- Nosal and Rocheteau (2011), p. 323, eqs. (12.15)–(12.16): the steady-state flow balance of
the measures `n_ij` of investors holding `k_i` with current type `j`. -/
def FlowBalance (σ : ℝ) (n : ι → ι → ℝ) : Prop :=
  (∀ i j, j ≠ i → E.δ * E.π j * ∑ k ∈ Finset.univ.erase j, n i k -
      E.δ * (1 - E.π j) * n i j - σ * n i j = 0) ∧
    ∀ i, σ * ∑ k ∈ Finset.univ.erase i, n k i + E.δ * E.π i * ∑ k ∈ Finset.univ.erase i, n i k -
      E.δ * (1 - E.π i) * n i i = 0

/-- Nosal and Rocheteau (2011), p. 324, eqs. (12.17)–(12.18): `n_ij = δπ_iπ_j/(σ + δ)` for
`j ≠ i` and `n_ii = (δπ_i² + σπ_i)/(σ + δ)`. -/
noncomputable def nss (σ : ℝ) (i j : ι) : ℝ :=
  if i = j then (E.δ * E.π i ^ 2 + σ * E.π i) / (σ + E.δ) else E.δ * E.π i * E.π j / (σ + E.δ)

/-- Nosal and Rocheteau (2011), p. 325: the row sums `n_i· = Σ_j n_ij`. -/
def rowSum (n : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, n i j

/-- Nosal and Rocheteau (2011), p. 325: the column sums `n_·j = Σ_i n_ij`. -/
def colSum (n : ι → ι → ℝ) (j : ι) : ℝ := ∑ i, n i j

/-- Nosal and Rocheteau (2011), p. 323, eqs. (12.15)–(12.16): `Σ_{k ≠ i} x_k = Σ_k x_k − x_i`. -/
theorem sum_erase_eq (x : ι → ℝ) (i : ι) :
    ∑ k ∈ Finset.univ.erase i, x k = ∑ k, x k - x i := by
  rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
  ring

/-- Nosal and Rocheteau (2011), pp. 323–324, eqs. (12.15)–(12.16) rewritten with row and column
sums: `(σ + δ) n_ij = δπ_j n_i·` for `j ≠ i` and `(σ + δ) n_ii = σ n_·i + δπ_i n_i·`. -/
theorem flowBalance_iff_sums (σ : ℝ) (n : ι → ι → ℝ) :
    FlowBalance E σ n ↔ (∀ i j, j ≠ i → (σ + E.δ) * n i j = E.δ * E.π j * rowSum n i) ∧
      ∀ i, (σ + E.δ) * n i i = σ * colSum n i + E.δ * E.π i * rowSum n i := by
  unfold FlowBalance rowSum colSum
  simp only [sum_erase_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hij => by linarith [h1 i j hij], fun i => by linarith [h2 i]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hij => by linarith [h1 i j hij], fun i => by linarith [h2 i]⟩

/-- Nosal and Rocheteau (2011), p. 323: `Σ_{k ≠ i} π_k = 1 − π_i`. -/
theorem sum_erase_pi (i : ι) : ∑ k ∈ Finset.univ.erase i, E.π k = 1 - E.π i := by
  rw [sum_erase_eq, E.π_sum]

/-- Nosal and Rocheteau (2011), p. 325: the rows of (12.17)–(12.18) sum to `π_i`. -/
theorem nss_row_sum {σ : ℝ} (hσ : 0 ≤ σ) (i : ι) : rowSum (nss E σ) i = E.π i := by
  have hd : σ + E.δ ≠ 0 := by have := E.δ_pos; positivity
  unfold rowSum
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have h : ∑ j ∈ Finset.univ.erase i, nss E σ i j =
      ∑ j ∈ Finset.univ.erase i, E.δ * E.π i / (σ + E.δ) * E.π j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : i ≠ j := fun h => (Finset.ne_of_mem_erase hj) h.symm
    simp only [nss, hji, ↓reduceIte]
    ring
  rw [h, ← Finset.mul_sum, sum_erase_pi]
  simp only [nss, ↓reduceIte]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 325: the distribution (12.17)–(12.18) is symmetric,
`n_ij = n_ji`. -/
theorem nss_symm (σ : ℝ) (i j : ι) : nss E σ i j = nss E σ j i := by
  by_cases h : i = j
  · rw [h]
  · simp only [nss, h, Ne.symm h, ↓reduceIte]
    ring

/-- Nosal and Rocheteau (2011), p. 325: the columns of (12.17)–(12.18) sum to `π_j`. -/
theorem nss_col_sum {σ : ℝ} (hσ : 0 ≤ σ) (j : ι) : colSum (nss E σ) j = E.π j := by
  unfold colSum
  simp only [nss_symm E σ _ j]
  exact nss_row_sum E hσ j

/-- Nosal and Rocheteau (2011), pp. 323–324, eqs. (12.15)–(12.18): for `σ > 0`, a family `n`
satisfies the flow balance (12.15)–(12.16) and has total mass one iff it is (12.17)–(12.18):
the steady-state distribution exists and is unique. -/
theorem flowBalance_iff {σ : ℝ} (hσ : 0 < σ) (n : ι → ι → ℝ) :
    (FlowBalance E σ n ∧ ∑ i, ∑ j, n i j = 1) ↔ n = nss E σ := by
  have hδ := E.δ_pos
  have hd : σ + E.δ ≠ 0 := by positivity
  constructor
  · rintro ⟨hf, htot⟩
    obtain ⟨h1, h2⟩ := (flowBalance_iff_sums E σ n).1 hf
    have hoff : ∀ i j, j ≠ i → n i j = E.δ * E.π j * rowSum n i / (σ + E.δ) := by
      intro i j hij; rw [eq_div_iff hd]; linarith [h1 i j hij]
    have hrow : ∀ i, rowSum n i = n i i + E.δ * rowSum n i * (1 - E.π i) / (σ + E.δ) := by
      intro i
      conv_lhs => rw [rowSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      rw [← sum_erase_pi E i, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hoff i j (Finset.ne_of_mem_erase hj)]
      ring
    have hRC : ∀ i, rowSum n i = colSum n i := by
      intro i
      have e1 := hrow i
      have e2 := h2 i
      field_simp at e1
      have : σ * rowSum n i = σ * colSum n i := by nlinarith
      exact mul_left_cancel₀ hσ.ne' this
    have htotR : ∑ i, rowSum n i = 1 := htot
    have hcol : ∀ j, colSum n j = n j j + E.δ * E.π j * (1 - rowSum n j) / (σ + E.δ) := by
      intro j
      conv_lhs => rw [colSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      rw [← htotR, ← sum_erase_eq, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hoff i j (fun h => Finset.ne_of_mem_erase hi h.symm)]
    have hC : ∀ j, colSum n j = E.π j := by
      intro j
      have e1 := hcol j
      have e2 := h2 j
      rw [← hRC j] at e1 e2
      field_simp at e1
      have : E.δ * rowSum n j = E.δ * E.π j := by nlinarith
      rw [← hRC j]
      exact mul_left_cancel₀ hδ.ne' this
    have hR : ∀ i, rowSum n i = E.π i := fun i => (hRC i).trans (hC i)
    funext i j
    by_cases hij : i = j
    · subst hij
      simp only [nss, ↓reduceIte]
      rw [eq_div_iff hd]
      have := h2 i
      rw [hR i, hC i] at this
      linarith
    · simp only [nss, hij, ↓reduceIte]
      rw [hoff i j (Ne.symm hij), hR i]
      ring
  · rintro rfl
    refine ⟨(flowBalance_iff_sums E σ _).2 ⟨fun i j hij => ?_, fun i => ?_⟩, ?_⟩
    · rw [nss_row_sum E hσ.le]
      simp only [nss, Ne.symm hij, ↓reduceIte]
      field_simp
    · rw [nss_row_sum E hσ.le, nss_col_sum E hσ.le]
      simp only [nss, ↓reduceIte]
      field_simp
      ring
    · have : ∀ i, ∑ j, nss E σ i j = E.π i := fun i => nss_row_sum E hσ.le i
      simp only [this, E.π_sum]

/-! ### Comparative statics and limits of the distribution in `σ` -/

/-- Nosal and Rocheteau (2011), p. 325: for `i ≠ j`,
`∂n_ij/∂σ = −δπ_iπ_j/(σ + δ)² < 0`. -/
theorem hasDerivAt_nss_offdiag {i j : ι} (hij : i ≠ j) {σ : ℝ} (hσ : 0 ≤ σ) :
    HasDerivAt (fun σ => nss E σ i j) (-(E.δ * E.π i * E.π j) / (σ + E.δ) ^ 2) σ ∧
      -(E.δ * E.π i * E.π j) / (σ + E.δ) ^ 2 < 0 := by
  have hδ := E.δ_pos
  have hd : σ + E.δ ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id' σ).add_const E.δ).inv hd
    have h2 := h.const_mul (E.δ * E.π i * E.π j)
    convert h2 using 1
    · funext x; simp only [nss, hij, ↓reduceIte, div_eq_mul_inv, Pi.inv_apply]
    · field_simp
  · have := E.π_pos i
    have := E.π_pos j
    have : 0 < (σ + E.δ) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by nlinarith [mul_pos (mul_pos hδ (E.π_pos i)) (E.π_pos j)])
      this

/-- Nosal and Rocheteau (2011), p. 325: `∂n_ii/∂σ = δπ_i(1 − π_i)/(σ + δ)²`. -/
theorem hasDerivAt_nss_diag (i : ι) {σ : ℝ} (hσ : 0 ≤ σ) :
    HasDerivAt (fun σ => nss E σ i i) (E.δ * E.π i * (1 - E.π i) / (σ + E.δ) ^ 2) σ := by
  have hδ := E.δ_pos
  have hd : σ + E.δ ≠ 0 := by positivity
  have heq : (fun σ => nss E σ i i) =ᶠ[𝓝 σ]
      fun σ => E.π i - E.δ * E.π i * (1 - E.π i) * (σ + E.δ)⁻¹ := by
    filter_upwards [Ioi_mem_nhds (by linarith : -E.δ < σ)] with x hx
    have hx' : x + E.δ ≠ 0 := by have : -E.δ < x := hx; linarith
    simp only [nss, ↓reduceIte]
    field_simp
    ring
  have h := (((hasDerivAt_id' σ).add_const E.δ).inv hd).const_mul (E.δ * E.π i * (1 - E.π i))
  have h3 := (hasDerivAt_const σ (E.π i)).sub h
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  convert h3 using 1
  field_simp
  ring

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: `∂n_ii/∂σ > 0` iff `π_i < 1`, i.e. iff some other type
has positive probability. -/
theorem deriv_nss_diag_pos_iff (i : ι) {σ : ℝ} (hσ : 0 ≤ σ) :
    0 < E.δ * E.π i * (1 - E.π i) / (σ + E.δ) ^ 2 ↔ E.π i < 1 := by
  have hδ := E.δ_pos
  have hπ := E.π_pos i
  have : 0 < (σ + E.δ) ^ 2 := by positivity
  rw [div_pos_iff_of_pos_right this]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    nlinarith [mul_pos hδ hπ]
  · intro h
    have : 0 < 1 - E.π i := by linarith
    positivity

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: with at least two types every `π_i < 1`. -/
theorem pi_lt_one_of_ne {i j : ι} (hij : i ≠ j) : E.π i < 1 := by
  classical
  have h := sum_erase_pi E i
  have hj : E.π j ≤ ∑ k ∈ Finset.univ.erase i, E.π k :=
    Finset.single_le_sum (fun k _ => (E.π_pos k).le) (Finset.mem_erase.mpr ⟨Ne.symm hij,
      Finset.mem_univ j⟩)
  linarith [E.π_pos j]

/-- Nosal and Rocheteau (2011), p. 325 (correction): with a single type, `n_ii = 1` for every
`σ`, so `∂n_ii/∂σ = 0`: "`∂n_ii/∂σ > 0`" needs at least two types. -/
theorem nss_diag_const_of_subsingleton [Subsingleton ι] (i : ι) {σ : ℝ} (hσ : 0 ≤ σ) :
    nss E σ i i = 1 ∧ HasDerivAt (fun σ => nss E σ i i) 0 σ := by
  have hπ : E.π i = 1 := by
    have h := E.π_sum
    rw [Finset.sum_eq_single i (fun b _ hb => absurd (Subsingleton.elim b i) hb)
      (fun h => absurd (Finset.mem_univ i) h)] at h
    exact h
  have h := hasDerivAt_nss_diag E i hσ
  rw [hπ, sub_self, mul_zero, zero_div] at h
  refine ⟨?_, h⟩
  have hd : σ + E.δ ≠ 0 := by have := E.δ_pos; positivity
  simp only [nss, ↓reduceIte, hπ]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 326: as `σ → ∞`, `n_ii → π_i`. -/
theorem tendsto_nss_diag (i : ι) : Tendsto (fun σ => nss E σ i i) atTop (𝓝 (E.π i)) := by
  have hδ := E.δ_pos
  have hinv : Tendsto (fun σ => (σ + E.δ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h := (tendsto_const_nhds (x := E.π i)).sub (hinv.const_mul (E.δ * E.π i * (1 - E.π i)))
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with σ hσ
  have hd : σ + E.δ ≠ 0 := by positivity
  simp only [nss, ↓reduceIte]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 326: as `σ → ∞`, `n_ij → 0` for `j ≠ i`. -/
theorem tendsto_nss_offdiag {i j : ι} (hij : i ≠ j) :
    Tendsto (fun σ => nss E σ i j) atTop (𝓝 0) := by
  have hinv : Tendsto (fun σ => (σ + E.δ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h := hinv.const_mul (E.δ * E.π i * E.π j)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun σ => ?_)
  simp only [nss, hij, ↓reduceIte, div_eq_mul_inv]

/-! ### Market clearing (12.19) -/

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325, eq. (12.19): if the rows sum to `π_i`,
`Σ_ij n_ij k_i = Σ_i π_i k_i`, so market clearing `Σ_ij n_ij k_i = K` is `Σ_i π_i k_i = K`. -/
theorem clearing_1219 (n : ι → ι → ℝ) (hrow : ∀ i, rowSum n i = E.π i) (k : ι → ℝ) :
    ∑ i, ∑ j, n i j * k i = ∑ i, E.π i * k i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, ← hrow i, rowSum]

/-- Nosal and Rocheteau (2011), p. 325: aggregate demand `Σ_i π_i (G_i)⁻¹(rp)` for marginal
products `G_i` (here `f̄_i'`, or `f_i'` in the frictionless limit). -/
noncomputable def aggDemand (G : ι → ℝ → ℝ) (p : ℝ) : ℝ := ∑ i, E.π i * margInv (G i) (E.r * p)

variable {E}

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: aggregate demand is strictly decreasing in `p > 0`. -/
theorem aggDemand_strictAntiOn [Nonempty ι] {G : ι → ℝ → ℝ} (hG : ∀ i, IsMarginal (G i)) :
    StrictAntiOn (aggDemand E G) (Set.Ioi 0) := by
  intro p1 hp1 p2 hp2 hlt
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  exact mul_lt_mul_of_pos_left (margInv_strictAntiOn (hG i)
    (Set.mem_Ioi.mpr (mul_pos E.r_pos hp1)) (Set.mem_Ioi.mpr (mul_pos E.r_pos hp2))
    (mul_lt_mul_of_pos_left hlt E.r_pos)) (E.π_pos i)

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: aggregate demand is continuous in `p > 0`. -/
theorem aggDemand_continuousOn {G : ι → ℝ → ℝ} (hG : ∀ i, IsMarginal (G i)) :
    ContinuousOn (aggDemand E G) (Set.Ioi 0) := by
  unfold aggDemand
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
  exact (margInv_continuousOn (hG i)).comp (continuousOn_const.mul continuousOn_id)
    fun p hp => Set.mem_Ioi.mpr (mul_pos E.r_pos hp)

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: aggregate demand tends to `∞` as `p → 0⁺`. -/
theorem tendsto_aggDemand_zero [Nonempty ι] {G : ι → ℝ → ℝ} (hG : ∀ i, IsMarginal (G i)) :
    Tendsto (aggDemand E G) (𝓝[>] 0) atTop := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hrp : Tendsto (fun p => E.r * p) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := ((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).const_mul E.r
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact mul_pos E.r_pos hp
  have h1 := ((tendsto_margInv_zero (hG i0)).comp hrp).const_mul_atTop (E.π_pos i0)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact Finset.single_le_sum (f := fun i => E.π i * margInv (G i) (E.r * p))
    (fun i _ => (mul_pos (E.π_pos i) (margInv_spec (hG i) (mul_pos E.r_pos hp)).1).le)
    (Finset.mem_univ i0)

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: aggregate demand tends to `0` as `p → ∞`. -/
theorem tendsto_aggDemand_atTop {G : ι → ℝ → ℝ} (hG : ∀ i, IsMarginal (G i)) :
    Tendsto (aggDemand E G) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    ((tendsto_margInv_atTop (hG i)).comp (tendsto_id.const_mul_atTop E.r_pos)).const_mul (E.π i)
  simp only [mul_zero, Finset.sum_const_zero] at h
  exact h

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: for every `K > 0` there is a unique price `p > 0` with
`Σ_i π_i (G_i)⁻¹(rp) = K`. -/
theorem existsUnique_clearing [Nonempty ι] {G : ι → ℝ → ℝ} (hG : ∀ i, IsMarginal (G i))
    {K : ℝ} (hK : 0 < K) : ∃! p, 0 < p ∧ aggDemand E G p = K := by
  obtain ⟨a, ha, ha0⟩ := ((tendsto_aggDemand_zero (E := E) hG).eventually
    (eventually_gt_atTop K)).and self_mem_nhdsWithin |>.exists
  obtain ⟨b, hb, hab⟩ := ((tendsto_aggDemand_atTop (E := E) hG).eventually
    (gt_mem_nhds hK)).and (eventually_gt_atTop a) |>.exists
  have ha0' : 0 < a := ha0
  have hcont : ContinuousOn (aggDemand E G) (Set.Icc a b) :=
    (aggDemand_continuousOn hG).mono fun x hx => lt_of_lt_of_le ha0' hx.1
  obtain ⟨c, hc, hDc⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
  refine ⟨c, ⟨lt_of_lt_of_le ha0' hc.1, hDc⟩, ?_⟩
  rintro y ⟨hy, hDy⟩
  exact (aggDemand_strictAntiOn hG).injOn hy (lt_of_lt_of_le ha0' hc.1) (hDy.trans hDc.symm)

variable (E) in
open Classical in
/-- Nosal and Rocheteau (2011), p. 325: the market-clearing price (the unique `p > 0` with
`Σ_i π_i (G_i)⁻¹(rp) = K` when it exists; `0` otherwise). -/
noncomputable def clearingPrice (G : ι → ℝ → ℝ) (K : ℝ) : ℝ :=
  if h : ∃ p, 0 < p ∧ aggDemand E G p = K then Classical.choose h else 0

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: the market-clearing price is positive and clears the
market. -/
theorem clearingPrice_spec [Nonempty ι] {G : ι → ℝ → ℝ} (hG : ∀ i, IsMarginal (G i)) {K : ℝ}
    (hK : 0 < K) : 0 < clearingPrice E G K ∧ aggDemand E G (clearingPrice E G K) = K := by
  have h := (existsUnique_clearing (E := E) hG hK).exists
  simp only [clearingPrice, h, ↓reduceDIte]
  exact Classical.choose_spec h

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326 (continuity of the price in the marginal products): if
`G a → G∞` pointwise on `(0, ∞)`, then the market-clearing prices converge. -/
theorem tendsto_clearingPrice [Nonempty ι] {α : Type*} {l : Filter α} {G : α → ι → ℝ → ℝ}
    {Ginf : ι → ℝ → ℝ} (hG : ∀ᶠ a in l, ∀ i, IsMarginal (G a i))
    (hGinf : ∀ i, IsMarginal (Ginf i))
    (hpt : ∀ i k, 0 < k → Tendsto (fun a => G a i k) l (𝓝 (Ginf i k))) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun a => clearingPrice E (G a) K) l (𝓝 (clearingPrice E Ginf K)) := by
  obtain ⟨hp0, hD0⟩ := clearingPrice_spec (E := E) hGinf hK
  have hDpt : ∀ p, 0 < p → Tendsto (fun a => aggDemand E (G a) p) l
      (𝓝 (aggDemand E Ginf p)) := by
    intro p hp
    exact tendsto_finsetSum Finset.univ fun i _ => (tendsto_margInv_of_tendsto
      (hG.mono fun a ha => ha i) (hGinf i) (hpt i) tendsto_const_nhds
      (mul_pos E.r_pos hp)).const_mul (E.π i)
  rw [tendsto_order]
  constructor
  · intro c hc
    rcases le_or_gt c 0 with h0 | h0
    · filter_upwards [hG] with a ha
      exact lt_of_le_of_lt h0 (clearingPrice_spec ha hK).1
    · have hDc : K < aggDemand E Ginf c := by
        rw [← hD0]; exact aggDemand_strictAntiOn (E := E) hGinf h0 hp0 hc
      filter_upwards [hG, (hDpt c h0).eventually (lt_mem_nhds hDc)] with a ha hca
      obtain ⟨hpa, hDa⟩ := clearingPrice_spec ha hK
      by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with h | h
      · have := aggDemand_strictAntiOn (E := E) ha hpa h0 h
        linarith
      · rw [h] at hDa; linarith
  · intro c hc
    have hc0 : 0 < c := lt_trans hp0 hc
    have hDc : aggDemand E Ginf c < K := by
      rw [← hD0]; exact aggDemand_strictAntiOn (E := E) hGinf hp0 hc0 hc
    filter_upwards [hG, (hDpt c hc0).eventually (gt_mem_nhds hDc)] with a ha hca
    obtain ⟨hpa, hDa⟩ := clearingPrice_spec ha hK
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h | h
    · have := aggDemand_strictAntiOn (E := E) ha hc0 hpa h
      linarith
    · rw [← h] at hDa; linarith

/-! ### The steady-state equilibrium -/

variable {T : Tech ι}

/-- Nosal and Rocheteau (2011), p. 325 ("there exists a unique steady-state equilibrium"): for
`σ > 0`, `θ ∈ [0, 1]` and `K > 0`, with the Inada conditions, there is a unique price `p > 0`
clearing the market `Σ_ij n_ij k_i(p) = K` at the steady-state distribution (12.17)–(12.18) and
the demands `k_i(p) = f̄_i'⁻¹(rp)` (the distribution is unique by `flowBalance_iff`). -/
theorem steadyState_existsUnique [Nonempty ι] (S : SmoothTech T) {σ θ K : ℝ} (hσ : 0 < σ)
    (hθ1 : θ ≤ 1) (hK : 0 < K) :
    ∃! p, 0 < p ∧ ∑ i, ∑ j, nss E σ i j * demand E S (σ * (1 - θ)) p i = K := by
  have hs : 0 ≤ σ * (1 - θ) := mul_nonneg hσ.le (by linarith)
  have hG : ∀ i, IsMarginal (fbar E S.f' (σ * (1 - θ)) i) := fun i => fbar_isMarginal S hs i
  have heq : ∀ p, ∑ i, ∑ j, nss E σ i j * demand E S (σ * (1 - θ)) p i =
      aggDemand E (fun i => fbar E S.f' (σ * (1 - θ)) i) p := by
    intro p
    rw [clearing_1219 E _ (nss_row_sum E hσ.le)]
    rfl
  simp only [heq]
  exact existsUnique_clearing hG hK

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326, eq. (12.20): for `θ < 1` and `p > 0`, as `σ → ∞`,
`k_i → f_i'⁻¹(rp)`, the frictionless choice with `f_i'(k_i) = rp`. -/
theorem tendsto_demand_sigma (S : SmoothTech T) {θ p : ℝ} (hθ : θ < 1) (hp : 0 < p) (i : ι) :
    Tendsto (fun σ => demand E S (σ * (1 - θ)) p i) atTop
      (𝓝 (margInv (S.f' i) (E.r * p))) := by
  have hs : Tendsto (fun σ : ℝ => σ * (1 - θ)) atTop atTop :=
    tendsto_id.atTop_mul_const (by linarith)
  refine tendsto_margInv_of_tendsto ?_ (S.isMarginal i)
    (fun k _ => (tendsto_fbar E S.f' i k).comp hs) tendsto_const_nhds (mul_pos E.r_pos hp)
  filter_upwards [hs.eventually (eventually_ge_atTop 0)] with σ hσ
  exact fbar_isMarginal S hσ i

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326: for `θ < 1` and `K > 0`, as `σ → ∞` the equilibrium
price converges to the Walrasian price, the solution of `Σ_i π_i f_i'⁻¹(rp) = K`. -/
theorem tendsto_price_sigma [Nonempty ι] (S : SmoothTech T) {θ K : ℝ} (hθ : θ < 1)
    (hK : 0 < K) :
    Tendsto (fun σ => clearingPrice E (fun i => fbar E S.f' (σ * (1 - θ)) i) K) atTop
      (𝓝 (clearingPrice E S.f' K)) := by
  have hs : Tendsto (fun σ : ℝ => σ * (1 - θ)) atTop atTop :=
    tendsto_id.atTop_mul_const (by linarith)
  refine tendsto_clearingPrice ?_ (fun i => S.isMarginal i)
    (fun i k _ => (tendsto_fbar E S.f' i k).comp hs) hK
  filter_upwards [hs.eventually (eventually_ge_atTop 0)] with σ hσ
  exact fun i => fbar_isMarginal S hσ i

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326: for `θ < 1`, as `σ → ∞` the equilibrium holdings
`k_i(σ) = f̄_i'⁻¹(r p(σ))` converge to the Walrasian holdings `f_i'⁻¹(r p∞)`. -/
theorem tendsto_eqDemand_sigma [Nonempty ι] (S : SmoothTech T) {θ K : ℝ} (hθ : θ < 1)
    (hK : 0 < K) (i : ι) :
    Tendsto (fun σ => demand E S (σ * (1 - θ))
        (clearingPrice E (fun i => fbar E S.f' (σ * (1 - θ)) i) K) i) atTop
      (𝓝 (margInv (S.f' i) (E.r * clearingPrice E S.f' K))) := by
  have hs : Tendsto (fun σ : ℝ => σ * (1 - θ)) atTop atTop :=
    tendsto_id.atTop_mul_const (by linarith)
  refine tendsto_margInv_of_tendsto ?_ (S.isMarginal i)
    (fun k _ => (tendsto_fbar E S.f' i k).comp hs)
    ((tendsto_price_sigma S hθ hK).const_mul E.r)
    (mul_pos E.r_pos (clearingPrice_spec (fun i => S.isMarginal i) hK).1)
  filter_upwards [hs.eventually (eventually_ge_atTop 0)] with σ hσ
  exact fbar_isMarginal S hσ i

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 322, eq. (12.12): `f̄_{s(a)}(x(a)) → f_i(x₀)` if `s(a) → ∞`
and every `f_j(x(a)) → f_j(x₀)`. -/
theorem tendsto_fbar_comp {α : Type*} {l : Filter α} (f : ι → ℝ → ℝ) {s x : α → ℝ} {x0 : ℝ}
    (hs : Tendsto s l atTop) (hx : ∀ j, Tendsto (fun a => f j (x a)) l (𝓝 (f j x0))) (i : ι) :
    Tendsto (fun a => fbar E f (s a) i (x a)) l (𝓝 (f i x0)) := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have hinv : Tendsto (fun a => (E.r + s a + E.δ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ hs))
  have havg : Tendsto (fun a => avg E (fun j => f j (x a))) l (𝓝 (avg E (fun j => f j x0))) :=
    tendsto_finsetSum Finset.univ fun j _ => (hx j).const_mul (E.π j)
  have h := (hx i).sub ((((hx i).sub havg).const_mul E.δ).mul hinv)
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hs.eventually (eventually_ge_atTop 0)] with a ha
  have : E.r + s a + E.δ ≠ 0 := by positivity
  simp only [fbar]
  field_simp
  ring

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326 ("from (12.14) we see that `φ_i(k) → 0` for all `k` and `i`
when `σ → ∞`"): for `θ < 1`, at the equilibrium price and holdings, the fee (12.14) of a type-`i`
investor holding `k` tends to `0`. -/
theorem tendsto_fee_sigma [Nonempty ι] (S : SmoothTech T) {θ K : ℝ} (hθ : θ < 1) (hK : 0 < K)
    (i : ι) (k : ℝ) :
    Tendsto (fun σ => θ / (E.r + σ * (1 - θ)) *
      (fbar E T.f (σ * (1 - θ)) i (demand E S (σ * (1 - θ))
          (clearingPrice E (fun i => fbar E S.f' (σ * (1 - θ)) i) K) i) -
        fbar E T.f (σ * (1 - θ)) i k -
        E.r * clearingPrice E (fun i => fbar E S.f' (σ * (1 - θ)) i) K *
          (demand E S (σ * (1 - θ))
            (clearingPrice E (fun i => fbar E S.f' (σ * (1 - θ)) i) K) i - k))) atTop
      (𝓝 0) := by
  have hs : Tendsto (fun σ : ℝ => σ * (1 - θ)) atTop atTop :=
    tendsto_id.atTop_mul_const (by linarith)
  have hk' := tendsto_eqDemand_sigma (E := E) S hθ hK i
  have hp := tendsto_price_sigma (E := E) S hθ hK
  set kinf := margInv (S.f' i) (E.r * clearingPrice E S.f' K)
  have hkpos : 0 < kinf :=
    (margInv_spec (S.isMarginal i) (mul_pos E.r_pos
      (clearingPrice_spec (fun i => S.isMarginal i) hK).1)).1
  have hcont : ∀ j, Tendsto (fun σ => T.f j (demand E S (σ * (1 - θ))
      (clearingPrice E (fun i => fbar E S.f' (σ * (1 - θ)) i) K) i)) atTop
      (𝓝 (T.f j kinf)) := fun j =>
    ((T.cont j).continuousAt (Ici_mem_nhds hkpos)).tendsto.comp hk'
  have h1 := tendsto_fbar_comp (E := E) T.f hs hcont i
  have h2 := tendsto_fbar_comp (E := E) T.f hs (x := fun _ => k) (x0 := k)
    (fun j => tendsto_const_nhds) i
  have hB := (h1.sub h2).sub ((hp.const_mul E.r).mul (hk'.sub (tendsto_const_nhds (x := k))))
  have hfac : Tendsto (fun σ => θ / (E.r + σ * (1 - θ))) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hs))
  have := hfac.mul hB
  rw [zero_mul] at this
  exact this

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326 (correction): at `θ = 1` the effective contact rate is
`0`, so `f̄_i` and `k_i` do not depend on `σ` and the fee (12.14) is the same for every `σ`. -/
theorem fee_theta_one_const (f : ι → ℝ → ℝ) (p : ℝ) (kt : ι → ℝ) (i : ι) (k σ : ℝ) :
    1 / (E.r + σ * (1 - 1)) * (fbar E f (σ * (1 - 1)) i (kt i) - fbar E f (σ * (1 - 1)) i k -
      E.r * p * (kt i - k)) =
      1 / E.r * (fbar E f 0 i (kt i) - fbar E f 0 i k - E.r * p * (kt i - k)) := by
  simp only [sub_self, mul_zero, add_zero]

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326 (correction): at `θ = 1`, for `p > 0` and `k ≠ k_i`, the
fee (12.14) is positive and constant in `σ`, so it does not tend to `0` as `σ → ∞`: the book's
"`φ_i(k) → 0` when `σ → ∞`" needs `θ < 1`. -/
theorem not_tendsto_fee_theta_one (S : SmoothTech T) {p : ℝ} (hp : 0 < p) (i : ι) {k : ℝ}
    (hk : 0 ≤ k) (hne : k ≠ demand E S 0 p i) :
    ¬ Tendsto (fun σ => 1 / (E.r + σ * (1 - 1)) *
      (fbar E T.f (σ * (1 - 1)) i (demand E S (σ * (1 - 1)) p i) -
        fbar E T.f (σ * (1 - 1)) i k - E.r * p * (demand E S (σ * (1 - 1)) p i - k))) atTop
      (𝓝 0) := by
  intro h
  simp only [sub_self, mul_zero, add_zero] at h
  have h0 := tendsto_nhds_unique tendsto_const_nhds h
  have hlt := demand_strict_max (E := E) S le_rfl hp i k hk hne
  have hr := E.r_pos
  have : 0 < 1 / E.r * (fbar E T.f 0 i (demand E S 0 p i) - fbar E T.f 0 i k -
      E.r * p * (demand E S 0 p i - k)) := by
    apply mul_pos (by positivity)
    linarith
  linarith

/-! ### Dealers' value (12.2) -/

variable (E) in
/-- Nosal and Rocheteau (2011), p. 320, eq. (12.2): in a steady state the dealer's value
`V^d = (σ/r) Σ_ij n_ij φ_j(k_i)` (a dealer meets a random investor at rate `σ`; the investor in
state `ij` pays the fee `φ_j(k_i)`). -/
noncomputable def dealerValue (σ : ℝ) (n : ι → ι → ℝ) (φ : ι → ℝ → ℝ) (kt : ι → ℝ) : ℝ :=
  σ / E.r * ∑ i, ∑ j, n i j * φ j (kt i)

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 320, eq. (12.2): `rV^d = σ Σ_ij n_ij φ_j(k_i)`, and the dealer's
value is nonnegative when the measures and the fees are. -/
theorem dealerValue_nonneg {σ : ℝ} (hσ : 0 ≤ σ) {n : ι → ι → ℝ} {φ : ι → ℝ → ℝ} {kt : ι → ℝ}
    (hn : ∀ i j, 0 ≤ n i j) (hφ : ∀ i j, 0 ≤ φ j (kt i)) :
    E.r * dealerValue E σ n φ kt = σ * ∑ i, ∑ j, n i j * φ j (kt i) ∧
      0 ≤ dealerValue E σ n φ kt := by
  have hr := E.r_pos
  refine ⟨by simp only [dealerValue]; field_simp, ?_⟩
  exact mul_nonneg (div_nonneg hσ hr.le) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hn i j) (hφ i j))

end NosalRocheteau.OTCMarkets.SteadyState

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Trading frictions and asset prices

Nosal and Rocheteau (2011), Chapter 12, Section 12.3, pp. 326–329, eqs. (12.21)–(12.25).

With technologies `f_j(k) = A_j h(k)`, `f̄_j(k) = ā_j h(k)` where
`ā_j = [(r + s)A_j + δĀ]/(r + s + δ) = Ā + w(A_j − Ā)`, `w = (r + s)/(r + s + δ)`,
`Ā = Σ_j π_j A_j` and `s = σ(1 − θ)` (`fbar_mul`, `ab_eq`).

* **Cobb–Douglas (12.21)–(12.22).** `k_j = (αā_j/(rp))^(1/(1−α))` (`demand_cd`), the power mean
  of the frictionless `k_j^∞` and `k̄` (`demand_cd_powerMean`); for `θ < 1`, `k_j` increases with
  `σ` iff `A_j > Ā` and decreases iff `A_j < Ā` (`demand_cd_lt_iff`, `demand_cd_gt_iff`). At
  `θ = 1` it does not depend on `σ` (`demand_theta_one`, `cd_theta_one_counterex`): the
  book's claim needs `θ < 1`. The price is (12.22) (`priceCD_eq_1222`, `clearingPrice_cd`); the
  bracketed terms have constant mean `αĀ/r` (`avg_bracket`); the price is nondecreasing in `σ`
  (`priceCD_mono`) and strictly increasing if `θ < 1` and `A` is not constant
  (`priceCD_strictMono`), by Jensen's inequality for the convex `x^(1/(1−α))` applied to the
  mean-preserving spread `Ā + w(A_j − Ā)` (`convex_spread_le`, `strictConvex_spread_lt`).
* **Logarithmic case (12.23)–(12.24).** `k_j = ā_j/(rp) − 1` (`log_isMaxOn`); with interior
  holdings the price is `p = Ā/(r(1 + K))` (`price_log_1224`) and conversely this price clears the
  market whenever the holdings are interior (`price_log_exists`): independent of `σ` and `θ`.
* **Linear case (12.25).** An equilibrium has `k_j = 0` for `j ≠ I`, `k_I = K/π_I` and
  `rp = ā_I` (`linear_equilibrium_iff`), i.e. (12.25); `∂p/∂σ > 0` (needs `θ < 1`),
  `∂p/∂θ < 0`, `∂p/∂δ < 0` (`hasDerivAt_linPrice_sigma`, `hasDerivAt_linPrice_theta`,
  `hasDerivAt_linPrice_delta`).
-/

namespace NosalRocheteau.OTCMarkets.AssetPrices

open Filter Topology NosalRocheteau.OTCMarkets.Valuation NosalRocheteau.OTCMarkets.SteadyState

variable {ι : Type*} [Fintype ι] (E : Econ ι)

/-- Nosal and Rocheteau (2011), p. 326: `ā_j = [(r + s)A_j + δĀ]/(r + s + δ)`, the expected
productivity entering (12.21). -/
noncomputable def ab (A : ι → ℝ) (s : ℝ) (j : ι) : ℝ :=
  ((E.r + s) * A j + E.δ * avg E A) / (E.r + s + E.δ)

/-- Nosal and Rocheteau (2011), p. 326: the weight `w = (r + s)/(r + s + δ)` on current
productivity. -/
noncomputable def wt (s : ℝ) : ℝ := (E.r + s) / (E.r + s + E.δ)

/-- Nosal and Rocheteau (2011), p. 326: for technologies `A_j h(k)`, `f̄_j(k) = ā_j h(k)`. -/
theorem fbar_mul (A : ι → ℝ) (h : ℝ → ℝ) (s : ℝ) (j : ι) (k : ℝ) :
    fbar E (fun j k => A j * h k) s j k = ab E A s j * h k := by
  simp only [fbar, ab, avg]
  have : ∑ x, E.π x * (A x * h k) = (∑ x, E.π x * A x) * h k := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [this]
  ring

/-- Nosal and Rocheteau (2011), p. 327: `ā_j = Ā + w(A_j − Ā)`. -/
theorem ab_eq (A : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) (j : ι) :
    ab E A s j = avg E A + wt E s * (A j - avg E A) := by
  have : E.r + s + E.δ ≠ 0 := by have := E.r_pos; have := E.δ_pos; positivity
  simp only [ab, wt]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 326: `0 < w < 1` for `s ≥ 0`. -/
theorem wt_mem {s : ℝ} (hs : 0 ≤ s) : 0 < wt E s ∧ wt E s < 1 := by
  have := E.r_pos
  have := E.δ_pos
  refine ⟨by unfold wt; positivity, ?_⟩
  unfold wt
  rw [div_lt_one (by positivity)]
  linarith

/-- Nosal and Rocheteau (2011), p. 326: `w` is strictly increasing in `s ≥ 0`. -/
theorem wt_lt {s1 s2 : ℝ} (h1 : 0 ≤ s1) (h12 : s1 < s2) : wt E s1 < wt E s2 := by
  have : 0 ≤ s2 := by linarith
  have := E.r_pos
  have := E.δ_pos
  unfold wt
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 326: `Ā > 0` if every `A_j > 0`. -/
theorem avg_pos {A : ι → ℝ} [Nonempty ι] (hA : ∀ j, 0 < A j) : 0 < avg E A :=
  Finset.sum_pos (fun j _ => mul_pos (E.π_pos j) (hA j)) Finset.univ_nonempty

/-- Nosal and Rocheteau (2011), p. 326: `ā_j > 0` if every `A_j > 0`. -/
theorem ab_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {s : ℝ} (hs : 0 ≤ s) (j : ι) :
    0 < ab E A s j := by
  have := E.r_pos
  have := E.δ_pos
  have := avg_pos E hA
  have := hA j
  unfold ab
  positivity

/-- Nosal and Rocheteau (2011), p. 327: the mean of `ā_j` is `Ā`. -/
theorem avg_ab (A : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) : avg E (ab E A s) = avg E A :=
  avg_fbar E (fun j (_ : ℝ) => A j) hs 0

/-- Nosal and Rocheteau (2011), p. 327: `ā_{j}(s₁) < ā_j(s₂)` for `s₁ < s₂` iff `A_j > Ā`. -/
theorem ab_lt_iff (A : ι → ℝ) {s1 s2 : ℝ} (h1 : 0 ≤ s1) (h12 : s1 < s2) (j : ι) :
    ab E A s1 j < ab E A s2 j ↔ avg E A < A j := by
  have hw := wt_lt E h1 h12
  rw [ab_eq E A h1, ab_eq E A (h1.trans h12.le), ← sub_pos]
  have key : avg E A + wt E s2 * (A j - avg E A) - (avg E A + wt E s1 * (A j - avg E A)) =
      (wt E s2 - wt E s1) * (A j - avg E A) := by ring
  rw [key, mul_pos_iff_of_pos_left (by linarith), sub_pos]

/-- Nosal and Rocheteau (2011), p. 327: `ā_j(s₂) < ā_j(s₁)` for `s₁ < s₂` iff `A_j < Ā`. -/
theorem ab_gt_iff (A : ι → ℝ) {s1 s2 : ℝ} (h1 : 0 ≤ s1) (h12 : s1 < s2) (j : ι) :
    ab E A s2 j < ab E A s1 j ↔ A j < avg E A := by
  have hw := wt_lt E h1 h12
  rw [ab_eq E A h1, ab_eq E A (h1.trans h12.le), ← sub_pos]
  have key : avg E A + wt E s1 * (A j - avg E A) - (avg E A + wt E s2 * (A j - avg E A)) =
      (wt E s2 - wt E s1) * (avg E A - A j) := by ring
  rw [key, mul_pos_iff_of_pos_left (by linarith), sub_pos]

/-! ### Cobb–Douglas: demands (12.21) -/

/-- Nosal and Rocheteau (2011), p. 326: `(x^(1/(1−α)))^(α−1) = x⁻¹` for `x ≥ 0`, `α < 1`. -/
theorem rpow_beta_alpha_sub_one {α x : ℝ} (h1 : α < 1) (hx : 0 ≤ x) :
    (x ^ (1 / (1 - α))) ^ (α - 1) = x⁻¹ := by
  rw [← Real.rpow_mul hx, show 1 / (1 - α) * (α - 1) = -1 by
    field_simp [show 1 - α ≠ 0 by linarith]; ring, Real.rpow_neg_one]

/-- Nosal and Rocheteau (2011), p. 327: `(x^(1/(1−α)))^(1−α) = x` for `x ≥ 0`, `α < 1`. -/
theorem rpow_beta_one_sub {α x : ℝ} (h1 : α < 1) (hx : 0 ≤ x) :
    (x ^ (1 / (1 - α))) ^ (1 - α) = x := by
  rw [← Real.rpow_mul hx, show 1 / (1 - α) * (1 - α) = 1 by
    field_simp [show 1 - α ≠ 0 by linarith], Real.rpow_one]

/-- Nosal and Rocheteau (2011), p. 327: `(x^(1−α))^(1/(1−α)) = x` for `x ≥ 0`, `α < 1`. -/
theorem rpow_one_sub_beta {α x : ℝ} (h1 : α < 1) (hx : 0 ≤ x) :
    (x ^ (1 - α)) ^ (1 / (1 - α)) = x := by
  rw [← Real.rpow_mul hx, show (1 - α) * (1 / (1 - α)) = 1 by
    field_simp [show 1 - α ≠ 0 by linarith], Real.rpow_one]

/-- Nosal and Rocheteau (2011), p. 326, eq. (12.21): with `f_j(k) = A_j k^α`, the demand of a
type-`j` investor is `k_j = [α ā_j/(rp)]^(1/(1−α))`. -/
theorem demand_cd [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (j : ι) :
    demand E (cobbDouglasSmooth A hA α h0 h1) s p j =
      (α * ab E A s j / (E.r * p)) ^ (1 / (1 - α)) := by
  have hr := E.r_pos
  have hab := ab_pos E hA hs j
  have hx : 0 < α * ab E A s j / (E.r * p) := by positivity
  unfold demand
  rw [margInv_eq_iff (fbar_isMarginal _ hs j) (mul_pos hr hp) (Real.rpow_pos_of_pos hx _)]
  have := fbar_mul E A (fun k => α * k ^ (α - 1)) s j
    ((α * ab E A s j / (E.r * p)) ^ (1 / (1 - α)))
  simp only [cobbDouglasSmooth]
  rw [this, rpow_beta_alpha_sub_one h1 hx.le]
  field_simp

/-- Nosal and Rocheteau (2011), p. 327: `k_j` is the power mean
`[w (k_j^∞)^(1−α) + (1 − w) k̄^(1−α)]^(1/(1−α))` of the frictionless holdings
`k_j^∞ = (αA_j/(rp))^(1/(1−α))` and `k̄ = (αĀ/(rp))^(1/(1−α))`. -/
theorem demand_cd_powerMean [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (j : ι) :
    demand E (cobbDouglasSmooth A hA α h0 h1) s p j =
      (wt E s * ((α * A j / (E.r * p)) ^ (1 / (1 - α))) ^ (1 - α) +
        (1 - wt E s) * ((α * avg E A / (E.r * p)) ^ (1 / (1 - α))) ^ (1 - α)) ^
        (1 / (1 - α)) := by
  have hr := E.r_pos
  have := avg_pos E hA
  have := hA j
  rw [demand_cd E A hA h0 h1 hs hp j, rpow_beta_one_sub h1 (by positivity),
    rpow_beta_one_sub h1 (by positivity), ab_eq E A hs]
  congr 1
  field_simp
  ring

/-- Nosal and Rocheteau (2011), pp. 326–327: for `θ < 1`, `p > 0` and `0 ≤ σ₁ < σ₂`,
`k_j(σ₁) < k_j(σ₂)` iff `A_j > Ā`: investors with above-average productivity demand more
capital when `σ` rises. -/
theorem demand_cd_lt_iff [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {θ σ1 σ2 p : ℝ} (hθ : θ < 1) (hσ1 : 0 ≤ σ1) (h12 : σ1 < σ2) (hp : 0 < p)
    (j : ι) :
    demand E (cobbDouglasSmooth A hA α h0 h1) (σ1 * (1 - θ)) p j <
        demand E (cobbDouglasSmooth A hA α h0 h1) (σ2 * (1 - θ)) p j ↔ avg E A < A j := by
  have hr := E.r_pos
  have hs1 : 0 ≤ σ1 * (1 - θ) := mul_nonneg hσ1 (by linarith)
  have hs12 : σ1 * (1 - θ) < σ2 * (1 - θ) := mul_lt_mul_of_pos_right h12 (by linarith)
  have hs2 : 0 ≤ σ2 * (1 - θ) := hs1.trans hs12.le
  have hb : 0 < 1 / (1 - α) := by have : 0 < 1 - α := by linarith
                                  positivity
  have hab1 := ab_pos E hA hs1 j
  have hab2 := ab_pos E hA hs2 j
  rw [demand_cd E A hA h0 h1 hs1 hp j, demand_cd E A hA h0 h1 hs2 hp j,
    Real.rpow_lt_rpow_iff (by positivity) (by positivity) hb,
    div_lt_div_iff_of_pos_right (by positivity), mul_lt_mul_iff_right₀ h0]
  exact ab_lt_iff E A hs1 hs12 j

/-- Nosal and Rocheteau (2011), p. 327: for `θ < 1`, `p > 0` and `0 ≤ σ₁ < σ₂`,
`k_j(σ₂) < k_j(σ₁)` iff `A_j < Ā`. -/
theorem demand_cd_gt_iff [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {θ σ1 σ2 p : ℝ} (hθ : θ < 1) (hσ1 : 0 ≤ σ1) (h12 : σ1 < σ2) (hp : 0 < p)
    (j : ι) :
    demand E (cobbDouglasSmooth A hA α h0 h1) (σ2 * (1 - θ)) p j <
        demand E (cobbDouglasSmooth A hA α h0 h1) (σ1 * (1 - θ)) p j ↔ A j < avg E A := by
  have hr := E.r_pos
  have hs1 : 0 ≤ σ1 * (1 - θ) := mul_nonneg hσ1 (by linarith)
  have hs12 : σ1 * (1 - θ) < σ2 * (1 - θ) := mul_lt_mul_of_pos_right h12 (by linarith)
  have hs2 : 0 ≤ σ2 * (1 - θ) := hs1.trans hs12.le
  have hb : 0 < 1 / (1 - α) := by have : 0 < 1 - α := by linarith
                                  positivity
  have hab1 := ab_pos E hA hs1 j
  have hab2 := ab_pos E hA hs2 j
  rw [demand_cd E A hA h0 h1 hs1 hp j, demand_cd E A hA h0 h1 hs2 hp j,
    Real.rpow_lt_rpow_iff (by positivity) (by positivity) hb,
    div_lt_div_iff_of_pos_right (by positivity), mul_lt_mul_iff_right₀ h0]
  exact ab_gt_iff E A hs1 hs12 j

/-- Nosal and Rocheteau (2011), pp. 326–327 (correction): at `θ = 1` the effective contact rate
`σ(1 − θ)` is `0`, so the demand does not depend on `σ`. -/
theorem demand_theta_one {T : Tech ι} (S : SmoothTech T) (σ1 σ2 p : ℝ) (j : ι) :
    demand E S (σ1 * (1 - 1)) p j = demand E S (σ2 * (1 - 1)) p j := by
  simp only [sub_self, mul_zero]

/-- Nosal and Rocheteau (2011), pp. 326–327 (correction, counterexample): "`k_j` increases with
`σ` as long as `A_j > Ā`" fails at `θ = 1`: two equally likely types with `A = (1, 2)`, `α = 1/2`,
`r = δ = 1`: type `1` has `A_1 = 2 > Ā = 3/2`, yet `k_1(σ = 1) = k_1(σ = 2)`. -/
theorem cd_theta_one_counterex :
    let A : Fin 2 → ℝ := fun j => (j : ℝ) + 1
    ∀ (hA : ∀ i, 0 < A i), avg (uniformEcon 1) A < A 1 ∧
      ¬ (demand (uniformEcon 1) (cobbDouglasSmooth A hA (1 / 2) (by norm_num) (by norm_num))
          (1 * (1 - 1)) 1 1 <
        demand (uniformEcon 1) (cobbDouglasSmooth A hA (1 / 2) (by norm_num) (by norm_num))
          (2 * (1 - 1)) 1 1) := by
  intro A hA
  refine ⟨?_, ?_⟩
  · simp only [avg, uniformEcon, A]
    rw [Fin.sum_univ_two]
    norm_num
  · rw [demand_theta_one (uniformEcon 1) _ 1 2]
    exact lt_irrefl _

/-! ### Cobb–Douglas: the price (12.22) -/

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): the price
`p = (Σ_j π_j (αā_j/r)^(1/(1−α)) / K)^(1−α)`. -/
noncomputable def priceCD (A : ι → ℝ) (α K s : ℝ) : ℝ :=
  ((∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α))) / K) ^ (1 - α)

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): the sum `Σ_j π_j (αā_j/r)^(1/(1−α))` is
positive. -/
theorem sumCD_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α s : ℝ} (h0 : 0 < α)
    (hs : 0 ≤ s) : 0 < ∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α)) := by
  have hr := E.r_pos
  refine Finset.sum_pos (fun j _ => mul_pos (E.π_pos j) (Real.rpow_pos_of_pos ?_ _))
    Finset.univ_nonempty
  have := ab_pos E hA hs j
  positivity

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): the printed form
`p = K^(−(1−α)) [Σ_j π_j (αā_j/r)^(1/(1−α))]^(1−α)`. -/
theorem priceCD_eq_1222 [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α K s : ℝ} (h0 : 0 < α)
    (hs : 0 ≤ s) (hK : 0 < K) :
    priceCD E A α K s =
      K ^ (-(1 - α)) * (∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α))) ^ (1 - α) := by
  have hM := sumCD_pos E hA h0 hs
  unfold priceCD
  rw [Real.div_rpow hM.le hK.le, Real.rpow_neg hK.le, div_eq_mul_inv, mul_comm]

/-- Nosal and Rocheteau (2011), p. 327: the price (12.22) is positive. -/
theorem priceCD_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α K s : ℝ} (h0 : 0 < α)
    (hs : 0 ≤ s) (hK : 0 < K) : 0 < priceCD E A α K s :=
  Real.rpow_pos_of_pos (div_pos (sumCD_pos E hA h0 hs) hK) _

/-- Nosal and Rocheteau (2011), p. 327, eqs. (12.19), (12.21)–(12.22): at the price (12.22) the
Cobb–Douglas demands clear the market, `Σ_j π_j k_j = K`. -/
theorem aggDemand_priceCD [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K) :
    aggDemand E (fun i => fbar E (cobbDouglasSmooth A hA α h0 h1).f' s i)
      (priceCD E A α K s) = K := by
  have hr := E.r_pos
  have hM := sumCD_pos E hA h0 hs
  have hp := priceCD_pos E hA h0 hs hK
  have hpb : priceCD E A α K s ^ (1 / (1 - α)) =
      (∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α))) / K :=
    rpow_one_sub_beta h1 (div_pos hM hK).le
  have hterm : ∀ j, E.π j * margInv (fbar E (cobbDouglasSmooth A hA α h0 h1).f' s j)
      (E.r * priceCD E A α K s) = E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α)) /
        ((∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α))) / K) := by
    intro j
    have := ab_pos E hA hs j
    have hd := demand_cd E A hA h0 h1 hs hp j
    unfold demand at hd
    rw [hd, show α * ab E A s j / (E.r * priceCD E A α K s) =
      (α * ab E A s j / E.r) / priceCD E A α K s by field_simp,
      Real.div_rpow (by positivity) hp.le, hpb]
    ring
  unfold aggDemand
  simp only [hterm]
  rw [← Finset.sum_div]
  field_simp

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): the market-clearing price of the
Cobb–Douglas economy is (12.22). -/
theorem clearingPrice_cd [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K) :
    clearingPrice E (fun i => fbar E (cobbDouglasSmooth A hA α h0 h1).f' s i) K =
      priceCD E A α K s := by
  have hG : ∀ i, IsMarginal (fbar E (cobbDouglasSmooth A hA α h0 h1).f' s i) :=
    fun i => fbar_isMarginal _ hs i
  exact (existsUnique_clearing (E := E) hG hK).unique (clearingPrice_spec hG hK)
    ⟨priceCD_pos E hA h0 hs hK, aggDemand_priceCD E A hA h0 h1 hs hK⟩

/-- Nosal and Rocheteau (2011), p. 327: the mean of the bracketed terms of (12.22) is constant,
`Σ_j π_j αā_j/r = αĀ/r`. -/
theorem avg_bracket (A : ι → ℝ) (α : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    avg E (fun j => α * ab E A s j / E.r) = α * avg E A / E.r := by
  have : (fun j => α * ab E A s j / E.r) = fun j => (α / E.r) * ab E A s j := by
    funext j; ring
  rw [this, avg_smul, avg_ab E A hs]
  ring

/-! ### Jensen's inequality for the mean-preserving spread -/

/-- Nosal and Rocheteau (2011), pp. 327–328: for `φ` convex on `[0, ∞)`, `A_j ≥ 0` and
`0 ≤ w₁ ≤ w₂ ≤ 1`, the spread `Ā + w(A_j − Ā)` (mean `Ā`) raises the mean of `φ`. -/
theorem convex_spread_le {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ici 0) φ) {A : ι → ℝ}
    (hA : ∀ j, 0 ≤ A j) {w1 w2 : ℝ} (h0 : 0 ≤ w1) (h12 : w1 ≤ w2) (h2 : w2 ≤ 1) :
    avg E (fun j => φ (avg E A + w1 * (A j - avg E A))) ≤
      avg E (fun j => φ (avg E A + w2 * (A j - avg E A))) := by
  set Ab := avg E A with hAbdef
  have hAb : 0 ≤ Ab := Finset.sum_nonneg fun j _ => mul_nonneg (E.π_pos j).le (hA j)
  rcases (h0.trans h12).eq_or_lt with hw2 | hw2
  · have : w1 = 0 := by linarith
    rw [this, ← hw2]
  set x : ι → ℝ := fun j => Ab + w2 * (A j - Ab) with hxdef
  have hx : ∀ j, x j ∈ Set.Ici 0 := fun j => by
    simp only [hxdef, Set.mem_Ici]; nlinarith [hA j]
  have hxavg : avg E x = Ab := by
    rw [hxdef, avg_add, avg_const, avg_smul, avg_sub, avg_const]; ring
  set l := w1 / w2 with hl
  have hl0 : 0 ≤ l := div_nonneg h0 hw2.le
  have hl1 : l ≤ 1 := (div_le_one hw2).2 h12
  have hpt : ∀ j, Ab + w1 * (A j - Ab) = l * x j + (1 - l) * Ab := by
    intro j; simp only [hl, hxdef]; field_simp; ring
  have hconv : ∀ j, φ (Ab + w1 * (A j - Ab)) ≤ l * φ (x j) + (1 - l) * φ Ab := by
    intro j
    rw [hpt j]
    have := hφ.2 (hx j) (Set.mem_Ici.mpr hAb) hl0 (show 0 ≤ 1 - l by linarith)
      (show l + (1 - l) = 1 by ring)
    simpa only [smul_eq_mul] using this
  have hjen : φ Ab ≤ avg E (fun j => φ (x j)) := by
    have := hφ.map_sum_le (t := Finset.univ) (w := E.π) (p := x)
      (fun j _ => (E.π_pos j).le) E.π_sum (fun j _ => hx j)
    simp only [smul_eq_mul] at this
    rw [← hxavg]
    exact this
  calc avg E (fun j => φ (Ab + w1 * (A j - Ab)))
      ≤ avg E (fun j => l * φ (x j) + (1 - l) * φ Ab) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hconv j) (E.π_pos j).le
    _ = l * avg E (fun j => φ (x j)) + (1 - l) * φ Ab := by
        rw [avg_add, avg_smul, avg_const]
    _ ≤ l * avg E (fun j => φ (x j)) + (1 - l) * avg E (fun j => φ (x j)) := by
        nlinarith
    _ = avg E (fun j => φ (x j)) := by ring

/-- Nosal and Rocheteau (2011), pp. 327–328: for `φ` strictly convex on `[0, ∞)`, `A_j ≥ 0` not all
equal and `0 ≤ w₁ < w₂ ≤ 1`, the spread strictly raises the mean of `φ`. -/
theorem strictConvex_spread_lt {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ (Set.Ici 0) φ)
    {A : ι → ℝ} (hA : ∀ j, 0 ≤ A j) (hne : ∃ j, A j ≠ avg E A) {w1 w2 : ℝ} (h0 : 0 ≤ w1)
    (h12 : w1 < w2) (h2 : w2 ≤ 1) :
    avg E (fun j => φ (avg E A + w1 * (A j - avg E A))) <
      avg E (fun j => φ (avg E A + w2 * (A j - avg E A))) := by
  set Ab := avg E A with hAbdef
  have hAb : 0 ≤ Ab := Finset.sum_nonneg fun j _ => mul_nonneg (E.π_pos j).le (hA j)
  have hw2 : 0 < w2 := lt_of_le_of_lt h0 h12
  set x : ι → ℝ := fun j => Ab + w2 * (A j - Ab) with hxdef
  have hx : ∀ j, x j ∈ Set.Ici 0 := fun j => by
    simp only [hxdef, Set.mem_Ici]; nlinarith [hA j]
  have hxavg : avg E x = Ab := by
    rw [hxdef, avg_add, avg_const, avg_smul, avg_sub, avg_const]; ring
  set l := w1 / w2 with hl
  have hl0 : 0 ≤ l := div_nonneg h0 hw2.le
  have hl1 : l < 1 := (div_lt_one hw2).2 h12
  have hpt : ∀ j, Ab + w1 * (A j - Ab) = l * x j + (1 - l) * Ab := by
    intro j; simp only [hl, hxdef]; field_simp; ring
  have hconv : ∀ j, φ (Ab + w1 * (A j - Ab)) ≤ l * φ (x j) + (1 - l) * φ Ab := by
    intro j
    rw [hpt j]
    have := hφ.convexOn.2 (hx j) (Set.mem_Ici.mpr hAb) hl0 (show 0 ≤ 1 - l by linarith)
      (show l + (1 - l) = 1 by ring)
    simpa only [smul_eq_mul] using this
  obtain ⟨j0, hj0⟩ := hne
  have hk : ∃ k, A k ≠ A j0 := by
    by_contra hall
    push Not at hall
    apply hj0
    rw [hAbdef, show A = fun _ => A j0 from funext hall, avg_const]
  obtain ⟨k0, hk0⟩ := hk
  have hjen : φ Ab < avg E (fun j => φ (x j)) := by
    have := hφ.map_sum_lt (t := Finset.univ) (w := E.π) (p := x)
      (fun j _ => E.π_pos j) E.π_sum (fun j _ => hx j)
      ⟨j0, Finset.mem_univ _, k0, Finset.mem_univ _, fun h => by
        simp only [hxdef] at h
        have : w2 * (A j0 - A k0) = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact hk0 (by linarith)⟩
    simp only [smul_eq_mul] at this
    rw [← hxavg]
    exact this
  calc avg E (fun j => φ (Ab + w1 * (A j - Ab)))
      ≤ avg E (fun j => l * φ (x j) + (1 - l) * φ Ab) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hconv j) (E.π_pos j).le
    _ = l * avg E (fun j => φ (x j)) + (1 - l) * φ Ab := by
        rw [avg_add, avg_smul, avg_const]
    _ < l * avg E (fun j => φ (x j)) + (1 - l) * avg E (fun j => φ (x j)) := by
        have : 0 < 1 - l := by linarith
        nlinarith
    _ = avg E (fun j => φ (x j)) := by ring

/-- Nosal and Rocheteau (2011), p. 327: `x ↦ (cx)^(1/(1−α))` is strictly convex on `[0, ∞)` for
`c > 0`, `0 < α < 1`. -/
theorem strictConvexOn_scaled_rpow {c α : ℝ} (hc : 0 < c) (h0 : 0 < α) (h1 : α < 1) :
    StrictConvexOn ℝ (Set.Ici 0) (fun x => (c * x) ^ (1 / (1 - α))) := by
  have hβ : 1 < 1 / (1 - α) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h := (strictConvexOn_rpow hβ).2 hx hy hxy ha hb hab
  have hx' : (0 : ℝ) ≤ x := hx
  have hy' : (0 : ℝ) ≤ y := hy
  simp only [smul_eq_mul] at h ⊢
  rw [Real.mul_rpow hc.le hx', Real.mul_rpow hc.le hy', Real.mul_rpow hc.le (by positivity)]
  have hcb : 0 < c ^ (1 / (1 - α)) := Real.rpow_pos_of_pos hc _
  calc c ^ (1 / (1 - α)) * (a * x + b * y) ^ (1 / (1 - α))
      < c ^ (1 / (1 - α)) * (a * x ^ (1 / (1 - α)) + b * y ^ (1 / (1 - α))) :=
        mul_lt_mul_of_pos_left h hcb
    _ = _ := by ring

/-- Nosal and Rocheteau (2011), p. 327: the sum of (12.22) in terms of the spread `w(s)`. -/
theorem sumCD_eq_spread (A : ι → ℝ) (α : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α)) =
      avg E (fun j => ((α / E.r) * (avg E A + wt E s * (A j - avg E A))) ^ (1 / (1 - α))) := by
  unfold avg
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ab_eq E A hs]
  congr 2
  simp only [avg]
  ring

/-- Nosal and Rocheteau (2011), pp. 327–328: with `f_j = A_j k^α` the price (12.22) is
nondecreasing in `σ` (for every `θ ∈ [0, 1]`). -/
theorem priceCD_mono [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α θ K σ1 σ2 : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hθ : θ ≤ 1) (hK : 0 < K) (hσ1 : 0 ≤ σ1) (h12 : σ1 ≤ σ2) :
    priceCD E A α K (σ1 * (1 - θ)) ≤ priceCD E A α K (σ2 * (1 - θ)) := by
  have hr := E.r_pos
  have hs1 : 0 ≤ σ1 * (1 - θ) := mul_nonneg hσ1 (by linarith)
  have hs12 : σ1 * (1 - θ) ≤ σ2 * (1 - θ) := mul_le_mul_of_nonneg_right h12 (by linarith)
  have hs2 : 0 ≤ σ2 * (1 - θ) := hs1.trans hs12
  have hw : wt E (σ1 * (1 - θ)) ≤ wt E (σ2 * (1 - θ)) := by
    rcases hs12.eq_or_lt with h | h
    · rw [h]
    · exact (wt_lt E hs1 h).le
  have hM := convex_spread_le E (strictConvexOn_scaled_rpow (div_pos h0 hr) h0 h1).convexOn
    (fun j => (hA j).le) (wt_mem E hs1).1.le hw (wt_mem E hs2).2.le
  unfold priceCD
  rw [sumCD_eq_spread E A α hs1, sumCD_eq_spread E A α hs2]
  apply Real.rpow_le_rpow (div_nonneg (by
    rw [← sumCD_eq_spread E A α hs1]; exact (sumCD_pos E hA h0 hs1).le) hK.le)
    (div_le_div_of_nonneg_right hM hK.le) (by linarith)

/-- Nosal and Rocheteau (2011), pp. 327–328: with `f_j = A_j k^α`, `θ < 1` and productivities
not all equal, the price (12.22) is strictly increasing in `σ`: trading frictions lower the
asset price. -/
theorem priceCD_strictMono [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j)
    (hne : ∃ j, A j ≠ avg E A) {α θ K σ1 σ2 : ℝ} (h0 : 0 < α) (h1 : α < 1) (hθ : θ < 1)
    (hK : 0 < K) (hσ1 : 0 ≤ σ1) (h12 : σ1 < σ2) :
    priceCD E A α K (σ1 * (1 - θ)) < priceCD E A α K (σ2 * (1 - θ)) := by
  have hr := E.r_pos
  have hs1 : 0 ≤ σ1 * (1 - θ) := mul_nonneg hσ1 (by linarith)
  have hs12 : σ1 * (1 - θ) < σ2 * (1 - θ) := mul_lt_mul_of_pos_right h12 (by linarith)
  have hs2 : 0 ≤ σ2 * (1 - θ) := hs1.trans hs12.le
  have hM := strictConvex_spread_lt E (strictConvexOn_scaled_rpow (div_pos h0 hr) h0 h1)
    (fun j => (hA j).le) hne (wt_mem E hs1).1.le (wt_lt E hs1 hs12) (wt_mem E hs2).2.le
  unfold priceCD
  rw [sumCD_eq_spread E A α hs1, sumCD_eq_spread E A α hs2]
  apply Real.rpow_lt_rpow (div_nonneg (by
    rw [← sumCD_eq_spread E A α hs1]; exact (sumCD_pos E hA h0 hs1).le) hK.le)
    (div_lt_div_of_pos_right hM hK) (by linarith)

/-! ### The logarithmic case (12.23)–(12.24) -/

/-- Nosal and Rocheteau (2011), p. 328, eq. (12.23): for `a ≥ c > 0`, `k = a/c − 1 ≥ 0`
maximises `a ln(1 + k) − ck` on `[0, ∞)`. -/
theorem log_isMaxOn {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsMaxOn (fun k => a * Real.log (1 + k) - c * k) (Set.Ici 0) (a / c - 1) := by
  intro k hk
  have hk' : (0 : ℝ) ≤ k := hk
  simp only [Set.mem_ofPred_eq]
  have hac : 0 < a / c := div_pos ha hc
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + k) / (a / c) by positivity)
  rw [Real.log_div (by positivity) hac.ne'] at h1
  rw [show 1 + (a / c - 1) = a / c by ring]
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * ((1 + k) / (a / c) - 1) = c * (1 + k) - a := by field_simp
  have h4 : c * (a / c - 1) = a - c := by field_simp
  nlinarith

/-- Nosal and Rocheteau (2011), p. 328: an interior maximiser `k > 0` of `a ln(1 + k) − ck` on
`[0, ∞)` satisfies the first-order condition `a/(1 + k) = c`. -/
theorem log_foc {a c k : ℝ} (hk : 0 < k)
    (hmax : IsMaxOn (fun k => a * Real.log (1 + k) - c * k) (Set.Ici 0) k) :
    a / (1 + k) = c := by
  have hloc := hmax.isLocalMax (Ici_mem_nhds hk)
  have hd : HasDerivAt (fun k => a * Real.log (1 + k) - c * k) (a * (1 / (1 + k)) - c * 1) k := by
    have h1 : HasDerivAt (fun k => 1 + k) 1 k := (hasDerivAt_id' k).const_add 1
    exact ((h1.log (by positivity)).const_mul a).sub ((hasDerivAt_id' k).const_mul c)
  have := hloc.hasDerivAt_eq_zero hd
  rw [mul_one_div] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 328: with `f_j(k) = A_j ln(1 + k)`, `f̄_j(k) − rpk` is
`ā_j ln(1 + k) − rpk`. -/
theorem fbar_log (A : ι → ℝ) (s p : ℝ) (j : ι) :
    (fun x => fbar E (fun j x => A j * Real.log (1 + x)) s j x - E.r * p * x) =
      fun x => ab E A s j * Real.log (1 + x) - (E.r * p) * x := by
  funext x
  rw [fbar_mul E A (fun x => Real.log (1 + x))]

/-- Nosal and Rocheteau (2011), pp. 328–329, eqs. (12.23)–(12.24): with `f_j(k) = A_j ln(1 + k)`,
if every type holds an interior maximiser `k_j > 0` of `f̄_j(k) − rpk` and the market clears,
`Σ_j π_j k_j = K`, then `k_j = ā_j/(rp) − 1` (12.23) and `p = Ā/(r(1 + K))` (12.24), whatever
`σ` and `θ`. -/
theorem price_log_1224 {A : ι → ℝ} {s p K : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (k : ι → ℝ)
    (hk : ∀ j, 0 < k j)
    (hmax : ∀ j, IsMaxOn (fun x => fbar E (fun j x => A j * Real.log (1 + x)) s j x -
      E.r * p * x) (Set.Ici 0) (k j))
    (hclear : ∑ j, E.π j * k j = K) :
    (∀ j, k j = ab E A s j / (E.r * p) - 1) ∧ p = avg E A / (E.r * (1 + K)) := by
  have hr := E.r_pos
  have hrp : 0 < E.r * p := mul_pos hr hp
  have hkj : ∀ j, k j = ab E A s j / (E.r * p) - 1 := by
    intro j
    have h := hmax j
    rw [fbar_log] at h
    have := log_foc (hk j) h
    have h1 : 0 < 1 + k j := by linarith [hk j]
    field_simp at this ⊢
    linarith
  refine ⟨hkj, ?_⟩
  have hsum : avg E k = avg E A / (E.r * p) - 1 := by
    rw [show k = fun j => (1 / (E.r * p)) * ab E A s j - 1 from funext fun j => by
      rw [hkj j]; ring, avg_sub, avg_smul, avg_const, avg_ab E A hs]
    ring
  have hK : avg E k = K := hclear
  rw [hK] at hsum
  have h1K : 0 < 1 + K := by
    have : 0 ≤ K := by
      rw [← hclear]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (E.π_pos j).le (hk j).le
    linarith
  field_simp
  field_simp at hsum
  linarith

/-- Nosal and Rocheteau (2011), pp. 328–329, eq. (12.24) (existence): at `p = Ā/(r(1 + K))`, if
holdings are interior (`rp ≤ ā_j` for all `j`), then `k_j = ā_j/(rp) − 1 ≥ 0` maximise
`f̄_j(k) − rpk` and clear the market: `p` is the equilibrium price for every `σ`, `θ`. -/
theorem price_log_exists [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {s K : ℝ} (hs : 0 ≤ s)
    (hK : 0 ≤ K) (hint : ∀ j, avg E A / (1 + K) ≤ ab E A s j) :
    let p := avg E A / (E.r * (1 + K))
    (∀ j, 0 ≤ ab E A s j / (E.r * p) - 1) ∧
      (∀ j, IsMaxOn (fun x => fbar E (fun j x => A j * Real.log (1 + x)) s j x - E.r * p * x)
        (Set.Ici 0) (ab E A s j / (E.r * p) - 1)) ∧
      ∑ j, E.π j * (ab E A s j / (E.r * p) - 1) = K := by
  intro p
  have hr := E.r_pos
  have hAb := avg_pos E hA
  have hrp : E.r * p = avg E A / (1 + K) := by
    simp only [p]; field_simp
  have hrp0 : 0 < E.r * p := by rw [hrp]; positivity
  refine ⟨fun j => ?_, fun j => ?_, ?_⟩
  · rw [sub_nonneg, le_div_iff₀ hrp0, one_mul, hrp]; exact hint j
  · rw [fbar_log]; exact log_isMaxOn (ab_pos E hA hs j) hrp0
  · have : avg E (fun j => ab E A s j / (E.r * p) - 1) = K := by
      rw [show (fun j => ab E A s j / (E.r * p) - 1) =
        fun j => (1 / (E.r * p)) * ab E A s j - 1 from funext fun j => by ring,
        avg_sub, avg_smul, avg_const, avg_ab E A hs, hrp]
      field_simp
      ring
    exact this

/-! ### The linear case (12.25) -/

/-- Nosal and Rocheteau (2011), p. 329: an equilibrium of the economy with linear technologies
`f_j(k) = A_j k`: holdings `k_j ≥ 0` maximising `f̄_j(k) − rpk` on `[0, ∞)` and clearing the
market. -/
def LinEq (A : ι → ℝ) (s p : ℝ) (k : ι → ℝ) (K : ℝ) : Prop :=
  (∀ j, 0 ≤ k j) ∧
    (∀ j, IsMaxOn (fun x => fbar E (fun j x => A j * x) s j x - E.r * p * x) (Set.Ici 0) (k j)) ∧
    ∑ j, E.π j * k j = K

/-- Nosal and Rocheteau (2011), p. 329: `ā_j < ā_I` whenever `A_j < A_I`. -/
theorem ab_lt_of_lt (A : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) {j I : ι} (h : A j < A I) :
    ab E A s j < ab E A s I := by
  have := E.r_pos
  have := E.δ_pos
  unfold ab
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 329, eq. (12.25): with linear technologies, `A_j < A_I` for
`j ≠ I` and `K > 0`, `(k, p)` is an equilibrium iff only type `I` holds the asset, `k_I = K/π_I`,
and `rp = ā_I`, i.e. `p = [(r + s)A_I + δĀ]/(r(r + s + δ))`. -/
theorem linear_equilibrium_iff (A : ι → ℝ) (I : ι)
    (hI : ∀ j, j ≠ I → A j < A I) {s : ℝ} (hs : 0 ≤ s) {K : ℝ} (hK : 0 < K) (p : ℝ)
    (k : ι → ℝ) :
    LinEq E A s p k K ↔
      E.r * p = ab E A s I ∧ k I = K / E.π I ∧ ∀ j, j ≠ I → k j = 0 := by
  classical
  have hπI := E.π_pos I
  have hlin : ∀ j, (fun x => fbar E (fun j x => A j * x) s j x - E.r * p * x) =
      fun x => (ab E A s j - E.r * p) * x := by
    intro j; funext x
    rw [fbar_mul E A (fun x => x)]
    ring
  have hsum : ∀ k : ι → ℝ, (∀ j, j ≠ I → k j = 0) → ∑ j, E.π j * k j = E.π I * k I := by
    intro k hk
    rw [Finset.sum_eq_single I (fun j _ hj => by rw [hk j hj, mul_zero])
      (fun h => absurd (Finset.mem_univ I) h)]
  constructor
  · rintro ⟨hk0, hmax, hclear⟩
    have hle : ∀ j, ab E A s j ≤ E.r * p := by
      intro j
      by_contra hlt
      push Not at hlt
      have := hmax j (Set.mem_Ici.mpr (by linarith [hk0 j] : (0 : ℝ) ≤ k j + 1))
      rw [hlin j] at this
      simp only [Set.mem_ofPred_eq] at this
      nlinarith
    have heq : ∀ j, 0 < k j → ab E A s j = E.r * p := by
      intro j hj
      have := hmax j (Set.mem_Ici.mpr le_rfl)
      rw [hlin j] at this
      simp only [Set.mem_ofPred_eq, mul_zero] at this
      have h2 : 0 ≤ ab E A s j - E.r * p := by
        by_contra hneg
        push Not at hneg
        nlinarith
      linarith [hle j]
    have hzero : ∀ j, j ≠ I → k j = 0 := by
      intro j hj
      rcases (hk0 j).eq_or_lt with h | h
      · exact h.symm
      · have := heq j h
        have := ab_lt_of_lt E A hs (hI j hj)
        linarith [hle I]
    have hkI : k I = K / E.π I := by
      rw [hsum k hzero] at hclear
      field_simp
      linarith
    have hkIpos : 0 < k I := by rw [hkI]; positivity
    exact ⟨(heq I hkIpos).symm, hkI, hzero⟩
  · rintro ⟨hp, hkI, hzero⟩
    refine ⟨fun j => ?_, fun j => ?_, ?_⟩
    · by_cases hj : j = I
      · rw [hj, hkI]; positivity
      · rw [hzero j hj]
    · rw [hlin j]
      intro x hx
      have hx' : (0 : ℝ) ≤ x := hx
      simp only [Set.mem_ofPred_eq]
      by_cases hj : j = I
      · rw [hj, hp, sub_self, zero_mul, zero_mul]
      · rw [hzero j hj, mul_zero]
        have := ab_lt_of_lt E A hs (hI j hj)
        nlinarith
    · rw [hsum k hzero, hkI]
      field_simp

/-- Nosal and Rocheteau (2011), p. 329, eq. (12.25): the linear-technology price
`p = [(r + s)A_I + δĀ]/(r(r + s + δ))` as a function of `(r, δ, A_I, Ā, s)`. -/
noncomputable def linPrice (r δ AI Ab s : ℝ) : ℝ := ((r + s) * AI + δ * Ab) / (r * (r + s + δ))

/-- Nosal and Rocheteau (2011), p. 329, eq. (12.25): in a linear equilibrium `p` is (12.25). -/
theorem linear_price_1225 (A : ι → ℝ) (I : ι) (hI : ∀ j, j ≠ I → A j < A I)
    {s : ℝ} (hs : 0 ≤ s) {K : ℝ} (hK : 0 < K) {p : ℝ} {k : ι → ℝ} (h : LinEq E A s p k K) :
    p = linPrice E.r E.δ (A I) (avg E A) s := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have := ((linear_equilibrium_iff E A I hI hs hK p k).1 h).1
  unfold linPrice
  unfold ab at this
  field_simp
  field_simp at this
  linarith

/-- Nosal and Rocheteau (2011), p. 329: `A_I > Ā` when `A_j < A_I` for `j ≠ I` and there is a
second type. -/
theorem avg_lt_top {A : ι → ℝ} {I j : ι} (hI : ∀ j, j ≠ I → A j < A I) (hj : j ≠ I) :
    avg E A < A I := by
  classical
  have h1 : avg E A < avg E (fun _ => A I) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i = I
      · rw [hi]
      · exact mul_le_mul_of_nonneg_left (hI i hi).le (E.π_pos i).le
    · exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hI j hj) (E.π_pos j)⟩
  rwa [avg_const] at h1

/-- Nosal and Rocheteau (2011), p. 329: `∂p/∂σ = δ(A_I − Ā)(1 − θ)/(r(r + σ(1 − θ) + δ)²)`,
positive iff `θ < 1` (for `A_I > Ā`). -/
theorem hasDerivAt_linPrice_sigma {r δ AI Ab θ σ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ : θ ≤ 1)
    (hσ : 0 ≤ σ) :
    HasDerivAt (fun σ => linPrice r δ AI Ab (σ * (1 - θ)))
      (δ * (AI - Ab) * (1 - θ) / (r * (r + σ * (1 - θ) + δ) ^ 2)) σ := by
  have hs : 0 ≤ σ * (1 - θ) := mul_nonneg hσ (by linarith)
  have hd : r * (r + σ * (1 - θ) + δ) ≠ 0 := by positivity
  have hc := ((((hasDerivAt_id' σ).mul_const (1 - θ)).const_add r).mul_const AI).add_const
    (δ * Ab)
  have hD := ((((hasDerivAt_id' σ).mul_const (1 - θ)).const_add r).add_const δ).const_mul r
  have := hc.div hD hd
  unfold linPrice
  convert this using 1
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 329: the price (12.25) is increasing in `σ` iff `θ < 1` (for
`A_I > Ā`); at `θ = 1` it does not depend on `σ`. -/
theorem linPrice_sigma_deriv_pos_iff {r δ AI Ab θ σ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hθ : θ ≤ 1) (hσ : 0 ≤ σ) (hA : Ab < AI) :
    0 < δ * (AI - Ab) * (1 - θ) / (r * (r + σ * (1 - θ) + δ) ^ 2) ↔ θ < 1 := by
  have hs : 0 ≤ σ * (1 - θ) := mul_nonneg hσ (by linarith)
  have hden : 0 < r * (r + σ * (1 - θ) + δ) ^ 2 := by positivity
  rw [div_pos_iff_of_pos_right hden]
  constructor
  · intro h
    by_contra h'
    have : θ = 1 := le_antisymm hθ (not_lt.1 h')
    rw [this, sub_self, mul_zero] at h
    exact lt_irrefl _ h
  · intro h
    have : 0 < 1 - θ := by linarith
    have : 0 < AI - Ab := by linarith
    positivity

/-- Nosal and Rocheteau (2011), p. 329: `∂p/∂θ = −δ(A_I − Ā)σ/(r(r + σ(1 − θ) + δ)²) < 0` for
`σ > 0`, `A_I > Ā`. -/
theorem hasDerivAt_linPrice_theta {r δ AI Ab θ σ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ : θ ≤ 1)
    (hσ : 0 < σ) (hA : Ab < AI) :
    HasDerivAt (fun θ => linPrice r δ AI Ab (σ * (1 - θ)))
      (-(δ * (AI - Ab) * σ) / (r * (r + σ * (1 - θ) + δ) ^ 2)) θ ∧
      -(δ * (AI - Ab) * σ) / (r * (r + σ * (1 - θ) + δ) ^ 2) < 0 := by
  have hs : 0 ≤ σ * (1 - θ) := mul_nonneg hσ.le (by linarith)
  have hd : r * (r + σ * (1 - θ) + δ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have hc := ((((hasDerivAt_id' θ).const_sub 1).const_mul σ).const_add r).mul_const AI
      |>.add_const (δ * Ab)
    have hD := ((((hasDerivAt_id' θ).const_sub 1).const_mul σ).const_add r).add_const δ
      |>.const_mul r
    have := hc.div hD hd
    unfold linPrice
    convert this using 1
    field_simp
    ring
  · have : 0 < δ * (AI - Ab) * σ := by
      have : 0 < AI - Ab := by linarith
      positivity
    have hden : 0 < r * (r + σ * (1 - θ) + δ) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hden

/-- Nosal and Rocheteau (2011), p. 329: `∂p/∂δ = −(A_I − Ā)(r + s)/(r(r + s + δ)²) < 0` for
`A_I > Ā`. -/
theorem hasDerivAt_linPrice_delta {r δ AI Ab s : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hs : 0 ≤ s)
    (hA : Ab < AI) :
    HasDerivAt (fun δ => linPrice r δ AI Ab s)
      (-((AI - Ab) * (r + s)) / (r * (r + s + δ) ^ 2)) δ ∧
      -((AI - Ab) * (r + s)) / (r * (r + s + δ) ^ 2) < 0 := by
  have hd : r * (r + s + δ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have hc := ((hasDerivAt_id' δ).mul_const Ab).const_add ((r + s) * AI)
    have hD := ((hasDerivAt_id' δ).const_add (r + s)).const_mul r
    have := hc.div hD hd
    unfold linPrice
    convert this using 1
    field_simp
    ring
  · have : 0 < (AI - Ab) * (r + s) := by
      have : 0 < AI - Ab := by linarith
      positivity
    have hden : 0 < r * (r + s + δ) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hden

end NosalRocheteau.OTCMarkets.AssetPrices

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Intermediation fees and bid–ask spreads

Nosal and Rocheteau (2011), Chapter 12, Section 12.4, pp. 329–332, eqs. (12.26)–(12.27).

* **Cobb–Douglas fees (12.26).** (12.14) with `f̄_j(k) = ā_j k^α` is (12.26) (`fee_1226`). In
  equilibrium everything depends on `(r, s)` only through the weight `w = (r + s)/(r + s + δ)`:
  `k_j = K ā_j^(1/(1−α)) / Σ π ā^(1/(1−α))`, `rp = α (Σ π ā^(1/(1−α)) / K)^(1−α)`
  (`demand_cd_eq_kW`, `rp_cd_eq`), so the equilibrium fee is `feeW` (`fee_cd_eq_feeW`).
* **Signs and limits.** The fee is nonnegative and bounded by
  `θ(A_j − A_i)(k_j^α − k_i^α)/(r + s + δ)` (`feeW_nonneg`, `feeW_le`); it is strictly positive
  when `θ > 0` and `A_i ≠ A_j` for every `r > 0`, `s ≥ 0` (`feeW_pos`). As `σ → ∞` (with `θ < 1`)
  it tends to `0` (`tendsto_feeW_sigma_atTop`). The p. 330 claim "as `σ → 0` the fee goes to `0`"
  holds in the stated patient regime: as `r + s → 0` the fee tends to `0`
  (`tendsto_feeW_patient`); with `r > 0` fixed it is false: as `σ → 0⁺` the fee tends to the
  positive value at `σ = 0` (`tendsto_feeW_sigma_zero`, `not_tendsto_feeW_sigma_zero`).
* **The limit `α → 1⁻` (p. 331).** The Cobb–Douglas equilibrium converges to the linear one:
  `k_j → 0` for `j ≠ I`, `k_I → K/π_I`, `rp → ā_I` (`tendsto_kW_alpha_one_off`,
  `tendsto_kW_alpha_one_top`, `tendsto_rpW_alpha_one`); fees tend to `0` except in states `(I, j)`,
  `j ≠ I` (`tendsto_feeW_alpha_one_zero`), where they tend to (12.27)
  (`tendsto_feeW_alpha_one_1227`).
* **Linear technologies (12.27), bid–ask spreads.** In the linear equilibrium of (12.25) fees are
  zero except in states `(I, j)`, `j ≠ I` (`linFee_eq_zero`), where the fee is (12.27)
  `θ(A_I − A_j)k_I/(r + s + δ)` (`linFee_1227`); the ask price is `p`, the bid price is
  `p − θ(A_I − A_j)/(r + s + δ) < p` (`bid_eq`, `bid_lt`); the spread decreases in `σ` (for
  `0 < θ < 1`) and in `δ`, increases in `θ` and in `A_I − A_j` (`hasDerivAt_spread_sigma`,
  `hasDerivAt_spread_delta`, `hasDerivAt_spread_theta`, `spread_strictMono_gap`). The book's
  "decreasing in `σ`" fails at `θ = 1`, where the spread does not depend on `σ`
  (`spread_theta_one`).
-/

namespace NosalRocheteau.OTCMarkets.FeesSpreads

open Filter Topology NosalRocheteau.OTCMarkets.Valuation NosalRocheteau.OTCMarkets.SteadyState
open NosalRocheteau.OTCMarkets.AssetPrices

variable {ι : Type*} [Fintype ι] (E : Econ ι)

/-! ### The Cobb–Douglas maximisation -/

/-- Nosal and Rocheteau (2011), p. 326: for `a, c > 0` and `0 < α < 1`,
`k* = (αa/c)^(1/(1−α))` is the strict maximiser of `a k^α − ck` on `[0, ∞)`. -/
theorem cd_strict_max {a c α : ℝ} (ha : 0 < a) (hc : 0 < c) (h0 : 0 < α) (h1 : α < 1) :
    ∀ x, 0 ≤ x → x ≠ (α * a / c) ^ (1 / (1 - α)) →
      a * x ^ α - c * x <
        a * ((α * a / c) ^ (1 / (1 - α))) ^ α - c * (α * a / c) ^ (1 / (1 - α)) := by
  have hx : 0 < α * a / c := by positivity
  have hm : margInv ((cobbDouglasSmooth (ι := Unit) (fun _ => a) (fun _ => ha) α h0 h1).f' ())
      c = (α * a / c) ^ (1 / (1 - α)) := by
    rw [margInv_eq_iff ((cobbDouglasSmooth (ι := Unit) (fun _ => a) (fun _ => ha) α h0
      h1).isMarginal ()) hc (Real.rpow_pos_of_pos hx _)]
    change a * (α * ((α * a / c) ^ (1 / (1 - α))) ^ (α - 1)) = c
    rw [rpow_beta_alpha_sub_one h1 hx.le]
    field_simp
  have := marginal_argmax ((cobbDouglasSmooth (ι := Unit) (fun _ => a) (fun _ => ha) α h0
    h1).isMarginal ()) ((cobbDouglas (ι := Unit) (fun _ => a) (fun _ => ha) α h0 h1).cont ())
    ((cobbDouglasSmooth (ι := Unit) (fun _ => a) (fun _ => ha) α h0 h1).hasDeriv ()) hc
  rw [hm] at this
  exact this

/-! ### Equilibrium objects as functions of the weight `w` -/

/-- Nosal and Rocheteau (2011), p. 327: `ā_j = Ā + w(A_j − Ā)` as a function of `w`. -/
noncomputable def abW (A : ι → ℝ) (w : ℝ) (j : ι) : ℝ := avg E A + w * (A j - avg E A)

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): `M = Σ_j π_j ā_j^(1/(1−α))`. -/
noncomputable def Mw (A : ι → ℝ) (α w : ℝ) : ℝ := avg E (fun j => abW E A w j ^ (1 / (1 - α)))

/-- Nosal and Rocheteau (2011), pp. 326–327, eqs. (12.21)–(12.22): equilibrium holdings
`k_j = K ā_j^(1/(1−α)) / M`. -/
noncomputable def kW (A : ι → ℝ) (α K w : ℝ) (j : ι) : ℝ :=
  K * abW E A w j ^ (1 / (1 - α)) / Mw E A α w

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): the flow price `rp = α (M/K)^(1−α)`. -/
noncomputable def rpW (A : ι → ℝ) (α K w : ℝ) : ℝ := α * (Mw E A α w / K) ^ (1 - α)

/-- Nosal and Rocheteau (2011), p. 330, eq. (12.26): the bracket
`ā_j(k_j^α − k_i^α) − rp(k_j − k_i)` of the fee of an investor holding `k_i` who wants `k_j`. -/
noncomputable def bracketW (A : ι → ℝ) (α K w : ℝ) (i j : ι) : ℝ :=
  abW E A w j * (kW E A α K w j ^ α - kW E A α K w i ^ α) -
    rpW E A α K w * (kW E A α K w j - kW E A α K w i)

/-- Nosal and Rocheteau (2011), p. 326: the weight `w = (r + s)/(r + s + δ)` with `r` free. -/
noncomputable def wtR (r s : ℝ) : ℝ := (r + s) / (r + s + E.δ)

/-- Nosal and Rocheteau (2011), p. 330, eq. (12.26): the equilibrium fee
`φ_j(k_i) = θ/(r + s) [ā_j(k_j^α − k_i^α) − rp(k_j − k_i)]` as a function of `(r, s)`. -/
noncomputable def feeW (A : ι → ℝ) (α K θ r s : ℝ) (i j : ι) : ℝ :=
  θ / (r + s) * bracketW E A α K (wtR E r s) i j

variable {E}

/-- Nosal and Rocheteau (2011), p. 327: `ā_j = (1 − w)Ā + wA_j > 0` for `w ∈ [0, 1]`. -/
theorem abW_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {w : ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (j : ι) : 0 < abW E A w j := by
  have hAb := avg_pos E hA
  have : abW E A w j = (1 - w) * avg E A + w * A j := by unfold abW; ring
  rw [this]
  rcases hw0.eq_or_lt with h | h
  · rw [← h]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hAb
  · have := hA j
    have : 0 ≤ 1 - w := by linarith
    positivity

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): `Σ_j π_j ā_j^(1/(1−α)) > 0`. -/
theorem Mw_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) (α : ℝ) {w : ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) : 0 < Mw E A α w :=
  Finset.sum_pos (fun j _ => mul_pos (E.π_pos j) (Real.rpow_pos_of_pos
    (abW_pos hA hw0 hw1 j) _)) Finset.univ_nonempty

/-- Nosal and Rocheteau (2011), p. 326, eq. (12.21): the equilibrium holdings are positive. -/
theorem kW_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) (α : ℝ) {K w : ℝ} (hK : 0 < K)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (j : ι) : 0 < kW E A α K w j := by
  have := Mw_pos (E := E) hA α hw0 hw1
  have := Real.rpow_pos_of_pos (abW_pos (E := E) hA hw0 hw1 j) (1 / (1 - α))
  unfold kW
  positivity

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): the flow price `rp` is positive. -/
theorem rpW_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α) {K w : ℝ}
    (hK : 0 < K) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : 0 < rpW E A α K w :=
  mul_pos h0 (Real.rpow_pos_of_pos (div_pos (Mw_pos hA α hw0 hw1) hK) _)

/-- Nosal and Rocheteau (2011), p. 326, eq. (12.21): `k_j = (αā_j/(rp))^(1/(1−α))` at the flow
price `rpW`. -/
theorem kW_eq [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {K w : ℝ} (hK : 0 < K) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (j : ι) :
    kW E A α K w j = (α * abW E A w j / rpW E A α K w) ^ (1 / (1 - α)) := by
  have hM := Mw_pos (E := E) hA α hw0 hw1
  have hab := abW_pos (E := E) hA hw0 hw1 j
  have hX : 0 < (Mw E A α w / K) ^ (1 - α) := Real.rpow_pos_of_pos (div_pos hM hK) _
  unfold rpW
  rw [show α * abW E A w j / (α * (Mw E A α w / K) ^ (1 - α)) =
      abW E A w j / (Mw E A α w / K) ^ (1 - α) by field_simp,
    Real.div_rpow hab.le hX.le, rpow_one_sub_beta h1 (div_pos hM hK).le]
  unfold kW
  field_simp

/-- Nosal and Rocheteau (2011), p. 330, eq. (12.26): `k_j` maximises `ā_j k^α − rpk`, so the
bracket is nonnegative, and it is positive when `k_i ≠ k_j`. -/
theorem bracketW_nonneg [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K w : ℝ} (hK : 0 < K) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (i j : ι) :
    0 ≤ bracketW E A α K w i j ∧
      (kW E A α K w i ≠ kW E A α K w j → 0 < bracketW E A α K w i j) := by
  have hmax := cd_strict_max (abW_pos (E := E) hA hw0 hw1 j) (rpW_pos (E := E) hA h0 hK hw0 hw1)
    h0 h1
  rw [← kW_eq hA h0 h1 hK hw0 hw1 j] at hmax
  have hki := (kW_pos (E := E) hA α hK hw0 hw1 i).le
  unfold bracketW
  constructor
  · by_cases h : kW E A α K w i = kW E A α K w j
    · rw [h]; simp
    · have := hmax _ hki h
      linarith
  · intro h
    have := hmax _ hki h
    linarith

/-- Nosal and Rocheteau (2011), pp. 330–331: the bracket is at most
`(ā_j − ā_i)(k_j^α − k_i^α)`, because `k_i` maximises `ā_i k^α − rpk`. -/
theorem bracketW_le [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K w : ℝ} (hK : 0 < K) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (i j : ι) :
    bracketW E A α K w i j ≤
      (abW E A w j - abW E A w i) * (kW E A α K w j ^ α - kW E A α K w i ^ α) := by
  have hmax := cd_strict_max (abW_pos (E := E) hA hw0 hw1 i) (rpW_pos (E := E) hA h0 hK hw0 hw1)
    h0 h1
  rw [← kW_eq hA h0 h1 hK hw0 hw1 i] at hmax
  have hkj := (kW_pos (E := E) hA α hK hw0 hw1 j).le
  have hle : abW E A w i * kW E A α K w j ^ α - rpW E A α K w * kW E A α K w j ≤
      abW E A w i * kW E A α K w i ^ α - rpW E A α K w * kW E A α K w i := by
    by_cases h : kW E A α K w j = kW E A α K w i
    · rw [h]
    · exact (hmax _ hkj h).le
  unfold bracketW
  nlinarith

/-- Nosal and Rocheteau (2011), p. 330: for `w > 0` and `A_i ≠ A_j`, `k_i ≠ k_j`. -/
theorem kW_ne [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h1 : α < 1) {K w : ℝ}
    (hK : 0 < K) (hw0 : 0 < w) (hw1 : w ≤ 1) {i j : ι} (hij : A i ≠ A j) :
    kW E A α K w i ≠ kW E A α K w j := by
  have hM := Mw_pos (E := E) hA α hw0.le hw1
  have hb : 0 < 1 / (1 - α) := by have : 0 < 1 - α := by linarith
                                  positivity
  have hai := abW_pos (E := E) hA hw0.le hw1 i
  have haj := abW_pos (E := E) hA hw0.le hw1 j
  have hne : abW E A w i ≠ abW E A w j := by
    unfold abW
    intro h
    apply hij
    have : w * (A i - A j) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  intro h
  unfold kW at h
  rw [div_left_inj' hM.ne', mul_right_inj' hK.ne'] at h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd h (Real.rpow_lt_rpow hai.le hlt hb).ne
  · exact absurd h (Real.rpow_lt_rpow haj.le hlt hb).ne'

/-! ### The link with the economy -/

/-- Nosal and Rocheteau (2011), p. 330, eq. (12.26): with `f_j(k) = A_j k^α`, the fee (12.14)
is `θ/(r + s)[ā_j(k_j^α − k_i^α) − rp(k_j − k_i)]`. -/
theorem fee_1226 (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (θ s p : ℝ) (kt : ι → ℝ) (i j : ι) :
    θ / (E.r + s) * (fbar E (cobbDouglas A hA α h0 h1).f s j (kt j) -
      fbar E (cobbDouglas A hA α h0 h1).f s j (kt i) - E.r * p * (kt j - kt i)) =
      θ / (E.r + s) * (ab E A s j * (kt j ^ α - kt i ^ α) - E.r * p * (kt j - kt i)) := by
  have e1 := fbar_mul E A (fun k => k ^ α) s j (kt j)
  have e2 := fbar_mul E A (fun k => k ^ α) s j (kt i)
  simp only [cobbDouglas]
  rw [e1, e2]
  ring

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): `r p = α (M/K)^(1−α)` at the price (12.22). -/
theorem rp_cd_eq [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K s : ℝ} (hs : 0 ≤ s) (hK : 0 < K) :
    E.r * priceCD E A α K s = rpW E A α K (wt E s) := by
  have hr := E.r_pos
  have hw := wt_mem E hs
  have hM := Mw_pos (E := E) hA α hw.1.le hw.2.le
  have hc : 0 < α / E.r := div_pos h0 hr
  have hsum : ∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α)) =
      (α / E.r) ^ (1 / (1 - α)) * Mw E A α (wt E s) := by
    unfold Mw avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hab := abW_pos (E := E) hA hw.1.le hw.2.le j
    rw [show α * ab E A s j / E.r = (α / E.r) * abW E A (wt E s) j by
      rw [ab_eq E A hs]; unfold abW; ring, Real.mul_rpow hc.le hab.le]
    ring
  unfold priceCD rpW
  rw [hsum, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hc.le _) (div_pos hM hK).le,
    rpow_beta_one_sub h1 hc.le]
  field_simp

/-- Nosal and Rocheteau (2011), pp. 326–327: the equilibrium holdings are
`k_j = K ā_j^(1/(1−α))/M`. -/
theorem demand_cd_eq_kW [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K s : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (j : ι) :
    demand E (cobbDouglasSmooth A hA α h0 h1) s
      (clearingPrice E (fun i => fbar E (cobbDouglasSmooth A hA α h0 h1).f' s i) K) j =
      kW E A α K (wt E s) j := by
  have hw := wt_mem E hs
  rw [clearingPrice_cd E A hA h0 h1 hs hK, demand_cd E A hA h0 h1 hs
    (priceCD_pos E hA h0 hs hK) j, rp_cd_eq hA h0 h1 hs hK, kW_eq hA h0 h1 hK hw.1.le hw.2.le,
    ab_eq E A hs]
  rfl

/-- Nosal and Rocheteau (2011), p. 330, eq. (12.26): the equilibrium fee (12.14) of the
Cobb–Douglas economy (demands (12.21), price (12.22)) is `feeW` evaluated at `r = E.r`. -/
theorem fee_cd_eq_feeW [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {θ K s : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (i j : ι) :
    let S := cobbDouglasSmooth A hA α h0 h1
    let p := clearingPrice E (fun i => fbar E S.f' s i) K
    θ / (E.r + s) * (fbar E (cobbDouglas A hA α h0 h1).f s j (demand E S s p j) -
      fbar E (cobbDouglas A hA α h0 h1).f s j (demand E S s p i) -
      E.r * p * (demand E S s p j - demand E S s p i)) = feeW E A α K θ E.r s i j := by
  intro S p
  rw [fee_1226 A hA h0 h1]
  have hk : ∀ l, demand E S s p l = kW E A α K (wt E s) l :=
    fun l => demand_cd_eq_kW (E := E) A hA h0 h1 hs hK l
  have hrp : E.r * p = rpW E A α K (wt E s) := by
    simp only [p, S]
    rw [clearingPrice_cd E A hA h0 h1 hs hK]
    exact rp_cd_eq hA h0 h1 hs hK
  rw [hk i, hk j, hrp, ab_eq E A hs]
  rfl

/-! ### Signs and limits of the fee -/

/-- Nosal and Rocheteau (2011), p. 330: `0 ≤ w < 1` for `r > 0`, `s ≥ 0`. -/
theorem wtR_mem {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) : 0 < wtR E r s ∧ wtR E r s < 1 := by
  have := E.δ_pos
  refine ⟨by unfold wtR; positivity, ?_⟩
  unfold wtR
  rw [div_lt_one (by positivity)]
  linarith

/-- Nosal and Rocheteau (2011), p. 330: the fee is nonnegative. -/
theorem feeW_nonneg [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K θ r s : ℝ} (hK : 0 < K) (hθ : 0 ≤ θ) (hr : 0 < r) (hs : 0 ≤ s)
    (i j : ι) : 0 ≤ feeW E A α K θ r s i j := by
  have hw := wtR_mem (E := E) hr hs
  exact mul_nonneg (by positivity) (bracketW_nonneg hA h0 h1 hK hw.1.le hw.2.le i j).1

/-- Nosal and Rocheteau (2011), pp. 330–331: "when `σ` is neither too small nor too large,
`k_i ≠ k_j` so that intermediation fees are positive": for `θ > 0`, `r > 0`, `s ≥ 0` and
`A_i ≠ A_j` the fee is positive. -/
theorem feeW_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K θ r s : ℝ} (hK : 0 < K) (hθ : 0 < θ) (hr : 0 < r) (hs : 0 ≤ s) {i j : ι}
    (hij : A i ≠ A j) : 0 < feeW E A α K θ r s i j := by
  have hw := wtR_mem (E := E) hr hs
  exact mul_pos (by positivity) ((bracketW_nonneg hA h0 h1 hK hw.1.le hw.2.le i j).2
    (kW_ne hA h1 hK hw.1 hw.2.le hij))

/-- Nosal and Rocheteau (2011), pp. 330–331: the fee is at most
`θ(A_j − A_i)(k_j^α − k_i^α)/(r + s + δ)`. -/
theorem feeW_le [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K θ r s : ℝ} (hK : 0 < K) (hθ : 0 ≤ θ) (hr : 0 < r) (hs : 0 ≤ s)
    (i j : ι) :
    feeW E A α K θ r s i j ≤ θ * ((A j - A i) * (kW E A α K (wtR E r s) j ^ α -
      kW E A α K (wtR E r s) i ^ α)) / (r + s + E.δ) := by
  have hδ := E.δ_pos
  have hw := wtR_mem (E := E) hr hs
  have hle := bracketW_le (E := E) hA h0 h1 hK hw.1.le hw.2.le i j
  have hab : abW E A (wtR E r s) j - abW E A (wtR E r s) i =
      (r + s) / (r + s + E.δ) * (A j - A i) := by
    unfold abW wtR; ring
  rw [hab] at hle
  unfold feeW
  calc θ / (r + s) * bracketW E A α K (wtR E r s) i j
      ≤ θ / (r + s) * ((r + s) / (r + s + E.δ) * (A j - A i) *
        (kW E A α K (wtR E r s) j ^ α - kW E A α K (wtR E r s) i ^ α)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by field_simp

/-- Nosal and Rocheteau (2011), p. 330: continuity of the equilibrium objects in `w ∈ [0, 1]`:
if `w(t) → w₀ ∈ [0, 1]` then the bracket of (12.26) converges, and so do `k_j` and `k_j^α`. -/
theorem tendsto_bracketW [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} {K : ℝ}
    (hK : 0 < K) {β : Type*} {l : Filter β} {w : β → ℝ} {w0 : ℝ}
    (hw : Tendsto w l (𝓝 w0)) (hw0 : 0 ≤ w0) (hw1 : w0 ≤ 1) (i j : ι) :
    Tendsto (fun t => kW E A α K (w t) j ^ α) l (𝓝 (kW E A α K w0 j ^ α)) ∧
      Tendsto (fun t => bracketW E A α K (w t) i j) l (𝓝 (bracketW E A α K w0 i j)) := by
  have hab : ∀ m, Tendsto (fun t => abW E A (w t) m) l (𝓝 (abW E A w0 m)) := fun m =>
    tendsto_const_nhds.add (hw.mul tendsto_const_nhds)
  have habp : ∀ m, Tendsto (fun t => abW E A (w t) m ^ (1 / (1 - α))) l
      (𝓝 (abW E A w0 m ^ (1 / (1 - α)))) := fun m =>
    (hab m).rpow_const (Or.inl (abW_pos hA hw0 hw1 m).ne')
  have hM : Tendsto (fun t => Mw E A α (w t)) l (𝓝 (Mw E A α w0)) :=
    tendsto_finsetSum Finset.univ fun m _ => (habp m).const_mul (E.π m)
  have hk : ∀ m, Tendsto (fun t => kW E A α K (w t) m) l (𝓝 (kW E A α K w0 m)) := fun m =>
    ((habp m).const_mul K).div hM (Mw_pos hA α hw0 hw1).ne'
  have hkα : ∀ m, Tendsto (fun t => kW E A α K (w t) m ^ α) l (𝓝 (kW E A α K w0 m ^ α)) :=
    fun m => (hk m).rpow_const (Or.inl (kW_pos hA α hK hw0 hw1 m).ne')
  have hrp : Tendsto (fun t => rpW E A α K (w t)) l (𝓝 (rpW E A α K w0)) :=
    ((hM.div_const K).rpow_const (Or.inl (div_pos (Mw_pos hA α hw0 hw1) hK).ne')).const_mul α
  exact ⟨hkα j, ((hab j).mul ((hkα j).sub (hkα i))).sub (hrp.mul ((hk j).sub (hk i)))⟩

/-- Nosal and Rocheteau (2011), p. 330 ("if `σ` tends to infinity … `φ_j(k_i)` approaches
`0`"): for `θ < 1` and `r > 0`, the fee tends to `0` as `σ → ∞`. -/
theorem tendsto_feeW_sigma_atTop [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ}
    {K θ r : ℝ} (hK : 0 < K) (hθ : θ < 1) (hr : 0 < r) (i j : ι) :
    Tendsto (fun σ => feeW E A α K θ r (σ * (1 - θ)) i j) atTop (𝓝 0) := by
  have hδ := E.δ_pos
  have hs : Tendsto (fun σ : ℝ => σ * (1 - θ)) atTop atTop :=
    tendsto_id.atTop_mul_const (by linarith)
  have hrs : Tendsto (fun σ : ℝ => r + σ * (1 - θ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ hs
  have hw : Tendsto (fun σ => wtR E r (σ * (1 - θ))) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ E.δ hrs)).const_mul
      E.δ
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hs.eventually (eventually_ge_atTop 0)] with σ hσ
    have : r + σ * (1 - θ) + E.δ ≠ 0 := by positivity
    simp only [wtR, Function.comp_apply]
    field_simp
    ring
  have hB := (tendsto_bracketW (E := E) (α := α) hA hK hw zero_le_one le_rfl i j).2
  have hf : Tendsto (fun σ => θ / (r + σ * (1 - θ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hrs
  have := hf.mul hB
  rw [zero_mul] at this
  exact this

/-- Nosal and Rocheteau (2011), p. 330 (the patient regime, made precise): if `r → 0` and
`s → 0` jointly (`r > 0`, `s ≥ 0`), the fee tends to `0`: holdings reflect average productivity
and trade sizes vanish faster than the factor `θ/(r + s)` grows. -/
theorem tendsto_feeW_patient [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) {K θ : ℝ} (hK : 0 < K) (hθ : 0 ≤ θ) {β : Type*} {l : Filter β}
    {r s : β → ℝ} (hpos : ∀ᶠ t in l, 0 < r t ∧ 0 ≤ s t)
    (hlim : Tendsto (fun t => r t + s t) l (𝓝 0)) (i j : ι) :
    Tendsto (fun t => feeW E A α K θ (r t) (s t) i j) l (𝓝 0) := by
  have hδ := E.δ_pos
  have hw : Tendsto (fun t => wtR E (r t) (s t)) l (𝓝 0) := by
    have := hlim.div (hlim.add_const E.δ) (by simp only [zero_add]; exact hδ.ne')
    rw [zero_div] at this
    exact this
  obtain ⟨hkj, _⟩ := tendsto_bracketW (E := E) (α := α) hA hK hw le_rfl zero_le_one i j
  obtain ⟨hki, _⟩ := tendsto_bracketW (E := E) (α := α) hA hK hw le_rfl zero_le_one j i
  have hk0 : kW E A α K 0 j = kW E A α K 0 i := by
    simp only [kW, abW, zero_mul, add_zero]
  have hU := ((((tendsto_const_nhds (x := A j - A i)).mul (hkj.sub hki)).const_mul θ).div
    (hlim.add_const E.δ) (by simp only [zero_add]; exact hδ.ne'))
  rw [hk0, sub_self, mul_zero, mul_zero, zero_div] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [hpos] with t ht
    exact feeW_nonneg hA h0 h1 hK hθ ht.1 ht.2 i j
  · filter_upwards [hpos] with t ht
    exact (feeW_le (E := E) hA h0 h1 hK hθ ht.1 ht.2 i j).trans_eq rfl

/-- Nosal and Rocheteau (2011), p. 330: with `r > 0` fixed, as `σ → 0⁺` the fee tends to its
value at `σ = 0`. -/
theorem tendsto_feeW_sigma_zero [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ}
    {K θ r : ℝ} (hK : 0 < K) (hr : 0 < r) (i j : ι) :
    Tendsto (fun σ => feeW E A α K θ r (σ * (1 - θ)) i j) (𝓝[>] 0)
      (𝓝 (feeW E A α K θ r 0 i j)) := by
  have hδ := E.δ_pos
  have hs : Tendsto (fun σ : ℝ => σ * (1 - θ)) (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).mul_const (1 - θ)
    simpa only [id, zero_mul] using this
  have hrs : Tendsto (fun σ : ℝ => r + σ * (1 - θ)) (𝓝[>] 0) (𝓝 (r + 0)) :=
    tendsto_const_nhds.add hs
  have hw : Tendsto (fun σ => wtR E r (σ * (1 - θ))) (𝓝[>] 0) (𝓝 (wtR E r 0)) :=
    hrs.div (hrs.add_const E.δ) (by positivity)
  have hw0 := wtR_mem (E := E) hr le_rfl
  have hB := (tendsto_bracketW (E := E) (α := α) hA hK hw hw0.1.le hw0.2.le i j).2
  have hf : Tendsto (fun σ => θ / (r + σ * (1 - θ))) (𝓝[>] 0) (𝓝 (θ / (r + 0))) :=
    tendsto_const_nhds.div hrs (by positivity)
  exact hf.mul hB

/-- Nosal and Rocheteau (2011), p. 330 (correction, counterexample): "if `σ` tends to zero … the
intermediation fee goes to `0`" is false with `r > 0` fixed: for `θ > 0` and `A_i ≠ A_j` the
fee tends to a positive limit as `σ → 0⁺` (investors with different productivities still choose
different holdings at `σ = 0`, as p. 333 says); it holds only as `r → 0` too
(`tendsto_feeW_patient`). -/
theorem not_tendsto_feeW_sigma_zero [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) {K θ r : ℝ} (hK : 0 < K) (hθ : 0 < θ) (hr : 0 < r) {i j : ι}
    (hij : A i ≠ A j) :
    ¬ Tendsto (fun σ => feeW E A α K θ r (σ * (1 - θ)) i j) (𝓝[>] 0) (𝓝 0) := by
  intro h
  have := tendsto_nhds_unique (tendsto_feeW_sigma_zero (E := E) (α := α) hA hK hr i j) h
  have hpos := feeW_pos (E := E) hA h0 h1 hK hθ hr le_rfl hij
  linarith

/-! ### The linear limit `α → 1` (p. 331) -/

/-- Nosal and Rocheteau (2011), p. 331: as `α → 1⁻`, the exponent `1/(1−α) → ∞`. -/
theorem tendsto_beta : Tendsto (fun α : ℝ => 1 / (1 - α)) (𝓝[<] 1) atTop := by
  have h : Tendsto (fun α : ℝ => 1 - α) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_id (x := 𝓝[<] (1 : ℝ))).mono_right nhdsWithin_le_nhds)
      simpa only [id, sub_self] using this
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact sub_pos.mpr (Set.mem_Iio.mp hα)
  refine (tendsto_inv_nhdsGT_zero.comp h).congr fun α => ?_
  simp only [Function.comp_apply, one_div]

/-- Nosal and Rocheteau (2011), p. 331: for `0 ≤ q < 1`, `q^(1/(1−α)) → 0` as `α → 1⁻`. -/
theorem tendsto_ratio_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun α : ℝ => q ^ (1 / (1 - α))) (𝓝[<] 1) (𝓝 0) :=
  (tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq1).comp tendsto_beta

variable (E) in
/-- Nosal and Rocheteau (2011), p. 331: `D = Σ_m π_m (ā_m/ā_I)^(1/(1−α))`, the normalised sum. -/
noncomputable def Dnorm (A : ι → ℝ) (I : ι) (α w : ℝ) : ℝ :=
  avg E (fun m => (abW E A w m / abW E A w I) ^ (1 / (1 - α)))

variable (E) in
/-- Nosal and Rocheteau (2011), p. 331: `k_j = K (ā_j/ā_I)^(1/(1−α)) / D`. -/
theorem kW_eq_ratio [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) (α : ℝ) {K w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (I j : ι) :
    kW E A α K w j = K * (abW E A w j / abW E A w I) ^ (1 / (1 - α)) / Dnorm E A I α w := by
  have hI := abW_pos (E := E) hA hw0 hw1 I
  have hbI : 0 < abW E A w I ^ (1 / (1 - α)) := Real.rpow_pos_of_pos hI _
  have hM := Mw_pos (E := E) hA α hw0 hw1
  have hD : Dnorm E A I α w = Mw E A α w / abW E A w I ^ (1 / (1 - α)) := by
    unfold Dnorm Mw avg
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    beta_reduce
    rw [Real.div_rpow (abW_pos hA hw0 hw1 m).le hI.le]
    ring
  rw [hD, Real.div_rpow (abW_pos hA hw0 hw1 j).le hI.le]
  unfold kW
  field_simp

/-- Nosal and Rocheteau (2011), p. 331: if `A_j < A_I` for `j ≠ I` and `w > 0`, then as `α → 1⁻`
the normalised sum tends to `π_I`. -/
theorem tendsto_Dnorm [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Tendsto (fun α => Dnorm E A I α w) (𝓝[<] 1) (𝓝 (E.π I)) := by
  classical
  have hIpos := abW_pos (E := E) hA hw0.le hw1 I
  have hterm : ∀ m, Tendsto (fun α : ℝ => E.π m * (abW E A w m / abW E A w I) ^ (1 / (1 - α)))
      (𝓝[<] 1) (𝓝 (if m = I then E.π I else 0)) := by
    intro m
    by_cases hm : m = I
    · rw [hm, div_self hIpos.ne']
      simp only [Real.one_rpow, mul_one, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hm, ↓reduceIte]
      have hlt : abW E A w m < abW E A w I := by
        unfold abW
        nlinarith [hI m hm]
      have := (tendsto_ratio_pow (div_nonneg (abW_pos hA hw0.le hw1 m).le hIpos.le)
        ((div_lt_one hIpos).2 hlt)).const_mul (E.π m)
      rwa [mul_zero] at this
  have h := tendsto_finsetSum Finset.univ fun m (_ : m ∈ Finset.univ) => hterm m
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- Nosal and Rocheteau (2011), p. 331: as `α → 1⁻`, `k_j → 0` for `j ≠ I`. -/
theorem tendsto_kW_alpha_one_off [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {K w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) {j : ι} (hj : j ≠ I) :
    Tendsto (fun α => kW E A α K w j) (𝓝[<] 1) (𝓝 0) := by
  have hIpos := abW_pos (E := E) hA hw0.le hw1 I
  have hlt : abW E A w j < abW E A w I := by unfold abW; nlinarith [hI j hj]
  have h := ((tendsto_ratio_pow (div_nonneg (abW_pos (E := E) hA hw0.le hw1 j).le hIpos.le)
    ((div_lt_one hIpos).2 hlt)).const_mul K).div (tendsto_Dnorm hA hI hw0 hw1)
    (E.π_pos I).ne'
  rw [mul_zero, zero_div] at h
  exact h.congr fun α => (kW_eq_ratio E hA α hw0.le hw1 I j).symm

/-- Nosal and Rocheteau (2011), p. 331: as `α → 1⁻`, `k_I → K/π_I`. -/
theorem tendsto_kW_alpha_one_top [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {K w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Tendsto (fun α => kW E A α K w I) (𝓝[<] 1) (𝓝 (K / E.π I)) := by
  have hIpos := abW_pos (E := E) hA hw0.le hw1 I
  have h := (tendsto_const_nhds (x := K)).div (tendsto_Dnorm hA hI hw0 hw1) (E.π_pos I).ne'
  refine h.congr fun α => ?_
  simp only [Pi.div_apply]
  rw [kW_eq_ratio E hA α hw0.le hw1 I I, div_self hIpos.ne', Real.one_rpow, mul_one]

/-- Nosal and Rocheteau (2011), p. 331: as `α → 1⁻`, `rp → ā_I = [(r + s)A_I + δĀ]/(r + s + δ)`,
the linear price (12.25). -/
theorem tendsto_rpW_alpha_one [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {K w : ℝ} (hK : 0 < K) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Tendsto (fun α => rpW E A α K w) (𝓝[<] 1) (𝓝 (abW E A w I)) := by
  have hIpos := abW_pos (E := E) hA hw0.le hw1 I
  have hα : Tendsto (fun α : ℝ => α) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have h1α : Tendsto (fun α : ℝ => 1 - α) (𝓝[<] 1) (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hα
    rwa [sub_self] at this
  have hpow := ((tendsto_Dnorm (E := E) hA hI hw0 hw1).div_const K).rpow h1α
    (Or.inl (div_pos (E.π_pos I) hK).ne')
  rw [Real.rpow_zero] at hpow
  have h := (hα.mul (tendsto_const_nhds (x := abW E A w I))).mul hpow
  rw [one_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα1
  have hα1' : α < 1 := hα1
  have hD : Mw E A α w = abW E A w I ^ (1 / (1 - α)) * Dnorm E A I α w := by
    unfold Mw Dnorm avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    beta_reduce
    rw [Real.div_rpow (abW_pos hA hw0.le hw1 m).le hIpos.le]
    have : 0 < abW E A w I ^ (1 / (1 - α)) := Real.rpow_pos_of_pos hIpos _
    field_simp
  have hDpos : 0 < Dnorm E A I α w := by
    have := Mw_pos (E := E) hA α hw0.le hw1
    rw [hD] at this
    exact pos_of_mul_pos_right this (Real.rpow_pos_of_pos hIpos _).le
  unfold rpW
  rw [hD, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hIpos.le _) (div_pos hDpos hK).le,
    rpow_beta_one_sub hα1' hIpos.le]
  ring

/-- Nosal and Rocheteau (2011), p. 331: as `α → 1⁻` the bracket of (12.26) tends to
`(ā_j − ā_I)(L_j − L_i)` where `L` are the limit holdings. -/
theorem tendsto_bracketW_alpha_one [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {K w : ℝ} (hK : 0 < K) (hw0 : 0 < w) (hw1 : w ≤ 1) {i j : ι}
    {Li Lj : ℝ} (hi : Tendsto (fun α => kW E A α K w i) (𝓝[<] 1) (𝓝 Li))
    (hj : Tendsto (fun α => kW E A α K w j) (𝓝[<] 1) (𝓝 Lj)) :
    Tendsto (fun α => bracketW E A α K w i j) (𝓝[<] 1)
      (𝓝 ((abW E A w j - abW E A w I) * (Lj - Li))) := by
  have hα : Tendsto (fun α : ℝ => α) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hiα := hi.rpow hα (Or.inr one_pos)
  have hjα := hj.rpow hα (Or.inr one_pos)
  rw [Real.rpow_one] at hiα hjα
  have h := ((tendsto_const_nhds (x := abW E A w j)).mul (hjα.sub hiα)).sub
    ((tendsto_rpW_alpha_one (E := E) hA hI hK hw0 hw1).mul (hj.sub hi))
  have e : abW E A w j * (Lj - Li) - abW E A w I * (Lj - Li) =
      (abW E A w j - abW E A w I) * (Lj - Li) := by ring
  rw [e] at h
  exact h

/-- Nosal and Rocheteau (2011), p. 331: as `α → 1⁻` the fee `φ_j(k_i)` tends to `0` for all
`(i, j) ∉ {I} × {j ≠ I}`: no fee when investors keep or buy the asset. -/
theorem tendsto_feeW_alpha_one_zero [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {K θ r s : ℝ} (hK : 0 < K) (hr : 0 < r) (hs : 0 ≤ s)
    {i j : ι} (hij : ¬ (i = I ∧ j ≠ I)) :
    Tendsto (fun α => feeW E A α K θ r s i j) (𝓝[<] 1) (𝓝 0) := by
  have hw := wtR_mem (E := E) hr hs
  have hlim : ∀ m, ∃ L, Tendsto (fun α => kW E A α K (wtR E r s) m) (𝓝[<] 1) (𝓝 L) ∧
      (m ≠ I → L = 0) := by
    intro m
    by_cases hm : m = I
    · rw [hm]
      exact ⟨_, tendsto_kW_alpha_one_top hA hI hw.1 hw.2.le, fun h => absurd rfl h⟩
    · exact ⟨0, tendsto_kW_alpha_one_off hA hI hw.1 hw.2.le hm, fun _ => rfl⟩
  obtain ⟨Li, hi, hLi⟩ := hlim i
  obtain ⟨Lj, hj, hLj⟩ := hlim j
  have h := (tendsto_bracketW_alpha_one (E := E) hA hI hK hw.1 hw.2.le hi hj).const_mul
    (θ / (r + s))
  have hz : (abW E A (wtR E r s) j - abW E A (wtR E r s) I) * (Lj - Li) = 0 := by
    by_cases hjI : j = I
    · rw [hjI, sub_self, zero_mul]
    · have hiI : i ≠ I := fun h => hij ⟨h, hjI⟩
      rw [hLi hiI, hLj hjI, sub_self, mul_zero]
  rw [hz, mul_zero] at h
  exact h

/-- Nosal and Rocheteau (2011), p. 331, eq. (12.27) as the limit `α → 1⁻`: for `j ≠ I` the fee of
an investor holding `k_I` tends to `θ(A_I − A_j) k_I/(r + s + δ)` with `k_I = K/π_I`. -/
theorem tendsto_feeW_alpha_one_1227 [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {K θ r s : ℝ} (hK : 0 < K) (hr : 0 < r) (hs : 0 ≤ s)
    {j : ι} (hj : j ≠ I) :
    Tendsto (fun α => feeW E A α K θ r s I j) (𝓝[<] 1)
      (𝓝 (θ * (A I - A j) / (r + s + E.δ) * (K / E.π I))) := by
  have hδ := E.δ_pos
  have hw := wtR_mem (E := E) hr hs
  have h := (tendsto_bracketW_alpha_one (E := E) hA hI hK hw.1 hw.2.le
    (tendsto_kW_alpha_one_top (K := K) hA hI hw.1 hw.2.le)
    (tendsto_kW_alpha_one_off hA hI hw.1 hw.2.le hj)).const_mul (θ / (r + s))
  have e : θ * (A I - A j) / (r + s + E.δ) * (K / E.π I) =
      θ / (r + s) * ((abW E A (wtR E r s) j - abW E A (wtR E r s) I) * (0 - K / E.π I)) := by
    unfold abW wtR
    have : r + s ≠ 0 := by positivity
    have : r + s + E.δ ≠ 0 := by positivity
    have := E.π_pos I
    field_simp
    ring
  rw [e]
  exact h

/-! ### Linear technologies: fees (12.27) and bid–ask spreads -/

variable (E) in
/-- Nosal and Rocheteau (2011), p. 331, eq. (12.14) with `f_j(k) = A_j k`: the fee of an investor
holding `k_i` who wants `k_j`. -/
noncomputable def linFee (A : ι → ℝ) (θ s p : ℝ) (k : ι → ℝ) (i j : ι) : ℝ :=
  θ / (E.r + s) * (fbar E (fun j x => A j * x) s j (k j) - fbar E (fun j x => A j * x) s j (k i) -
    E.r * p * (k j - k i))

/-- Nosal and Rocheteau (2011), p. 331: in the linear equilibrium the fee is
`θ/(r + s) (ā_j − ā_I)(k_j − k_i)`. -/
theorem linFee_eq [Nonempty ι] {A : ι → ℝ} {I : ι} (hI : ∀ j, j ≠ I → A j < A I) {s : ℝ}
    (hs : 0 ≤ s) {K : ℝ} (hK : 0 < K) {p : ℝ} {k : ι → ℝ} (h : LinEq E A s p k K) (θ : ℝ)
    (i j : ι) :
    linFee E A θ s p k i j = θ / (E.r + s) * ((ab E A s j - ab E A s I) * (k j - k i)) := by
  have hp := ((linear_equilibrium_iff E A I hI hs hK p k).1 h).1
  unfold linFee
  rw [fbar_mul E A (fun x => x), fbar_mul E A (fun x => x), hp]
  ring

/-- Nosal and Rocheteau (2011), p. 331: in the linear equilibrium fees are zero except in states
`(I, j)` with `j ≠ I` (investors selling the asset): no fee when investors buy or keep it. -/
theorem linFee_eq_zero [Nonempty ι] {A : ι → ℝ} {I : ι} (hI : ∀ j, j ≠ I → A j < A I) {s : ℝ}
    (hs : 0 ≤ s) {K : ℝ} (hK : 0 < K) {p : ℝ} {k : ι → ℝ} (h : LinEq E A s p k K) (θ : ℝ)
    {i j : ι} (hij : ¬ (i = I ∧ j ≠ I)) : linFee E A θ s p k i j = 0 := by
  have hk := (linear_equilibrium_iff E A I hI hs hK p k).1 h
  rw [linFee_eq hI hs hK h]
  by_cases hj : j = I
  · rw [hj, sub_self, zero_mul, mul_zero]
  · have hi : i ≠ I := fun hi => hij ⟨hi, hj⟩
    rw [hk.2.2 j hj, hk.2.2 i hi, sub_self, mul_zero, mul_zero]

/-- Nosal and Rocheteau (2011), p. 331, eq. (12.27): an investor of type `j ≠ I` holding `k_I`
pays `φ_j(k_I) = θ(A_I − A_j) k_I/(r + s + δ)`, proportional to the quantity traded. -/
theorem linFee_1227 [Nonempty ι] {A : ι → ℝ} {I : ι} (hI : ∀ j, j ≠ I → A j < A I) {s : ℝ}
    (hs : 0 ≤ s) {K : ℝ} (hK : 0 < K) {p : ℝ} {k : ι → ℝ} (h : LinEq E A s p k K) (θ : ℝ)
    {j : ι} (hj : j ≠ I) :
    linFee E A θ s p k I j = θ * (A I - A j) / (E.r + s + E.δ) * k I := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have hk := (linear_equilibrium_iff E A I hI hs hK p k).1 h
  rw [linFee_eq hI hs hK h, hk.2.2 j hj]
  unfold ab
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 331: the bid price `p_j^b = p − θ(A_I − A_j)/(r + s + δ)`:
an investor of type `j ≠ I` selling `k_I` receives `p k_I − φ_j(k_I) = p_j^b k_I`. -/
theorem bid_eq [Nonempty ι] {A : ι → ℝ} {I : ι} (hI : ∀ j, j ≠ I → A j < A I) {s : ℝ}
    (hs : 0 ≤ s) {K : ℝ} (hK : 0 < K) {p : ℝ} {k : ι → ℝ} (h : LinEq E A s p k K) (θ : ℝ)
    {j : ι} (hj : j ≠ I) :
    p * k I - linFee E A θ s p k I j = (p - θ * (A I - A j) / (E.r + s + E.δ)) * k I := by
  rw [linFee_1227 hI hs hK h θ hj]
  ring

/-- Nosal and Rocheteau (2011), p. 331: for `θ > 0` the bid price is below the ask price `p`
(the price at which investors buy, paying no fee). -/
theorem bid_lt {A : ι → ℝ} {I j : ι} (hI : ∀ j, j ≠ I → A j < A I) (hj : j ≠ I) {θ s p : ℝ}
    (hθ : 0 < θ) (hs : 0 ≤ s) : p - θ * (A I - A j) / (E.r + s + E.δ) < p := by
  have := E.r_pos
  have := E.δ_pos
  have : 0 < A I - A j := by linarith [hI j hj]
  have : 0 < θ * (A I - A j) / (E.r + s + E.δ) := by positivity
  linarith

/-- Nosal and Rocheteau (2011), p. 331: the bid–ask spread `p^a − p_j^b = θ d/(r + σ(1 − θ) + δ)`
with `d = A_I − A_j`. -/
noncomputable def spread (r δ θ σ d : ℝ) : ℝ := θ * d / (r + σ * (1 - θ) + δ)

/-- Nosal and Rocheteau (2011), p. 331: `∂spread/∂σ = −θ(1 − θ)d/(r + σ(1 − θ) + δ)² < 0` for
`0 < θ < 1`, `d > 0`. -/
theorem hasDerivAt_spread_sigma {r δ θ σ d : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hσ : 0 ≤ σ) (hd : 0 < d) :
    HasDerivAt (fun σ => spread r δ θ σ d) (-(θ * (1 - θ) * d) / (r + σ * (1 - θ) + δ) ^ 2) σ ∧
      -(θ * (1 - θ) * d) / (r + σ * (1 - θ) + δ) ^ 2 < 0 := by
  have h1θ : 0 < 1 - θ := by linarith
  have hD : r + σ * (1 - θ) + δ ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have hden := (((hasDerivAt_id' σ).mul_const (1 - θ)).const_add r).add_const δ
    have := (hasDerivAt_const σ (θ * d)).div hden hD
    unfold spread
    convert this using 1
    field_simp
    ring
  · have : 0 < θ * (1 - θ) * d := by positivity
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Nosal and Rocheteau (2011), p. 331 (correction): at `θ = 1` the spread `d/(r + δ)` does not
depend on `σ`, so "the spread is decreasing in `σ`" needs `θ < 1`. -/
theorem spread_theta_one (r δ σ1 σ2 d : ℝ) : spread r δ 1 σ1 d = spread r δ 1 σ2 d := by
  simp only [spread, sub_self, mul_zero]

/-- Nosal and Rocheteau (2011), p. 331: `∂spread/∂δ = −θd/(r + σ(1 − θ) + δ)² < 0` for `θ > 0`,
`d > 0`. -/
theorem hasDerivAt_spread_delta {r δ θ σ d : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hσ : 0 ≤ σ) (hd : 0 < d) :
    HasDerivAt (fun δ => spread r δ θ σ d) (-(θ * d) / (r + σ * (1 - θ) + δ) ^ 2) δ ∧
      -(θ * d) / (r + σ * (1 - θ) + δ) ^ 2 < 0 := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hD : r + σ * (1 - θ) + δ ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have hden := (hasDerivAt_id' δ).const_add (r + σ * (1 - θ))
    have := (hasDerivAt_const δ (θ * d)).div hden hD
    unfold spread
    convert this using 1
    field_simp
    ring
  · have : 0 < θ * d := by positivity
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Nosal and Rocheteau (2011), p. 331: `∂spread/∂θ = d(r + σ + δ)/(r + σ(1 − θ) + δ)² > 0` for
`d > 0`. -/
theorem hasDerivAt_spread_theta {r δ θ σ d : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ1 : θ ≤ 1)
    (hσ : 0 ≤ σ) (hd : 0 < d) :
    HasDerivAt (fun θ => spread r δ θ σ d) (d * (r + σ + δ) / (r + σ * (1 - θ) + δ) ^ 2) θ ∧
      0 < d * (r + σ + δ) / (r + σ * (1 - θ) + δ) ^ 2 := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hD : r + σ * (1 - θ) + δ ≠ 0 := by positivity
  refine ⟨?_, by positivity⟩
  have hnum := (hasDerivAt_id' θ).mul_const d
  have hden := ((((hasDerivAt_id' θ).const_sub 1).const_mul σ).const_add r).add_const δ
  have := hnum.div hden hD
  unfold spread
  convert this using 1
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 332: for `θ > 0` the spread is strictly increasing in the
productivity gap `d = A_I − A_j`. -/
theorem spread_strictMono_gap {r δ θ σ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hσ : 0 ≤ σ) : StrictMono (fun d => spread r δ θ σ d) := by
  intro d1 d2 h
  have h1θ : 0 ≤ 1 - θ := by linarith
  unfold spread
  apply div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hθ0) (by positivity)

end NosalRocheteau.OTCMarkets.FeesSpreads

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Trading delays: free entry of dealers

Nosal and Rocheteau (2011), Chapter 12, Section 12.5, pp. 332–336, eqs. (12.28)–(12.31).

Investors meet dealers at rate `σ(υ)`, dealers meet investors at rate `σ(υ)/υ` (`υ` the measure
of dealers); `Matching` records the book's assumptions on `σ(·)`. A dealer's profit is
`(σ(υ)/υ) Φ(σ(υ))` with `Φ(σ) = Σ_ij n_ij φ_j(k_i)` the average fee, and free entry (12.28) sets
it equal to the flow cost `κ > 0`.

* **(12.28) ⇔ (12.29).** `Σ_ij n_ij (k_j − k_i) = 0` (`sum_nss_diff`), so the average fee is
  `θ/(r + s) Σ_ij n_ij [f̄_j(k_j) − f̄_j(k_i)]` (`avgFee_1229`). With `θ = 0` fees vanish and no
  `υ > 0` satisfies free entry (`no_entry_theta_zero`).
* **Existence, corrected.** If the profit exceeds `κ` at some `υ₀` there is an equilibrium
  `υ ≥ υ₀` (`exists_entry_of_lt`); this holds for every `κ` if `σ(υ)/υ → ∞` as `υ → 0⁺`
  (`σ'(0) = ∞`, `exists_entry`). The book's existence claim (pp. 332–333) relies on this, which its
  assumptions do not imply: `σ(υ) = 2√(1 + υ) − 2` satisfies all of them
  (`sigmaC_matching`, `sigmaC_hasDerivAt`) but `σ(υ)/υ < 1` (`sigmaC_ratio_lt_one`,
  `sigmaC_ratio_tendsto_one`), so for `κ` above the bound of the average fee no `υ > 0` is an
  equilibrium (`no_entry_sigmaC`, `no_entry_1230_sigmaC`, `no_entry_1231_sigmaC`). This also
  refutes "dealers' expected profits are strictly positive for small `υ`" (p. 335).
* **`κ → 0`.** Equilibrium measures of dealers tend to `∞` and so does `σ`
  (`tendsto_entry_kappa_zero`).
* **`θ = 1` (12.30).** The average fee is `δC/(σ + δ)` with `C ≥ 0` (`avgFee_theta_one`,
  `C1230_nonneg`); the profit is strictly decreasing (`lhs1230_strictAntiOn`), so there is at most
  one equilibrium (`entry_unique_1230`), and `dυ/dκ < 0` (`entry_kappa_anti_1230`).
* **Linear technologies (12.31).** The average fee is `δθ(A_I − Ā)K/((r + s + δ)(σ + δ))`
  (`avgFee_1231`); the equilibrium is unique (`entry_unique_1231`), `υ` falls with `κ` and rises
  with `θ` and with `K` (`entry_kappa_anti_1231`, `entry_theta_mono_1231`, `entry_K_mono_1231`);
  the effect of `δ` has the sign of `(r + σ(1 − θ))σ − δ₁δ₂` (`entry_delta_1231`), and both signs
  occur (`entry_delta_both_signs`).
* **Linear matching `σ₀υ`.** With a constant average fee `φ̄` the profit is `σ₀φ̄` for every `υ`
  (`linear_matching_profit`).

The "generically odd number of equilibria" and the hump shape of `φ̄(υ)` (pp. 335–336) are
narrative/numerical and not formalised.
-/

namespace NosalRocheteau.OTCMarkets.FreeEntry

open Filter Topology NosalRocheteau.OTCMarkets.Valuation NosalRocheteau.OTCMarkets.SteadyState
open NosalRocheteau.OTCMarkets.AssetPrices NosalRocheteau.OTCMarkets.FeesSpreads

/-! ### The free-entry condition (12.28)–(12.29) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Econ ι)

/-- Nosal and Rocheteau (2011), p. 324, eqs. (12.17)–(12.18): `n_ij = δπ_iπ_j/(σ + δ)` plus
`σπ_i/(σ + δ)` on the diagonal. -/
theorem nss_eq_add (σ : ℝ) (i j : ι) :
    nss E σ i j =
      E.δ * E.π i * E.π j / (σ + E.δ) + if i = j then σ * E.π i / (σ + E.δ) else 0 := by
  by_cases h : i = j
  · subst h; simp only [nss, ↓reduceIte]; ring
  · simp only [nss, h, ↓reduceIte, add_zero]

/-- Nosal and Rocheteau (2011), p. 324:
`Σ_j n_ij x_j = δπ_i/(σ + δ) Σ_j π_j x_j + σπ_i x_i/(σ + δ)`. -/
theorem sum_nss_mul (σ : ℝ) (i : ι) (x : ι → ℝ) :
    ∑ j, nss E σ i j * x j =
      E.δ * E.π i / (σ + E.δ) * avg E x + σ * E.π i / (σ + E.δ) * x i := by
  simp only [nss_eq_add, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, avg, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Nosal and Rocheteau (2011), p. 332: with marginals `π`, `Σ_ij n_ij (k_j − k_i) = 0`. -/
theorem sum_nss_diff {σ : ℝ} (hσ : 0 ≤ σ) (k : ι → ℝ) :
    ∑ i, ∑ j, nss E σ i j * (k j - k i) = 0 := by
  have h1 : ∑ i, ∑ j, nss E σ i j * k j = ∑ j, E.π j * k j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← nss_col_sum E hσ j, colSum]
  have h2 : ∑ i, ∑ j, nss E σ i j * k i = ∑ i, E.π i * k i := clearing_1219 E _
    (nss_row_sum E hσ) k
  simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]

/-- Nosal and Rocheteau (2011), p. 332, eqs. (12.28)–(12.29): the average fee
`Σ_ij n_ij φ_j(k_i)` with the fees (12.14) is `θ/(r + s) Σ_ij n_ij [f̄_j(k_j) − f̄_j(k_i)]`. -/
theorem avgFee_1229 {σ : ℝ} (hσ : 0 ≤ σ) (F : ι → ℝ → ℝ) (θ s p : ℝ) (k : ι → ℝ) :
    ∑ i, ∑ j, nss E σ i j * (θ / (E.r + s) * (F j (k j) - F j (k i) - E.r * p * (k j - k i))) =
      θ / (E.r + s) * ∑ i, ∑ j, nss E σ i j * (F j (k j) - F j (k i)) := by
  have h := sum_nss_diff E hσ k
  have : ∀ i j, nss E σ i j * (θ / (E.r + s) * (F j (k j) - F j (k i) - E.r * p * (k j - k i))) =
      θ / (E.r + s) * (nss E σ i j * (F j (k j) - F j (k i))) -
        θ / (E.r + s) * E.r * p * (nss E σ i j * (k j - k i)) := fun i j => by ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]

/-- Nosal and Rocheteau (2011), p. 332, eq. (12.28): the free-entry condition
`(σ(υ)/υ) Σ_ij n_ij φ_j(k_i) = κ`. -/
def FreeEntry1228 (συ υ κ avgFee : ℝ) : Prop := συ / υ * avgFee = κ

/-- Nosal and Rocheteau (2011), p. 332: with `θ = 0` every fee (12.14) is zero, so for `κ > 0` no
`υ > 0` satisfies free entry: `υ = 0`. -/
theorem no_entry_theta_zero {σ : ℝ} (F : ι → ℝ → ℝ) (s p : ℝ) (k : ι → ℝ) {υ κ : ℝ}
    (hκ : 0 < κ) :
    ¬ FreeEntry1228 σ υ κ
      (∑ i, ∑ j, nss E σ i j *
        (0 / (E.r + s) * (F j (k j) - F j (k i) - E.r * p * (k j - k i)))) := by
  unfold FreeEntry1228
  simp only [zero_div, zero_mul, mul_zero, Finset.sum_const_zero]
  exact hκ.ne

/-! ### Matching functions -/

variable (σm : ℝ → ℝ)

/-- Nosal and Rocheteau (2011), p. 332: the book's assumptions on the matching function:
`σ(0) = 0`, `σ` strictly increasing and continuous, `σ(υ)/υ` strictly decreasing,
`σ(∞) = ∞`, `σ(υ)/υ → 0`. -/
structure Matching where
  zero : σm 0 = 0
  mono : StrictMonoOn σm (Set.Ici 0)
  ratio_anti : StrictAntiOn (fun υ => σm υ / υ) (Set.Ioi 0)
  cont : ContinuousOn σm (Set.Ici 0)
  lim_top : Tendsto σm atTop atTop
  ratio_lim : Tendsto (fun υ => σm υ / υ) atTop (𝓝 0)

/-- Nosal and Rocheteau (2011), p. 332: a dealer's expected profit flow `(σ(υ)/υ) Φ(σ(υ))`
given the average fee `Φ` as a function of the contact rate. -/
noncomputable def profit (Φ : ℝ → ℝ) (υ : ℝ) : ℝ := σm υ / υ * Φ (σm υ)

variable {σm}

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 332: `σ(υ) ≥ 0` for `υ ≥ 0`. -/
theorem Matching.nonneg (hm : Matching σm) {υ : ℝ} (hυ : 0 ≤ υ) : 0 ≤ σm υ := by
  rcases hυ.eq_or_lt with h | h
  · rw [← h, hm.zero]
  · have := hm.mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hυ) h
    rw [hm.zero] at this; exact this.le

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 332: `σ(υ) > 0` for `υ > 0`. -/
theorem Matching.pos (hm : Matching σm) {υ : ℝ} (hυ : 0 < υ) : 0 < σm υ := by
  have := hm.mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hυ.le) hυ
  rwa [hm.zero] at this

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 332–333: the profit tends to `0` as `υ → ∞` when the average
fee is bounded and nonnegative. -/
theorem tendsto_profit_atTop (hm : Matching σm) {Φ : ℝ → ℝ} (hΦ0 : ∀ x, 0 ≤ x → 0 ≤ Φ x)
    {B : ℝ} (hB : ∀ x, 0 ≤ x → Φ x ≤ B) : Tendsto (profit σm Φ) atTop (𝓝 0) := by
  have hU := hm.ratio_lim.mul_const B
  rw [zero_mul] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with υ hυ
    exact mul_nonneg (div_nonneg (hm.nonneg hυ.le) hυ.le) (hΦ0 _ (hm.nonneg hυ.le))
  · filter_upwards [eventually_gt_atTop 0] with υ hυ
    exact mul_le_mul_of_nonneg_left (hB _ (hm.nonneg hυ.le)) (div_nonneg (hm.nonneg hυ.le) hυ.le)

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 332–333 (corrected existence): if the average fee is
continuous, nonnegative and bounded, and the profit exceeds `κ` at some `υ₀ > 0`, there is a
free-entry equilibrium `υ ≥ υ₀`. -/
theorem exists_entry_of_lt (hm : Matching σm) {Φ : ℝ → ℝ} (hΦc : ContinuousOn Φ (Set.Ici 0))
    (hΦ0 : ∀ x, 0 ≤ x → 0 ≤ Φ x) {B : ℝ} (hB : ∀ x, 0 ≤ x → Φ x ≤ B) {κ : ℝ} (hκ : 0 < κ)
    {υ0 : ℝ} (hυ0 : 0 < υ0) (hgt : κ < profit σm Φ υ0) :
    ∃ υ, υ0 ≤ υ ∧ profit σm Φ υ = κ := by
  obtain ⟨b, hb, hb0⟩ := ((tendsto_profit_atTop hm hΦ0 hB).eventually (gt_mem_nhds hκ)).and
    (eventually_gt_atTop υ0) |>.exists
  have hcont : ContinuousOn (profit σm Φ) (Set.Icc υ0 b) := by
    have hpos : ∀ x ∈ Set.Icc υ0 b, 0 < x := fun x hx => lt_of_lt_of_le hυ0 hx.1
    have hσc : ContinuousOn σm (Set.Icc υ0 b) :=
      hm.cont.mono fun x hx => Set.mem_Ici.mpr (hpos x hx).le
    have hΦσ : ContinuousOn (fun x => Φ (σm x)) (Set.Icc υ0 b) :=
      hΦc.comp hσc fun x hx => Set.mem_Ici.mpr (hm.nonneg (hpos x hx).le)
    exact (hσc.div continuousOn_id fun x hx => (hpos x hx).ne').mul hΦσ
  obtain ⟨c, hc, hpc⟩ := intermediate_value_Icc' hb0.le hcont ⟨hb.le, hgt.le⟩
  exact ⟨c, hc.1, hpc⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 332–333 (corrected existence): if `σ(υ)/υ → ∞` as `υ → 0⁺`
(i.e. `σ'(0) = ∞`) and the average fee is continuous, nonnegative, bounded and positive at
`σ = 0`, then for every `κ > 0` there is a free-entry equilibrium `υ > 0`. -/
theorem exists_entry (hm : Matching σm) {Φ : ℝ → ℝ} (hΦc : ContinuousOn Φ (Set.Ici 0))
    (hΦ0 : ∀ x, 0 ≤ x → 0 ≤ Φ x) {B : ℝ} (hB : ∀ x, 0 ≤ x → Φ x ≤ B) (hpos : 0 < Φ 0)
    (hinf : Tendsto (fun υ => σm υ / υ) (𝓝[>] 0) atTop) {κ : ℝ} (hκ : 0 < κ) :
    ∃ υ, 0 < υ ∧ profit σm Φ υ = κ := by
  have hσ0 : Tendsto σm (𝓝[>] 0) (𝓝[Set.Ici 0] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (hm.cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
      rwa [hm.zero] at this
    · filter_upwards [self_mem_nhdsWithin] with υ hυ
      exact Set.mem_Ici.mpr (hm.nonneg (le_of_lt hυ))
  have hΦlim : Tendsto (fun υ => Φ (σm υ)) (𝓝[>] 0) (𝓝 (Φ 0)) :=
    (hΦc 0 (Set.mem_Ici.mpr le_rfl)).tendsto.comp hσ0
  have hP : Tendsto (profit σm Φ) (𝓝[>] 0) atTop := hinf.atTop_mul_pos hpos hΦlim
  obtain ⟨υ0, hgt, hυ0⟩ := ((hP.eventually (eventually_gt_atTop κ)).and
    self_mem_nhdsWithin).exists
  obtain ⟨υ, hle, heq⟩ := exists_entry_of_lt hm hΦc hΦ0 hB hκ hυ0 hgt
  exact ⟨υ, lt_of_lt_of_le hυ0 hle, heq⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 333 ("as `κ` tends to zero … `υ → ∞`, … `σ → ∞`"): if the
average fee is continuous and positive on `[0, ∞)`, every choice of free-entry equilibria
`υ(κ) > 0` tends to `∞` as `κ → 0⁺`, and so does `σ(υ(κ))`. -/
theorem tendsto_entry_kappa_zero (hm : Matching σm) {Φ : ℝ → ℝ}
    (hΦc : ContinuousOn Φ (Set.Ici 0)) (hΦpos : ∀ x, 0 ≤ x → 0 < Φ x) {υ : ℝ → ℝ}
    (hυ : ∀ᶠ κ in 𝓝[>] 0, 0 < υ κ ∧ profit σm Φ (υ κ) = κ) :
    Tendsto υ (𝓝[>] 0) atTop ∧ Tendsto (fun κ => σm (υ κ)) (𝓝[>] 0) atTop := by
  have h1 : Tendsto υ (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro M
    set M' := max M 1 with hM'
    have hM'pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (hm.nonneg hM'pos.le)) (hΦc.mono
        (Set.Icc_subset_Ici_self : Set.Icc 0 (σm M') ⊆ Set.Ici 0))
    have hmpos : 0 < Φ x0 := hΦpos x0 hx0.1
    have hrpos : 0 < σm M' / M' := div_pos (hm.pos hM'pos) hM'pos
    have hbound : ∀ x, 0 < x → x ≤ M' → σm M' / M' * Φ x0 ≤ profit σm Φ x := by
      intro x hx hxM
      have hr : σm M' / M' ≤ σm x / x := by
        rcases hxM.eq_or_lt with h | h
        · rw [h]
        · exact (hm.ratio_anti (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hM'pos) h).le
      have hΦx : Φ x0 ≤ Φ (σm x) := hmin ⟨hm.nonneg hx.le,
        (hm.mono.monotoneOn (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hM'pos.le) hxM)⟩
      exact mul_le_mul hr hΦx hmpos.le (div_nonneg (hm.nonneg hx.le) hx.le)
    filter_upwards [hυ, Ioo_mem_nhdsGT (mul_pos hrpos hmpos)] with κ hκ hκ'
    by_contra hlt
    push Not at hlt
    have := hbound (υ κ) hκ.1 (hlt.le.trans (le_max_left _ _))
    rw [hκ.2] at this
    linarith [hκ'.2]
  exact ⟨h1, hm.lim_top.comp h1⟩

/-! ### The counterexample to the book's existence claim -/

/-- Nosal and Rocheteau (2011), pp. 332–333 (counterexample): the matching function
`σ(υ) = 2√(1 + υ) − 2`. -/
noncomputable def sigmaC (υ : ℝ) : ℝ := 2 * Real.sqrt (1 + υ) - 2

/-- Nosal and Rocheteau (2011), p. 333: `σ(υ)/υ = 2/(√(1 + υ) + 1)` for `υ > 0`. -/
theorem sigmaC_ratio {υ : ℝ} (hυ : 0 < υ) : sigmaC υ / υ = 2 / (Real.sqrt (1 + υ) + 1) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + υ by linarith)
  have hpos : 0 < Real.sqrt (1 + υ) + 1 := by positivity
  rw [div_eq_div_iff hυ.ne' hpos.ne']
  unfold sigmaC
  nlinarith

/-- Nosal and Rocheteau (2011), p. 332 (counterexample): `σ(υ) = 2√(1 + υ) − 2` satisfies all of
the book's assumptions on the matching function. -/
theorem sigmaC_matching : Matching sigmaC where
  zero := by simp only [sigmaC, add_zero, Real.sqrt_one]; ring
  mono := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) ≤ x := hx
    have := Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 + x < 1 + y)
    unfold sigmaC
    linarith
  ratio_anti := by
    intro x hx y hy hxy
    simp only
    rw [sigmaC_ratio hx, sigmaC_ratio hy]
    have hx' : (0 : ℝ) < x := hx
    have := Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 + x < 1 + y)
    apply div_lt_div_of_pos_left two_pos (by positivity) (by linarith)
  cont := by
    unfold sigmaC
    exact ((continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.add continuous_id))).sub continuous_const).continuousOn
  lim_top := by
    have h := Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    exact tendsto_atTop_add_const_right _ (-2) (h.const_mul_atTop two_pos) |>.congr
      fun υ => by simp only [sigmaC, Function.comp_apply, id]; ring
  ratio_lim := by
    have h := Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have h2 := (tendsto_atTop_add_const_right _ 1 h).inv_tendsto_atTop.const_mul 2
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with υ hυ
    rw [sigmaC_ratio hυ]
    simp only [Function.comp_apply, id, Pi.inv_apply, div_eq_mul_inv]

/-- Nosal and Rocheteau (2011), p. 332 (counterexample): `σ(υ) = 2√(1 + υ) − 2` is continuously
differentiable, `σ'(υ) = 1/√(1 + υ)` for `υ > −1`. -/
theorem sigmaC_hasDerivAt {υ : ℝ} (hυ : -1 < υ) :
    HasDerivAt sigmaC (1 / Real.sqrt (1 + υ)) υ := by
  have h1 : HasDerivAt (fun x => 1 + x) 1 υ := (hasDerivAt_id' υ).const_add 1
  have h2 := ((HasDerivAt.sqrt h1 (by linarith)).const_mul 2).sub_const 2
  unfold sigmaC
  convert h2 using 1
  have : 0 < Real.sqrt (1 + υ) := Real.sqrt_pos.mpr (by linarith)
  field_simp

/-- Nosal and Rocheteau (2011), p. 333 (counterexample): `σ(υ)/υ < 1` for every `υ > 0`. -/
theorem sigmaC_ratio_lt_one {υ : ℝ} (hυ : 0 < υ) : sigmaC υ / υ < 1 := by
  rw [sigmaC_ratio hυ, div_lt_one (by positivity)]
  have := Real.sqrt_lt_sqrt (by norm_num) (by linarith : (1 : ℝ) < 1 + υ)
  rw [Real.sqrt_one] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 333 (counterexample): `σ(υ)/υ → 1` as `υ → 0⁺`: the rate at
which a dealer meets investors does not grow without bound as the number of dealers vanishes. -/
theorem sigmaC_ratio_tendsto_one : Tendsto (fun υ => sigmaC υ / υ) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun υ : ℝ => 2 / (Real.sqrt (1 + υ) + 1) :=
    continuous_const.div ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).add
      continuous_const) fun υ => by positivity
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero, Real.sqrt_one] at h
  norm_num at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with υ hυ
  rw [sigmaC_ratio hυ]

/-- Nosal and Rocheteau (2011), pp. 332–333 (counterexample): with `σ(υ) = 2√(1 + υ) − 2` and an
average fee `0 ≤ Φ ≤ B`, the profit is below `B` for every `υ > 0`, so for `κ ≥ B` no `υ > 0`
satisfies free entry. -/
theorem no_entry_sigmaC {Φ : ℝ → ℝ} (hΦ0 : ∀ x, 0 ≤ x → 0 ≤ Φ x) {B : ℝ}
    (hB : ∀ x, 0 ≤ x → Φ x ≤ B) {κ : ℝ} (hκ : 0 < κ) (hκB : B ≤ κ) {υ : ℝ} (hυ : 0 < υ) :
    profit sigmaC Φ υ < κ := by
  have hσ := sigmaC_matching.nonneg hυ.le
  have hr := sigmaC_ratio_lt_one hυ
  have hr0 : 0 ≤ sigmaC υ / υ := div_nonneg hσ hυ.le
  have h1 := hB _ hσ
  have h2 := hΦ0 _ hσ
  unfold profit
  rcases (h2.trans h1).eq_or_lt with hB0 | hBpos
  · rw [← hB0] at h1
    have : Φ (sigmaC υ) = 0 := le_antisymm h1 h2
    rw [this, mul_zero]; exact hκ
  · calc sigmaC υ / υ * Φ (sigmaC υ) ≤ sigmaC υ / υ * B := mul_le_mul_of_nonneg_left h1 hr0
      _ < 1 * B := mul_lt_mul_of_pos_right hr hBpos
      _ ≤ κ := by linarith

/-! ### The case `θ = 1` (12.30) -/

/-- Nosal and Rocheteau (2011), p. 333, eq. (12.30): with `θ = 1`, the constant
`C = Σ_ij π_iπ_j [f̄_j(k_j) − f̄_j(k_i)]/r` (with `f̄`, `k` at effective rate `0`). -/
noncomputable def C1230 (F : ι → ℝ → ℝ) (k : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, E.π i * E.π j * (F j (k j) - F j (k i)) / E.r

/-- Nosal and Rocheteau (2011), p. 333, eqs. (12.29)–(12.30): with `θ = 1` (effective rate `0`)
the average fee is `δC/(σ + δ)`. -/
theorem avgFee_theta_one {σ : ℝ} (hσ : 0 ≤ σ) (F : ι → ℝ → ℝ) (p : ℝ) (k : ι → ℝ) :
    ∑ i, ∑ j, nss E σ i j * (1 / (E.r + σ * (1 - 1)) *
      (F j (k j) - F j (k i) - E.r * p * (k j - k i))) = E.δ / (σ + E.δ) * C1230 E F k := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have hd : σ + E.δ ≠ 0 := by positivity
  rw [avgFee_1229 E hσ F 1 (σ * (1 - 1)) p k]
  simp only [sub_self, mul_zero, add_zero]
  have : ∀ i, ∑ j, nss E σ i j * (F j (k j) - F j (k i)) =
      ∑ j, E.δ * E.π i * E.π j / (σ + E.δ) * (F j (k j) - F j (k i)) := by
    intro i
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nss_eq_add]
    by_cases h : i = j
    · subst h; simp only [sub_self, mul_zero]
    · simp only [h, ↓reduceIte, add_zero]
  simp only [this, C1230, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 333: if each `k_j ≥ 0` maximises `F_j(k) − rpk` on `[0, ∞)`
then `C ≥ 0`. -/
theorem C1230_nonneg (F : ι → ℝ → ℝ) (p : ℝ) (k : ι → ℝ) (hk : ∀ j, 0 ≤ k j)
    (hmax : ∀ j, IsMaxOn (fun x => F j x - E.r * p * x) (Set.Ici 0) (k j)) :
    0 ≤ C1230 E F k := by
  have hr := E.r_pos
  have hsym : ∑ i, ∑ j, E.π i * E.π j * (k j - k i) = 0 := by
    have h1 : ∑ i, ∑ j, E.π i * E.π j * (k j - k i) = ∑ i, ∑ j, E.π j * E.π i * (k i - k j) := by
      rw [Finset.sum_comm]
    have h2 : ∑ i, ∑ j, E.π j * E.π i * (k i - k j) = -∑ i, ∑ j, E.π i * E.π j * (k j - k i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hge : 0 ≤ ∑ i, ∑ j, E.π i * E.π j *
      ((F j (k j) - E.r * p * k j) - (F j (k i) - E.r * p * k i)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      have := hmax j (Set.mem_Ici.mpr (hk i))
      simp only [Set.mem_ofPred_eq] at this
      have := mul_pos (E.π_pos i) (E.π_pos j)
      nlinarith
  have heq : ∑ i, ∑ j, E.π i * E.π j * (F j (k j) - F j (k i)) =
      ∑ i, ∑ j, E.π i * E.π j * ((F j (k j) - E.r * p * k j) - (F j (k i) - E.r * p * k i)) +
        E.r * p * ∑ i, ∑ j, E.π i * E.π j * (k j - k i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold C1230
  simp only [← Finset.sum_div]
  apply div_nonneg _ hr.le
  rw [heq, hsym, mul_zero, add_zero]
  exact hge

/-- Nosal and Rocheteau (2011), p. 333, eq. (12.30): the left side
`(σ(υ)/υ) δC/(σ(υ) + δ)`. -/
noncomputable def lhs1230 (σm : ℝ → ℝ) (δ C υ : ℝ) : ℝ := profit σm (fun σ => δ / (σ + δ) * C) υ

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 333: for `C > 0` the left side of (12.30) is strictly
decreasing in `υ > 0`. -/
theorem lhs1230_strictAntiOn (hm : Matching σm) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    StrictAntiOn (lhs1230 σm δ C) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have hr := hm.ratio_anti hx hy hxy
  simp only at hr
  have hσ := hm.mono (Set.mem_Ici.mpr hx'.le) (Set.mem_Ici.mpr hy'.le) hxy
  have hσx := hm.pos hx'
  have hσy := hm.pos hy'
  unfold lhs1230 profit
  have h1 : δ / (σm y + δ) * C < δ / (σm x + δ) * C :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hδ (by positivity) (by linarith)) hC
  have h0 : 0 < δ / (σm y + δ) * C := by positivity
  calc σm y / y * (δ / (σm y + δ) * C) < σm x / x * (δ / (σm y + δ) * C) :=
        mul_lt_mul_of_pos_right hr h0
    _ ≤ σm x / x * (δ / (σm x + δ) * C) :=
        mul_le_mul_of_nonneg_left h1.le (div_nonneg hσx.le hx'.le)

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 333: with `θ = 1` there is at most one free-entry equilibrium
`υ > 0` (for `C = 0` there is none). -/
theorem entry_unique_1230 (hm : Matching σm) {δ C κ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hκ : 0 < κ) {υ1 υ2 : ℝ} (h1 : 0 < υ1) (h2 : 0 < υ2) (e1 : lhs1230 σm δ C υ1 = κ)
    (e2 : lhs1230 σm δ C υ2 = κ) : υ1 = υ2 := by
  rcases hC.eq_or_lt with h | h
  · exfalso
    rw [← h] at e1
    simp only [lhs1230, profit, mul_zero] at e1
    linarith
  · exact (lhs1230_strictAntiOn hm hδ h).injOn h1 h2 (e1.trans e2.symm)

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 333: with `θ = 1`, higher operating costs reduce the measure
of dealers: `κ₁ < κ₂` implies `υ(κ₂) < υ(κ₁)` (`dυ/dκ < 0`). -/
theorem entry_kappa_anti_1230 (hm : Matching σm) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    {κ1 κ2 υ1 υ2 : ℝ} (h1 : 0 < υ1) (h2 : 0 < υ2) (e1 : lhs1230 σm δ C υ1 = κ1)
    (e2 : lhs1230 σm δ C υ2 = κ2) (hκ : κ1 < κ2) : υ2 < υ1 := by
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with h | h
  · rw [h] at e1; linarith
  · have := lhs1230_strictAntiOn hm hδ hC h1 h2 h; linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 332–333 (corrected existence, `θ = 1`): if `C > 0` and
`σ(υ)/υ → ∞` as `υ → 0⁺`, (12.30) has a solution `υ > 0` for every `κ > 0`. -/
theorem entry_exists_1230 (hm : Matching σm) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hinf : Tendsto (fun υ => σm υ / υ) (𝓝[>] 0) atTop) {κ : ℝ} (hκ : 0 < κ) :
    ∃ υ, 0 < υ ∧ lhs1230 σm δ C υ = κ := by
  refine exists_entry hm (Φ := fun σ => δ / (σ + δ) * C) ?_ (fun x hx => by positivity)
    (B := C) (fun x hx => ?_) (by simp only [zero_add, div_self hδ.ne', one_mul]; exact hC)
    hinf hκ
  · exact ((continuousOn_const.div (continuousOn_id.add continuousOn_const)
      fun x hx => by have : (0 : ℝ) ≤ x := hx; change x + δ ≠ 0; positivity).mul
        continuousOn_const)
  · have hx' : (0 : ℝ) ≤ x := hx
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 332–333 (counterexample, `θ = 1`): with
`σ(υ) = 2√(1 + υ) − 2` and `κ ≥ C`, no `υ > 0` solves (12.30). -/
theorem no_entry_1230_sigmaC {δ C κ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hκ : 0 < κ) (hκC : C ≤ κ)
    {υ : ℝ} (hυ : 0 < υ) : lhs1230 sigmaC δ C υ < κ := by
  refine no_entry_sigmaC (fun x hx => by positivity) (B := C) (fun x hx => ?_) hκ hκC hυ
  have hx' : (0 : ℝ) ≤ x := hx
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Linear technologies (12.31) -/

/-- Nosal and Rocheteau (2011), p. 334, eq. (12.31): the average fee as a function of the contact
rate, `δθc/((r + σ(1 − θ) + δ)(σ + δ))` with `c = (A_I − Ā)K`. -/
noncomputable def fee1231 (r δ θ c σ : ℝ) : ℝ := δ * θ * c / ((r + σ * (1 - θ) + δ) * (σ + δ))

/-- Nosal and Rocheteau (2011), pp. 333–334, eqs. (12.29)–(12.31): in the linear equilibrium of
(12.25), the average fee `Σ_ij n_ij φ_j(k_i)` at contact rate `σ` (effective rate
`s = σ(1 − θ)`) is `δθ(A_I − Ā)K/((r + s + δ)(σ + δ))`. -/
theorem avgFee_1231 [Nonempty ι] {A : ι → ℝ} {I : ι} (hI : ∀ j, j ≠ I → A j < A I) {σ θ : ℝ}
    (hσ : 0 ≤ σ) (hθ : θ ≤ 1) {K : ℝ} (hK : 0 < K) {p : ℝ} {k : ι → ℝ}
    (h : LinEq E A (σ * (1 - θ)) p k K) :
    ∑ i, ∑ j, nss E σ i j * linFee E A θ (σ * (1 - θ)) p k i j =
      fee1231 E.r E.δ θ ((A I - avg E A) * K) σ := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have hs : 0 ≤ σ * (1 - θ) := mul_nonneg hσ (by linarith)
  have hk := (linear_equilibrium_iff E A I hI hs hK p k).1 h
  have hπI := E.π_pos I
  set s := σ * (1 - θ) with hsdef
  have hfee : ∀ i j, linFee E A θ s p k i j =
      θ / (E.r + s) * (-(ab E A s j - ab E A s I) * k i) := by
    intro i j
    rw [linFee_eq hI hs hK h]
    by_cases hj : j = I
    · rw [hj]; ring
    · rw [hk.2.2 j hj]; ring
  have hrow : ∀ i, ∑ j, nss E σ i j * linFee E A θ s p k i j =
      θ / (E.r + s) * (-k i) * (E.δ * E.π i / (σ + E.δ) * (avg E A - ab E A s I) +
        σ * E.π i / (σ + E.δ) * (ab E A s i - ab E A s I)) := by
    intro i
    have := sum_nss_mul E σ i (fun j => ab E A s j - ab E A s I)
    rw [avg_sub, avg_ab E A hs, avg_const] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hfee]; ring
  simp only [hrow]
  rw [Finset.sum_eq_single I (fun j _ hj => by rw [hk.2.2 j hj]; ring)
    (fun h => absurd (Finset.mem_univ I) h), hk.2.1]
  unfold fee1231 ab
  simp only [← hsdef]
  have hd1 : E.r + s + E.δ ≠ 0 := by positivity
  have hd2 : σ + E.δ ≠ 0 := by positivity
  have hd3 : E.r + s ≠ 0 := by positivity
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 334, eq. (12.31): the left side
`(σ(υ)/υ) δθc/((r + σ(υ)(1 − θ) + δ)(σ(υ) + δ))`. -/
noncomputable def lhs1231 (σm : ℝ → ℝ) (r δ θ c υ : ℝ) : ℝ := profit σm (fee1231 r δ θ c) υ

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: for `0 ≤ θ ≤ 1`, the average fee (12.31) is strictly
decreasing in the contact rate `σ ≥ 0` when `δθc > 0`. -/
theorem fee1231_strictAntiOn {r δ θ c : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hc : 0 < c) : StrictAntiOn (fee1231 r δ θ c) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) ≤ x := hx
  have hy' : (0 : ℝ) ≤ y := hy
  have h1θ : 0 ≤ 1 - θ := by linarith
  unfold fee1231
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  have : x * (1 - θ) ≤ y * (1 - θ) := mul_le_mul_of_nonneg_right hxy.le h1θ
  have h2 : 0 < r + x * (1 - θ) + δ := by positivity
  nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: the left side of (12.31) is strictly decreasing in
`υ > 0`. -/
theorem lhs1231_strictAntiOn (hm : Matching σm) {r δ θ c : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : 0 < c) : StrictAntiOn (lhs1231 σm r δ θ c) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have hratio := hm.ratio_anti hx hy hxy
  simp only at hratio
  have hσ := hm.mono (Set.mem_Ici.mpr hx'.le) (Set.mem_Ici.mpr hy'.le) hxy
  have hf := fee1231_strictAntiOn hr hδ hθ0 hθ1 hc (Set.mem_Ici.mpr (hm.nonneg hx'.le))
    (Set.mem_Ici.mpr (hm.nonneg hy'.le)) hσ
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hfy : 0 < fee1231 r δ θ c (σm y) := by
    unfold fee1231; have := hm.nonneg hy'.le; positivity
  unfold lhs1231 profit
  calc σm y / y * fee1231 r δ θ c (σm y) < σm x / x * fee1231 r δ θ c (σm y) :=
        mul_lt_mul_of_pos_right hratio hfy
    _ ≤ σm x / x * fee1231 r δ θ c (σm x) :=
        mul_le_mul_of_nonneg_left hf.le (div_nonneg (hm.nonneg hx'.le) hx'.le)

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: with linear technologies the free-entry equilibrium is
unique. -/
theorem entry_unique_1231 (hm : Matching σm) {r δ θ c κ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : 0 < c) {υ1 υ2 : ℝ} (h1 : 0 < υ1) (h2 : 0 < υ2)
    (e1 : lhs1231 σm r δ θ c υ1 = κ) (e2 : lhs1231 σm r δ θ c υ2 = κ) : υ1 = υ2 :=
  (lhs1231_strictAntiOn hm hr hδ hθ0 hθ1 hc).injOn h1 h2 (e1.trans e2.symm)

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: a comparative-statics device: if the profit curves are
strictly decreasing and the second lies above the first, the second equilibrium is larger. -/
theorem entry_shift {G1 G2 : ℝ → ℝ} (hG2 : StrictAntiOn G2 (Set.Ioi 0))
    (habove : ∀ υ, 0 < υ → G1 υ < G2 υ) {υ1 υ2 κ : ℝ} (h1 : 0 < υ1) (h2 : 0 < υ2)
    (e1 : G1 υ1 = κ) (e2 : G2 υ2 = κ) : υ1 < υ2 := by
  by_contra hle
  push Not at hle
  have h3 := habove υ1 h1
  rcases hle.eq_or_lt with h | h
  · rw [h] at e2; linarith
  · have := hG2 h2 h1 h; linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: `∂υ/∂κ < 0` in (12.31): `κ₁ < κ₂` gives `υ₂ < υ₁`. -/
theorem entry_kappa_anti_1231 (hm : Matching σm) {r δ θ c : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : 0 < c) {κ1 κ2 υ1 υ2 : ℝ} (h1 : 0 < υ1) (h2 : 0 < υ2)
    (e1 : lhs1231 σm r δ θ c υ1 = κ1) (e2 : lhs1231 σm r δ θ c υ2 = κ2) (hκ : κ1 < κ2) :
    υ2 < υ1 := by
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with h | h
  · rw [h] at e1; linarith
  · have := lhs1231_strictAntiOn hm hr hδ hθ0 hθ1 hc h1 h2 h; linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: `∂υ/∂θ > 0` in (12.31): `θ₁ < θ₂` gives `υ₁ < υ₂`. -/
theorem entry_theta_mono_1231 (hm : Matching σm) {r δ c κ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hc : 0 < c) {θ1 θ2 υ1 υ2 : ℝ} (hθ1 : 0 < θ1) (h12 : θ1 < θ2) (hθ2 : θ2 ≤ 1)
    (h1 : 0 < υ1) (h2 : 0 < υ2) (e1 : lhs1231 σm r δ θ1 c υ1 = κ)
    (e2 : lhs1231 σm r δ θ2 c υ2 = κ) : υ1 < υ2 := by
  refine entry_shift (lhs1231_strictAntiOn hm hr hδ (hθ1.trans h12) hθ2 hc) (fun υ hυ => ?_)
    h1 h2 e1 e2
  have hσ := hm.nonneg hυ.le
  have hratio : 0 < σm υ / υ := div_pos (hm.pos hυ) hυ
  unfold lhs1231 profit fee1231
  apply mul_lt_mul_of_pos_left _ hratio
  rw [div_lt_div_iff₀ (by have : 0 ≤ 1 - θ1 := by linarith
                          positivity) (by have : 0 ≤ 1 - θ2 := by linarith
                                          positivity)]
  have : 0 < δ * c * (σm υ + δ) := by positivity
  nlinarith [mul_pos this (show 0 < θ2 - θ1 by linarith)]

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: `∂υ/∂K > 0` in (12.31) (with `c = (A_I − Ā)K`,
`A_I > Ā`): `c₁ < c₂` gives `υ₁ < υ₂`. -/
theorem entry_K_mono_1231 (hm : Matching σm) {r δ θ κ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {c1 c2 υ1 υ2 : ℝ} (hc1 : 0 < c1) (h12 : c1 < c2)
    (h1 : 0 < υ1) (h2 : 0 < υ2) (e1 : lhs1231 σm r δ θ c1 υ1 = κ)
    (e2 : lhs1231 σm r δ θ c2 υ2 = κ) : υ1 < υ2 := by
  refine entry_shift (lhs1231_strictAntiOn hm hr hδ hθ0 hθ1 (hc1.trans h12)) (fun υ hυ => ?_)
    h1 h2 e1 e2
  have hσ := hm.nonneg hυ.le
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hratio : 0 < σm υ / υ := div_pos (hm.pos hυ) hυ
  unfold lhs1231 profit fee1231
  apply mul_lt_mul_of_pos_left _ hratio
  apply div_lt_div_of_pos_right _ (by positivity)
  exact mul_lt_mul_of_pos_left h12 (by positivity)

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: at a given contact rate `σ` the average fee (12.31)
changes with `δ` by the sign of `aσ − δ₁δ₂`, `a = r + σ(1 − θ)`. -/
theorem fee1231_delta_sub {r θ c σ δ1 δ2 : ℝ} (hr : 0 < r) (hθ1 : θ ≤ 1) (hσ : 0 ≤ σ)
    (hδ1 : 0 < δ1) (hδ2 : 0 < δ2) :
    fee1231 r δ2 θ c σ - fee1231 r δ1 θ c σ =
      θ * c * (δ2 - δ1) * ((r + σ * (1 - θ)) * σ - δ1 * δ2) /
        ((r + σ * (1 - θ) + δ1) * (σ + δ1) * ((r + σ * (1 - θ) + δ2) * (σ + δ2))) := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have : 0 < r + σ * (1 - θ) := by positivity
  unfold fee1231
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334 (`dυ/dδ ≷ 0`): let `υ₁` solve (12.31) with `δ₁` and `υ₂`
with `δ₂ > δ₁`, and `a = r + σ(υ₁)(1 − θ)`. If `δ₁δ₂ < aσ(υ₁)` then `υ₁ < υ₂`; if
`δ₁δ₂ > aσ(υ₁)` then `υ₂ < υ₁`. -/
theorem entry_delta_1231 (hm : Matching σm) {r θ c κ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hc : 0 < c) {δ1 δ2 υ1 υ2 : ℝ} (hδ1 : 0 < δ1) (h12 : δ1 < δ2) (h1 : 0 < υ1)
    (h2 : 0 < υ2) (e1 : lhs1231 σm r δ1 θ c υ1 = κ) (e2 : lhs1231 σm r δ2 θ c υ2 = κ) :
    (δ1 * δ2 < (r + σm υ1 * (1 - θ)) * σm υ1 → υ1 < υ2) ∧
      ((r + σm υ1 * (1 - θ)) * σm υ1 < δ1 * δ2 → υ2 < υ1) := by
  have hδ2 : 0 < δ2 := hδ1.trans h12
  have hσ := hm.nonneg h1.le
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hratio : 0 < σm υ1 / υ1 := div_pos (hm.pos h1) h1
  have hd := fee1231_delta_sub (c := c) hr hθ1 hσ hδ1 hδ2
  have hden : 0 < (r + σm υ1 * (1 - θ) + δ1) * (σm υ1 + δ1) *
      ((r + σm υ1 * (1 - θ) + δ2) * (σm υ1 + δ2)) := by positivity
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hup : lhs1231 σm r δ1 θ c υ1 < lhs1231 σm r δ2 θ c υ1 := by
      unfold lhs1231 profit
      apply mul_lt_mul_of_pos_left _ hratio
      have : 0 < fee1231 r δ2 θ c (σm υ1) - fee1231 r δ1 θ c (σm υ1) := by
        rw [hd]
        apply div_pos _ hden
        have : 0 < δ2 - δ1 := by linarith
        have : 0 < (r + σm υ1 * (1 - θ)) * σm υ1 - δ1 * δ2 := by linarith
        positivity
      linarith
    rcases hle.eq_or_lt with h | h
    · rw [h] at e2; linarith
    · have := lhs1231_strictAntiOn hm hr hδ2 hθ0 hθ1 hc h2 h1 h; linarith
  · intro hgt
    by_contra hle
    push Not at hle
    have hdown : lhs1231 σm r δ2 θ c υ1 < lhs1231 σm r δ1 θ c υ1 := by
      unfold lhs1231 profit
      apply mul_lt_mul_of_pos_left _ hratio
      have : fee1231 r δ2 θ c (σm υ1) - fee1231 r δ1 θ c (σm υ1) < 0 := by
        rw [hd]
        apply div_neg_of_neg_of_pos _ hden
        have : 0 < δ2 - δ1 := by linarith
        have : 0 < θ * c * (δ2 - δ1) := by positivity
        nlinarith
      linarith
    rcases hle.eq_or_lt with h | h
    · rw [← h] at e2; linarith
    · have := lhs1231_strictAntiOn hm hr hδ2 hθ0 hθ1 hc h1 h2 h; linarith

/-- Nosal and Rocheteau (2011), p. 334: `σ(υ) = √υ` satisfies the book's assumptions on the
matching function, with `σ(υ)/υ → ∞` as `υ → 0⁺`. -/
theorem sqrt_matching : Matching Real.sqrt where
  zero := Real.sqrt_zero
  mono := fun x hx y _ hxy => Real.sqrt_lt_sqrt hx hxy
  ratio_anti := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    simp only
    rw [div_lt_div_iff₀ hy' hx']
    have h1 := Real.sqrt_lt_sqrt hx'.le hxy
    have hsx := Real.sq_sqrt hx'.le
    have hsy := Real.sq_sqrt hy'.le
    have hpx := Real.sqrt_pos.mpr hx'
    have hpy := Real.sqrt_pos.mpr hy'
    have e : Real.sqrt x * y - Real.sqrt y * x =
        Real.sqrt x * Real.sqrt y * (Real.sqrt y - Real.sqrt x) := by
      linear_combination (-Real.sqrt x) * hsy + (Real.sqrt y) * hsx
    have := mul_pos (mul_pos hpx hpy) (sub_pos.mpr h1)
    linarith
  cont := Real.continuous_sqrt.continuousOn
  lim_top := Real.tendsto_sqrt_atTop
  ratio_lim := by
    have h := Real.tendsto_sqrt_atTop.inv_tendsto_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with υ hυ
    have hs := Real.sq_sqrt hυ.le
    have : 0 < Real.sqrt υ := Real.sqrt_pos.mpr hυ
    simp only [Pi.inv_apply]
    field_simp
    nlinarith

/-- Nosal and Rocheteau (2011), p. 334: for `σ(υ) = √υ`, `σ(υ)/υ → ∞` as `υ → 0⁺`. -/
theorem sqrt_ratio_tendsto : Tendsto (fun υ => Real.sqrt υ / υ) (𝓝[>] 0) atTop := by
  have h : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.sqrt_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with υ hυ
      exact Real.sqrt_pos.mpr hυ
  refine (tendsto_inv_nhdsGT_zero.comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with υ hυ
  have hυ' : (0 : ℝ) < υ := hυ
  have hs := Real.sq_sqrt hυ'.le
  have : 0 < Real.sqrt υ := Real.sqrt_pos.mpr hυ'
  simp only [Function.comp_apply]
  field_simp
  nlinarith

/-- Nosal and Rocheteau (2011), p. 334 (corrected existence, linear technologies): with
`σ(υ)/υ → ∞` as `υ → 0⁺`, (12.31) has a solution `υ > 0` for every `κ > 0`. -/
theorem entry_exists_1231 {σm : ℝ → ℝ} (hm : Matching σm) {r δ θ c : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : 0 < c)
    (hinf : Tendsto (fun υ => σm υ / υ) (𝓝[>] 0) atTop) {κ : ℝ} (hκ : 0 < κ) :
    ∃ υ, 0 < υ ∧ lhs1231 σm r δ θ c υ = κ := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  refine exists_entry hm (Φ := fee1231 r δ θ c) ?_ (fun x hx => ?_) (B := fee1231 r δ θ c 0)
    (fun x hx => ?_) ?_ hinf hκ
  · unfold fee1231
    refine continuousOn_const.div (((continuousOn_const.add (continuousOn_id.mul
      continuousOn_const)).add continuousOn_const).mul (continuousOn_id.add continuousOn_const))
      fun x hx => ?_
    have : (0 : ℝ) ≤ x := hx
    positivity
  · have : (0 : ℝ) ≤ x := hx
    unfold fee1231; positivity
  · rcases hx.eq_or_lt with h | h
    · rw [← h]
    · exact (fee1231_strictAntiOn hr hδ hθ0 hθ1 hc (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr hx) h).le
  · unfold fee1231; positivity

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 332–334 (counterexample, linear technologies, any
`θ ∈ (0, 1]`): with `σ(υ) = 2√(1 + υ) − 2` and `κ ≥ θc/(r + δ)` no `υ > 0` solves (12.31),
although dealers have bargaining power `θ > 0`. -/
theorem no_entry_1231_sigmaC {r δ θ c κ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hc : 0 < c) (hκ : 0 < κ) (hκc : fee1231 r δ θ c 0 ≤ κ) {υ : ℝ}
    (hυ : 0 < υ) : lhs1231 sigmaC r δ θ c υ < κ := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  refine no_entry_sigmaC (fun x hx => ?_) (B := fee1231 r δ θ c 0) (fun x hx => ?_) hκ hκc hυ
  · have : (0 : ℝ) ≤ x := hx
    unfold fee1231; positivity
  · rcases hx.eq_or_lt with h | h
    · rw [← h]
    · exact (fee1231_strictAntiOn hr hδ hθ0 hθ1 hc (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr hx) h).le

/-- Nosal and Rocheteau (2011), p. 334 ("`dυ/dδ ≷ 0`": both signs occur): with `σ(υ) = √υ`,
`r = 1`, `θ = 1/2`, `c = 1`, the equilibrium measure of dealers rises from `δ = 1/2` to `δ = 1`
(at `κ` making `υ = 1` the equilibrium for `δ = 1/2`) and falls from `δ = 2` to `δ = 3` (at `κ`
making `υ = 1` the equilibrium for `δ = 2`). -/
theorem entry_delta_both_signs :
    (∃ υ2, 1 < υ2 ∧ lhs1231 Real.sqrt 1 1 (1 / 2) 1 υ2 = lhs1231 Real.sqrt 1 (1 / 2) (1 / 2) 1 1) ∧
      ∃ υ2, 0 < υ2 ∧ υ2 < 1 ∧
        lhs1231 Real.sqrt 1 3 (1 / 2) 1 υ2 = lhs1231 Real.sqrt 1 2 (1 / 2) 1 1 := by
  have hκ1 : 0 < lhs1231 Real.sqrt 1 (1 / 2) (1 / 2) 1 1 := by
    unfold lhs1231 profit fee1231; simp only [Real.sqrt_one]; norm_num
  have hκ2 : 0 < lhs1231 Real.sqrt 1 2 (1 / 2) 1 1 := by
    unfold lhs1231 profit fee1231; simp only [Real.sqrt_one]; norm_num
  obtain ⟨u, hu, hue⟩ := entry_exists_1231 sqrt_matching (θ := 1 / 2) (c := 1) one_pos one_pos
    (by norm_num) (by norm_num) one_pos sqrt_ratio_tendsto hκ1
  obtain ⟨v, hv, hve⟩ := entry_exists_1231 sqrt_matching (θ := 1 / 2) (c := 1) one_pos
    (by norm_num : (0 : ℝ) < 3) (by norm_num) (by norm_num) one_pos sqrt_ratio_tendsto hκ2
  refine ⟨⟨u, ?_, hue⟩, ⟨v, hv, ?_, hve⟩⟩
  · exact (entry_delta_1231 sqrt_matching one_pos (by norm_num) (by norm_num) one_pos
      (by norm_num) (by norm_num) one_pos hu rfl hue).1 (by simp only [Real.sqrt_one]; norm_num)
  · exact (entry_delta_1231 sqrt_matching one_pos (by norm_num) (by norm_num) one_pos
      (by norm_num) (by norm_num) one_pos hv rfl hve).2 (by simp only [Real.sqrt_one]; norm_num)

/-! ### Linear matching -/

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 335–336: with linear matching `σ(υ) = σ₀υ` and a constant
average fee `φ̄`, the profit is `σ₀φ̄` for every `υ > 0`: no `υ > 0` is an equilibrium if
`σ₀φ̄ < κ` (`υ = 0`), profits are positive for every `υ` if `σ₀φ̄ > κ` (`υ = ∞`), and every `υ` is
an equilibrium if `σ₀φ̄ = κ`. -/
theorem linear_matching_profit {σ0 φbar : ℝ} {υ : ℝ} (hυ : 0 < υ) :
    profit (fun υ => σ0 * υ) (fun _ => φbar) υ = σ0 * φbar := by
  unfold profit
  field_simp

end NosalRocheteau.OTCMarkets.FreeEntry

set_option linter.style.longLine false
#print axioms NosalRocheteau.OTCMarkets.Valuation.Econ
#print axioms NosalRocheteau.OTCMarkets.Valuation.Econ.mk
#print axioms NosalRocheteau.OTCMarkets.Valuation.Econ.r
#print axioms NosalRocheteau.OTCMarkets.Valuation.Econ.δ
#print axioms NosalRocheteau.OTCMarkets.Valuation.Econ.π
#print axioms NosalRocheteau.OTCMarkets.Valuation.Econ.r_pos
#print axioms NosalRocheteau.OTCMarkets.Valuation.Econ.δ_pos
#print axioms NosalRocheteau.OTCMarkets.Valuation.Econ.π_pos
#print axioms NosalRocheteau.OTCMarkets.Valuation.Econ.π_sum
#print axioms NosalRocheteau.OTCMarkets.Valuation.Tech
#print axioms NosalRocheteau.OTCMarkets.Valuation.Tech.mk
#print axioms NosalRocheteau.OTCMarkets.Valuation.Tech.f
#print axioms NosalRocheteau.OTCMarkets.Valuation.Tech.mono
#print axioms NosalRocheteau.OTCMarkets.Valuation.Tech.concave
#print axioms NosalRocheteau.OTCMarkets.Valuation.Tech.cont
#print axioms NosalRocheteau.OTCMarkets.Valuation.uniformEcon
#print axioms NosalRocheteau.OTCMarkets.Valuation.avg
#print axioms NosalRocheteau.OTCMarkets.Valuation.fbar
#print axioms NosalRocheteau.OTCMarkets.Valuation.avg_const
#print axioms NosalRocheteau.OTCMarkets.Valuation.avg_add
#print axioms NosalRocheteau.OTCMarkets.Valuation.avg_smul
#print axioms NosalRocheteau.OTCMarkets.Valuation.avg_sub
#print axioms NosalRocheteau.OTCMarkets.Valuation.avg_fbar
#print axioms NosalRocheteau.OTCMarkets.Valuation.nashObj
#print axioms NosalRocheteau.OTCMarkets.Valuation.NashFeasible
#print axioms NosalRocheteau.OTCMarkets.Valuation.nash_isMax_iff
#print axioms NosalRocheteau.OTCMarkets.Valuation.Bellman121
#print axioms NosalRocheteau.OTCMarkets.Valuation.Bellman128
#print axioms NosalRocheteau.OTCMarkets.Valuation.nashFee
#print axioms NosalRocheteau.OTCMarkets.Valuation.bellman121_iff_bellman128
#print axioms NosalRocheteau.OTCMarkets.Valuation.bellman128_iff_fee_zero
#print axioms NosalRocheteau.OTCMarkets.Valuation.Sys129
#print axioms NosalRocheteau.OTCMarkets.Valuation.omega
#print axioms NosalRocheteau.OTCMarkets.Valuation.bellman128_iff_sys129
#print axioms NosalRocheteau.OTCMarkets.Valuation.gam
#print axioms NosalRocheteau.OTCMarkets.Valuation.closedV
#print axioms NosalRocheteau.OTCMarkets.Valuation.sum_sys129
#print axioms NosalRocheteau.OTCMarkets.Valuation.sys129_iff
#print axioms NosalRocheteau.OTCMarkets.Valuation.closedV_sub_eq
#print axioms NosalRocheteau.OTCMarkets.Valuation.closedV_isMaxOn_iff
#print axioms NosalRocheteau.OTCMarkets.Valuation.value_unique
#print axioms NosalRocheteau.OTCMarkets.Valuation.gamSol
#print axioms NosalRocheteau.OTCMarkets.Valuation.value_exists
#print axioms NosalRocheteau.OTCMarkets.Valuation.fee_eq_1214
#print axioms NosalRocheteau.OTCMarkets.Valuation.isMaxOn_unique
#print axioms NosalRocheteau.OTCMarkets.Valuation.strictConcaveOn_sub_linear
#print axioms NosalRocheteau.OTCMarkets.Valuation.fbar_strictConcaveOn
#print axioms NosalRocheteau.OTCMarkets.Valuation.fbar_strictMonoOn
#print axioms NosalRocheteau.OTCMarkets.Valuation.fbar_continuousOn
#print axioms NosalRocheteau.OTCMarkets.Valuation.fbar_argmax_unique
#print axioms NosalRocheteau.OTCMarkets.Valuation.closedV_strictConcaveOn
#print axioms NosalRocheteau.OTCMarkets.Valuation.tendsto_fbar
#print axioms NosalRocheteau.OTCMarkets.Valuation.tendsto_fbar_sigma
#print axioms NosalRocheteau.OTCMarkets.Valuation.not_tendsto_fbar_theta_one
#print axioms NosalRocheteau.OTCMarkets.Valuation.IsMarginal
#print axioms NosalRocheteau.OTCMarkets.Valuation.IsMarginal.mk
#print axioms NosalRocheteau.OTCMarkets.Valuation.IsMarginal.cont
#print axioms NosalRocheteau.OTCMarkets.Valuation.IsMarginal.anti
#print axioms NosalRocheteau.OTCMarkets.Valuation.IsMarginal.lim0
#print axioms NosalRocheteau.OTCMarkets.Valuation.IsMarginal.limInf
#print axioms NosalRocheteau.OTCMarkets.Valuation.margInv
#print axioms NosalRocheteau.OTCMarkets.Valuation.IsMarginal.pos
#print axioms NosalRocheteau.OTCMarkets.Valuation.IsMarginal.exists_eq
#print axioms NosalRocheteau.OTCMarkets.Valuation.margInv_spec
#print axioms NosalRocheteau.OTCMarkets.Valuation.margInv_eq_iff
#print axioms NosalRocheteau.OTCMarkets.Valuation.margInv_apply
#print axioms NosalRocheteau.OTCMarkets.Valuation.margInv_strictAntiOn
#print axioms NosalRocheteau.OTCMarkets.Valuation.margInv_continuousOn
#print axioms NosalRocheteau.OTCMarkets.Valuation.tendsto_margInv_zero
#print axioms NosalRocheteau.OTCMarkets.Valuation.tendsto_margInv_atTop
#print axioms NosalRocheteau.OTCMarkets.Valuation.tendsto_margInv_of_tendsto
#print axioms NosalRocheteau.OTCMarkets.Valuation.marginal_argmax
#print axioms NosalRocheteau.OTCMarkets.Valuation.SmoothTech
#print axioms NosalRocheteau.OTCMarkets.Valuation.SmoothTech.mk
#print axioms NosalRocheteau.OTCMarkets.Valuation.SmoothTech.f'
#print axioms NosalRocheteau.OTCMarkets.Valuation.SmoothTech.hasDeriv
#print axioms NosalRocheteau.OTCMarkets.Valuation.SmoothTech.cont'
#print axioms NosalRocheteau.OTCMarkets.Valuation.SmoothTech.inada0
#print axioms NosalRocheteau.OTCMarkets.Valuation.SmoothTech.inadaInf
#print axioms NosalRocheteau.OTCMarkets.Valuation.SmoothTech.isMarginal
#print axioms NosalRocheteau.OTCMarkets.Valuation.fbar_hasDerivAt
#print axioms NosalRocheteau.OTCMarkets.Valuation.fbar_isMarginal
#print axioms NosalRocheteau.OTCMarkets.Valuation.demand
#print axioms NosalRocheteau.OTCMarkets.Valuation.demand_spec
#print axioms NosalRocheteau.OTCMarkets.Valuation.demand_strict_max
#print axioms NosalRocheteau.OTCMarkets.Valuation.demand_isMaxOn
#print axioms NosalRocheteau.OTCMarkets.Valuation.demand_unique
#print axioms NosalRocheteau.OTCMarkets.Valuation.demand_strictAntiOn
#print axioms NosalRocheteau.OTCMarkets.Valuation.demand_continuousOn
#print axioms NosalRocheteau.OTCMarkets.Valuation.cobbDouglas
#print axioms NosalRocheteau.OTCMarkets.Valuation.cobbDouglasSmooth
#print axioms NosalRocheteau.OTCMarkets.SteadyState.FlowBalance
#print axioms NosalRocheteau.OTCMarkets.SteadyState.nss
#print axioms NosalRocheteau.OTCMarkets.SteadyState.rowSum
#print axioms NosalRocheteau.OTCMarkets.SteadyState.colSum
#print axioms NosalRocheteau.OTCMarkets.SteadyState.sum_erase_eq
#print axioms NosalRocheteau.OTCMarkets.SteadyState.flowBalance_iff_sums
#print axioms NosalRocheteau.OTCMarkets.SteadyState.sum_erase_pi
#print axioms NosalRocheteau.OTCMarkets.SteadyState.nss_row_sum
#print axioms NosalRocheteau.OTCMarkets.SteadyState.nss_symm
#print axioms NosalRocheteau.OTCMarkets.SteadyState.nss_col_sum
#print axioms NosalRocheteau.OTCMarkets.SteadyState.flowBalance_iff
#print axioms NosalRocheteau.OTCMarkets.SteadyState.hasDerivAt_nss_offdiag
#print axioms NosalRocheteau.OTCMarkets.SteadyState.hasDerivAt_nss_diag
#print axioms NosalRocheteau.OTCMarkets.SteadyState.deriv_nss_diag_pos_iff
#print axioms NosalRocheteau.OTCMarkets.SteadyState.pi_lt_one_of_ne
#print axioms NosalRocheteau.OTCMarkets.SteadyState.nss_diag_const_of_subsingleton
#print axioms NosalRocheteau.OTCMarkets.SteadyState.tendsto_nss_diag
#print axioms NosalRocheteau.OTCMarkets.SteadyState.tendsto_nss_offdiag
#print axioms NosalRocheteau.OTCMarkets.SteadyState.clearing_1219
#print axioms NosalRocheteau.OTCMarkets.SteadyState.aggDemand
#print axioms NosalRocheteau.OTCMarkets.SteadyState.aggDemand_strictAntiOn
#print axioms NosalRocheteau.OTCMarkets.SteadyState.aggDemand_continuousOn
#print axioms NosalRocheteau.OTCMarkets.SteadyState.tendsto_aggDemand_zero
#print axioms NosalRocheteau.OTCMarkets.SteadyState.tendsto_aggDemand_atTop
#print axioms NosalRocheteau.OTCMarkets.SteadyState.existsUnique_clearing
#print axioms NosalRocheteau.OTCMarkets.SteadyState.clearingPrice
#print axioms NosalRocheteau.OTCMarkets.SteadyState.clearingPrice_spec
#print axioms NosalRocheteau.OTCMarkets.SteadyState.tendsto_clearingPrice
#print axioms NosalRocheteau.OTCMarkets.SteadyState.steadyState_existsUnique
#print axioms NosalRocheteau.OTCMarkets.SteadyState.tendsto_demand_sigma
#print axioms NosalRocheteau.OTCMarkets.SteadyState.tendsto_price_sigma
#print axioms NosalRocheteau.OTCMarkets.SteadyState.tendsto_eqDemand_sigma
#print axioms NosalRocheteau.OTCMarkets.SteadyState.tendsto_fbar_comp
#print axioms NosalRocheteau.OTCMarkets.SteadyState.tendsto_fee_sigma
#print axioms NosalRocheteau.OTCMarkets.SteadyState.fee_theta_one_const
#print axioms NosalRocheteau.OTCMarkets.SteadyState.not_tendsto_fee_theta_one
#print axioms NosalRocheteau.OTCMarkets.SteadyState.dealerValue
#print axioms NosalRocheteau.OTCMarkets.SteadyState.dealerValue_nonneg
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.ab
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.wt
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.fbar_mul
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.ab_eq
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.wt_mem
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.wt_lt
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.avg_pos
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.ab_pos
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.avg_ab
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.ab_lt_iff
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.ab_gt_iff
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.rpow_beta_alpha_sub_one
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.rpow_beta_one_sub
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.rpow_one_sub_beta
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.demand_cd
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.demand_cd_powerMean
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.demand_cd_lt_iff
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.demand_cd_gt_iff
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.demand_theta_one
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.cd_theta_one_counterex
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.priceCD
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.sumCD_pos
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.priceCD_eq_1222
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.priceCD_pos
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.aggDemand_priceCD
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.clearingPrice_cd
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.avg_bracket
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.convex_spread_le
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.strictConvex_spread_lt
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.strictConvexOn_scaled_rpow
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.sumCD_eq_spread
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.priceCD_mono
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.priceCD_strictMono
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.log_isMaxOn
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.log_foc
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.fbar_log
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.price_log_1224
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.price_log_exists
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.LinEq
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.ab_lt_of_lt
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.linear_equilibrium_iff
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.linPrice
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.linear_price_1225
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.avg_lt_top
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.hasDerivAt_linPrice_sigma
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.linPrice_sigma_deriv_pos_iff
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.hasDerivAt_linPrice_theta
#print axioms NosalRocheteau.OTCMarkets.AssetPrices.hasDerivAt_linPrice_delta
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.cd_strict_max
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.abW
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.Mw
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.kW
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.rpW
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.bracketW
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.wtR
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.feeW
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.abW_pos
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.Mw_pos
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.kW_pos
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.rpW_pos
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.kW_eq
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.bracketW_nonneg
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.bracketW_le
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.kW_ne
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.fee_1226
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.rp_cd_eq
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.demand_cd_eq_kW
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.fee_cd_eq_feeW
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.wtR_mem
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.feeW_nonneg
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.feeW_pos
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.feeW_le
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_bracketW
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_feeW_sigma_atTop
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_feeW_patient
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_feeW_sigma_zero
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.not_tendsto_feeW_sigma_zero
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_beta
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_ratio_pow
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.Dnorm
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.kW_eq_ratio
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_Dnorm
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_kW_alpha_one_off
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_kW_alpha_one_top
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_rpW_alpha_one
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_bracketW_alpha_one
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_feeW_alpha_one_zero
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.tendsto_feeW_alpha_one_1227
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.linFee
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.linFee_eq
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.linFee_eq_zero
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.linFee_1227
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.bid_eq
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.bid_lt
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.spread
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.hasDerivAt_spread_sigma
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.spread_theta_one
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.hasDerivAt_spread_delta
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.hasDerivAt_spread_theta
#print axioms NosalRocheteau.OTCMarkets.FeesSpreads.spread_strictMono_gap
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.nss_eq_add
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.sum_nss_mul
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.sum_nss_diff
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.avgFee_1229
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.FreeEntry1228
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.no_entry_theta_zero
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.Matching
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.Matching.mk
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.Matching.zero
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.Matching.mono
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.Matching.ratio_anti
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.Matching.cont
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.Matching.lim_top
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.Matching.ratio_lim
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.profit
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.Matching.nonneg
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.Matching.pos
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.tendsto_profit_atTop
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.exists_entry_of_lt
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.exists_entry
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.tendsto_entry_kappa_zero
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.sigmaC
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.sigmaC_ratio
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.sigmaC_matching
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.sigmaC_hasDerivAt
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.sigmaC_ratio_lt_one
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.sigmaC_ratio_tendsto_one
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.no_entry_sigmaC
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.C1230
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.avgFee_theta_one
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.C1230_nonneg
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.lhs1230
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.lhs1230_strictAntiOn
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.entry_unique_1230
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.entry_kappa_anti_1230
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.entry_exists_1230
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.no_entry_1230_sigmaC
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.fee1231
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.avgFee_1231
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.lhs1231
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.fee1231_strictAntiOn
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.lhs1231_strictAntiOn
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.entry_unique_1231
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.entry_shift
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.entry_kappa_anti_1231
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.entry_theta_mono_1231
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.entry_K_mono_1231
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.fee1231_delta_sub
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.entry_delta_1231
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.sqrt_matching
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.sqrt_ratio_tendsto
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.entry_exists_1231
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.no_entry_1231_sigmaC
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.entry_delta_both_signs
#print axioms NosalRocheteau.OTCMarkets.FreeEntry.linear_matching_profit
