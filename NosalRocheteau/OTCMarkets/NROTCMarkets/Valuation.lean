/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Bargaining
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Algebra.Order.LiminfLimsup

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
