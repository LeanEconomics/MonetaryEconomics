/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.PortfolioSurplus
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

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
