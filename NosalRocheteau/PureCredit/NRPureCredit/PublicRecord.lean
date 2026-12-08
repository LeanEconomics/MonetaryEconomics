/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRPureCredit.Commitment

/-!
# Credit with public record keeping

Nosal and Rocheteau (2011), Chapter 2, Section 2.3, pp. 31–38. Buyers cannot commit; a public
record of all trades and the threat of global autarky support credit. Constraints (2.19)–(2.21)
with the stationary values (2.1)–(2.2) reduce to (2.22)–(2.23) and define
`A^PR = {c(q) ≤ y ≤ σ u(q)/(r + σ)}` (2.24), the core allocation set with `k = σ/(r + σ)`.

Main results: `mem_APR_iff` ((2.19)–(2.21) ⇔ `A^PR`, (2.24)); `eq_2_21_imp_2_20`;
`APR_ssubset_AC`; `APR_ssubset_sigma`, `APR_ssubset_r` (strictly expanding in `σ`, shrinking
in `r`); the patient limit in its precise form `iUnion_APR` (`⋃_{r > 0} A^PR` is `A^C` without
its upper boundary `y = u(q)`, plus autarky) with `eventually_mem_APR`; (2.25) and the
threshold `β̄(σ) = c(q*)/(c(q*) + σ(u(q*) − c(q*)))`, strictly decreasing in `σ`
(`qstar_IF_iff_betaBar`, `betaBar_strictAntiOn`), and `lt_qstar_of_lt_betaBar`; the buyer's
take-it-or-leave-it problem (2.26)–(2.28) (`tioli_isMaxOn_iff`); its equilibria
(`isTioliEq_iff`: autarky, and exactly one credit equilibrium, with `V^s = 0` and
`V^b = σ(u(q) − c(q))/(1 − β)`), efficient iff (2.25) (`tioli_efficient_iff`), otherwise
trading `q_e = q̂(σ/(r + σ))`, the largest root of `c(q) = σu(q)/(r + σ)`
(`isTioliEq_fst_eq_qe`, `roots_eq`), increasing in `σ` and decreasing in `r`
(`qhat_strictMonoOn_sigma`, `qhat_strictAntiOn_r`); autarky is always an equilibrium
(`autarky_isTioliEq`, `autarky_only_allocation`). Instances with `u = 2√q`, `c = q`:
`β̄(σ) = 1/(1 + σ)`, `q̂(k) = 4k²`, an efficient and an inefficient parameterisation.
-/

namespace NosalRocheteau.PureCredit.PublicRecord

open Filter Topology NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Allocations
  NosalRocheteau.Environment.Bargaining NosalRocheteau.Environment.Env
  NosalRocheteau.Environment.Examples NosalRocheteau.PureCredit.Commitment

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 32, eq. (2.19): the seller's participation constraint
against global autarky, `−c(q) + y + βV^s ≥ 0`. -/
def sellerPartPR (β Vs q y : ℝ) : Prop := 0 ≤ -P.c q + y + β * Vs

/-- Nosal and Rocheteau (2011), p. 32, eq. (2.20): the buyer's participation constraint
against global autarky, `u(q) − y + βV^b ≥ 0`. -/
def buyerPartPR (β Vb q y : ℝ) : Prop := 0 ≤ P.u q - y + β * Vb

/-- Nosal and Rocheteau (2011), p. 33, eq. (2.21): the buyer's repayment incentive constraint
`−y + βV^b ≥ 0`. -/
def buyerIC (β Vb y : ℝ) : Prop := 0 ≤ -y + β * Vb

/-- Nosal and Rocheteau (2011), p. 33: (2.21) implies (2.20) (for `q ≥ 0`, as `u(q) ≥ 0`). -/
theorem eq_2_21_imp_2_20 {β Vb q y : ℝ} (hq : 0 ≤ q) (h : buyerIC β Vb y) :
    buyerPartPR P β Vb q y := by
  unfold buyerIC at h
  unfold buyerPartPR
  linarith [P.u_nonneg hq]

/-- Nosal and Rocheteau (2011), p. 33, eq. (2.22): with the stationary seller value (2.2),
the seller's participation constraint (2.19) is `−c(q) + y ≥ 0`. -/
theorem eq_2_22 {β σ q y : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 ≤ σ) :
    sellerPartPR P β (sellerValue P β σ q y) q y ↔ P.c q ≤ y := by
  unfold sellerPartPR sellerValue
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hk : 0 ≤ β * σ / (1 - β) := div_nonneg (mul_nonneg h0.le hσ) (by linarith)
  have e : -P.c q + y + β * (σ * (-P.c q + y) / (1 - β)) =
      (-P.c q + y) * (1 + β * σ / (1 - β)) := by
    field_simp
  rw [e]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    nlinarith
  · intro h
    exact mul_nonneg (by linarith) (by linarith)

/-- Nosal and Rocheteau (2011), p. 33, eq. (2.23): with the stationary buyer value (2.1), the
buyer's incentive constraint (2.21) is `σ(u(q) − y)/r ≥ y`, `r = β⁻¹ − 1`. -/
theorem eq_2_23 {β σ q y : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    buyerIC β (buyerValue P β σ q y) y ↔ y ≤ σ * (P.u q - y) / rate β := by
  unfold buyerIC buyerValue
  have hr := beta_div_one_sub h0 h1
  have e : β * (σ * (P.u q - y) / (1 - β)) = σ * (P.u q - y) / rate β := by
    calc β * (σ * (P.u q - y) / (1 - β)) = σ * (P.u q - y) * (β / (1 - β)) := by ring
      _ = σ * (P.u q - y) / rate β := by rw [hr]; ring
  rw [e]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 34, eq. (2.24): the incentive-feasible set under public
record keeping `A^PR = {(q, y) ∈ ℝ²₊ : c(q) ≤ y ≤ σu(q)/(r + σ)}`, the core allocation set
with `k = σ/(r + σ)`. -/
def APR (r σ : ℝ) : Set (ℝ × ℝ) := allocSet P (σ / (r + σ))

/-- Nosal and Rocheteau (2011), p. 34, eq. (2.24): membership in `A^PR`. -/
theorem mem_APR {r σ q y : ℝ} :
    (q, y) ∈ APR P r σ ↔ 0 ≤ q ∧ P.c q ≤ y ∧ y ≤ σ / (r + σ) * P.u q :=
  Iff.rfl

/-- Nosal and Rocheteau (2011), pp. 32–34, eqs. (2.19)–(2.24): with the stationary values
(2.1)–(2.2), an allocation with `q ≥ 0` satisfies the seller's participation constraint (2.19),
the buyer's participation constraint (2.20) and the buyer's repayment constraint (2.21) iff it
lies in `A^PR` with `r = β⁻¹ − 1`. -/
theorem mem_APR_iff {β σ q y : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    (0 ≤ q ∧ sellerPartPR P β (sellerValue P β σ q y) q y ∧
        buyerPartPR P β (buyerValue P β σ q y) q y ∧ buyerIC β (buyerValue P β σ q y) y) ↔
      (q, y) ∈ APR P (rate β) σ := by
  rw [mem_APR]
  constructor
  · rintro ⟨hq, hs, _, hic⟩
    refine ⟨hq, (eq_2_22 P h0 h1 hσ.le).mp hs, (le_beta_value_iff h0 h1 hσ).mp ?_⟩
    unfold buyerIC buyerValue at hic
    linarith
  · rintro ⟨hq, hc, hk⟩
    have hic : buyerIC β (buyerValue P β σ q y) y := by
      have := (le_beta_value_iff h0 h1 hσ).mpr hk
      unfold buyerIC buyerValue
      linarith
    exact ⟨hq, (eq_2_22 P h0 h1 hσ.le).mpr hc, eq_2_21_imp_2_20 P hq hic, hic⟩

/-- Nosal and Rocheteau (2011), p. 35 (first relaxation): replacing (2.19)–(2.20) by the
commitment participation constraints (2.3)–(2.4) leaves `A^PR` unchanged. -/
theorem mem_APR_iff_commitment_pc {β σ q y Vb Vs : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hσ : 0 < σ) :
    (0 ≤ q ∧ buyerPC P β Vb q y ∧ sellerPC P β Vs q y ∧ buyerIC β (buyerValue P β σ q y) y) ↔
      (q, y) ∈ APR P (rate β) σ := by
  rw [mem_APR]
  unfold buyerPC sellerPC
  constructor
  · rintro ⟨hq, _, hs, hic⟩
    refine ⟨hq, by linarith, (le_beta_value_iff h0 h1 hσ).mp ?_⟩
    unfold buyerIC buyerValue at hic
    linarith
  · rintro ⟨hq, hc, hk⟩
    have hic : buyerIC β (buyerValue P β σ q y) y := by
      have := (le_beta_value_iff h0 h1 hσ).mpr hk
      unfold buyerIC buyerValue
      linarith
    have hr := rate_pos h0 h1
    have hk1 : σ / (rate β + σ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hu := P.u_nonneg hq
    have hyu : y ≤ P.u q := hk.trans (by nlinarith)
    exact ⟨hq, by linarith, by linarith, hic⟩

/-- Nosal and Rocheteau (2011), p. 34: in `A^PR` (`r ≥ 0`) the payment is nonnegative and the
stationary values satisfy `V^s ≥ 0`, `V^b ≥ 0`. -/
theorem values_nonneg_of_mem_APR {β σ q y : ℝ} (h1 : β < 1) (hσ : 0 < σ) (hr : 0 ≤ rate β)
    (hx : (q, y) ∈ APR P (rate β) σ) :
    0 ≤ y ∧ 0 ≤ sellerValue P β σ q y ∧ 0 ≤ buyerValue P β σ q y := by
  obtain ⟨hq, hc, hk⟩ := (mem_APR P).mp hx
  have hk1 : σ / (rate β + σ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hu := P.u_nonneg hq
  have hcq := P.c_nonneg hq
  have hyu : y ≤ P.u q := hk.trans (by nlinarith)
  refine ⟨by linarith, ?_, ?_⟩
  · unfold sellerValue
    exact div_nonneg (mul_nonneg hσ.le (by linarith)) (by linarith)
  · unfold buyerValue
    exact div_nonneg (mul_nonneg hσ.le (by linarith)) (by linarith)

/-- Nosal and Rocheteau (2011), p. 34: `u(q) − y ≥ 0` is necessary for (2.23) (with `q, y ≥ 0`,
`σ ≥ 0`, `r > 0`). -/
theorem u_sub_nonneg_of_eq_2_23 {r σ q y : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hq : 0 ≤ q)
    (hy : 0 ≤ y) (h : y ≤ σ * (P.u q - y) / r) : 0 ≤ P.u q - y := by
  by_contra hneg
  push Not at hneg
  have : σ * (P.u q - y) / r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hσ hneg.le) hr.le
  have hy0 : y = 0 := by linarith
  have := P.u_nonneg hq
  linarith

/-- Nosal and Rocheteau (2011), p. 34: `u(q) − y ≥ 0` is not sufficient for (2.23): for `q > 0`
the payment `y = u(q)` leaves `u(q) − y = 0` but violates (2.23). -/
theorem not_eq_2_23_of_upper {r σ q : ℝ} (hq : 0 < q) :
    ¬ P.u q ≤ σ * (P.u q - P.u q) / r := by
  rw [sub_self, mul_zero, zero_div, not_le]
  exact P.u_pos hq

/-- Nosal and Rocheteau (2011), p. 34: allocation sets strictly increase with `k > 0`. -/
theorem allocSet_ssubset {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    allocSet P k₁ ⊂ allocSet P k₂ := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨allocSet_mono P hk.le, fun h => ?_⟩
  obtain ⟨q, hq, hlt⟩ := P.exists_c_lt_mul_u hk₁
  have hu := P.u_pos hq
  have hmem : (q, k₂ * P.u q) ∈ allocSet P k₂ := ⟨hq.le, by simp only; nlinarith, le_rfl⟩
  rw [← h] at hmem
  obtain ⟨_, _, h3⟩ := hmem
  nlinarith

/-- Nosal and Rocheteau (2011), p. 34: `A^PR ⊆ A^C` (for `r ≥ 0`, `σ > 0`). -/
theorem APR_subset_AC {r σ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ) : APR P r σ ⊆ AC P :=
  allocSet_mono P ((div_le_one (by linarith)).mpr (by linarith))

/-- Nosal and Rocheteau (2011), p. 34: `A^PR` is strictly smaller than `A^C` (for `r > 0`):
`(q*, u(q*)) ∈ A^C \ A^PR`. -/
theorem APR_ssubset_AC {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) : APR P r σ ⊂ AC P := by
  have h := allocSet_ssubset P (sigma_div_pos hr.le hσ) (sigma_div_lt_one hr hσ)
  exact h

/-- Nosal and Rocheteau (2011), p. 34: `A^PR` expands as `σ` increases (`r ≥ 0`). -/
theorem APR_mono_sigma {r σ₁ σ₂ : ℝ} (hr : 0 ≤ r) (hσ₁ : 0 < σ₁) (h : σ₁ ≤ σ₂) :
    APR P r σ₁ ⊆ APR P r σ₂ := by
  refine allocSet_mono P ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 34: `A^PR` strictly expands as `σ` increases (`r > 0`). -/
theorem APR_ssubset_sigma {r σ₁ σ₂ : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (h : σ₁ < σ₂) :
    APR P r σ₁ ⊂ APR P r σ₂ :=
  allocSet_ssubset P (sigma_div_pos hr.le hσ₁)
    (sigma_div_strictMonoOn hr (Set.mem_Ioi.mpr hσ₁) (Set.mem_Ioi.mpr (hσ₁.trans h)) h)

/-- Nosal and Rocheteau (2011), p. 34: `A^PR` expands as agents become more patient (`r`
decreases, `r ≥ 0`). -/
theorem APR_anti_r {r₁ r₂ σ : ℝ} (hr₁ : 0 ≤ r₁) (hσ : 0 < σ) (h : r₁ ≤ r₂) :
    APR P r₂ σ ⊆ APR P r₁ σ := by
  refine allocSet_mono P ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 34: `A^PR` strictly expands as `r` decreases. -/
theorem APR_ssubset_r {r₁ r₂ σ : ℝ} (hr₁ : 0 ≤ r₁) (hσ : 0 < σ) (h : r₁ < r₂) :
    APR P r₂ σ ⊂ APR P r₁ σ :=
  allocSet_ssubset P (sigma_div_pos (hr₁.trans h.le) hσ)
    (sigma_div_strictAntiOn hσ (Set.mem_Ici.mpr hr₁) (Set.mem_Ici.mpr (hr₁.trans h.le)) h)

/-- Nosal and Rocheteau (2011), pp. 34–35 (`A^PR → A^C` as `r → 0`, precise form): every
allocation of `A^C` strictly below the upper boundary `y = u(q)` belongs to `A^PR` for all
sufficiently small `r > 0`. -/
theorem eventually_mem_APR {σ : ℝ} (hσ : 0 < σ) {x : ℝ × ℝ} (hx : x ∈ AC P)
    (hlt : x.2 < P.u x.1) : ∀ᶠ r in 𝓝[>] 0, x ∈ APR P r σ := by
  obtain ⟨hq, hc, _⟩ := (mem_AC_iff P).mp hx
  have hu : 0 < P.u x.1 := by linarith [P.c_nonneg hq]
  have hratio : x.2 / P.u x.1 < 1 := (div_lt_one hu).mpr hlt
  filter_upwards [(tendsto_order.1 (tendsto_sigma_div hσ)).1 _ hratio] with r hr
  refine ⟨hq, hc, ?_⟩
  have := (div_lt_iff₀ hu).mp hr
  linarith

/-- Nosal and Rocheteau (2011), p. 34: for `r > 0` no allocation on the upper boundary
`y = u(q)`, `q > 0`, of `A^C` is in `A^PR`. -/
theorem not_mem_APR_of_upper {r σ q : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hq : 0 < q) :
    (q, P.u q) ∉ APR P r σ := by
  rintro ⟨_, _, h⟩
  have hk := sigma_div_lt_one hr hσ
  have hu := P.u_pos hq
  simp only at h
  nlinarith

/-- Nosal and Rocheteau (2011), pp. 34–35 (`A^PR → A^C` as `r → 0`, precise form): the union of
the sets `A^PR` over `r > 0` is `A^C` without its upper boundary `y = u(q)`, together with
autarky `(0, 0)`. -/
theorem iUnion_APR {σ : ℝ} (hσ : 0 < σ) :
    (⋃ r > 0, APR P r σ) = {x | x ∈ AC P ∧ x.2 < P.u x.1} ∪ {((0 : ℝ), (0 : ℝ))} := by
  ext ⟨q, y⟩
  simp only [Set.mem_iUnion, exists_prop, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, hx⟩
    have hAC := APR_subset_AC P hr.le hσ hx
    obtain ⟨hq, hc, hk⟩ := (mem_APR P).mp hx
    rcases hq.lt_or_eq with hq | hq
    · left
      refine ⟨hAC, ?_⟩
      have := sigma_div_lt_one hr hσ
      have := P.u_pos hq
      nlinarith
    · right
      subst hq
      rw [P.c_zero] at hc
      rw [P.u_zero, mul_zero] at hk
      exact ⟨rfl, le_antisymm hk hc⟩
  · rintro (⟨hx, hlt⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨r, hr, hr0⟩ := ((eventually_mem_APR P hσ hx hlt).and self_mem_nhdsWithin).exists
      exact ⟨r, hr0, hr⟩
    · exact ⟨1, one_pos, zero_mem_allocSet P _⟩

/-- Nosal and Rocheteau (2011), p. 34 (correction of "`A^PR → A^C`" read as set equality): the
union of the `A^PR` over `r > 0` is not `A^C`, since `(q*, u(q*))` is never reached. -/
theorem iUnion_APR_ne_AC {σ : ℝ} (hσ : 0 < σ) : (⋃ r > 0, APR P r σ) ≠ AC P := by
  intro h
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  have hmem : (P.qstar, P.u P.qstar) ∈ AC P :=
    qstar_prod_subset_AC P ⟨rfl, by linarith, le_rfl⟩
  rw [← h] at hmem
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨r, hr, hx⟩ := hmem
  exact not_mem_APR_of_upper P hr hσ P.qstar_pos hx

/-- Nosal and Rocheteau (2011), p. 35, eq. (2.25): `q*` is incentive-feasible under public
record keeping iff `c(q*) ≤ σu(q*)/(r + σ)`. -/
theorem eq_2_25 (r σ : ℝ) :
    (∃ y, (P.qstar, y) ∈ APR P r σ) ↔ P.c P.qstar ≤ σ / (r + σ) * P.u P.qstar :=
  exists_qstar_mem_iff P _

/-- Nosal and Rocheteau (2011), p. 35: the threshold discount factor
`β̄(σ) = c(q*)/(c(q*) + σ(u(q*) − c(q*)))`. -/
noncomputable def betaBar (σ : ℝ) : ℝ :=
  P.c P.qstar / (P.c P.qstar + σ * (P.u P.qstar - P.c P.qstar))

/-- Nosal and Rocheteau (2011), p. 35: (2.25) holds iff `β ≥ β̄(σ)` (`β ∈ (0, 1)`, `σ > 0`). -/
theorem eq_2_25_iff_betaBar {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    P.c P.qstar ≤ σ / (rate β + σ) * P.u P.qstar ↔ betaBar P σ ≤ β := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  have hc := P.c_pos P.qstar_pos
  have hd : 0 < 1 - β + β * σ := by nlinarith
  have hden : 0 < P.c P.qstar + σ * (P.u P.qstar - P.c P.qstar) := by nlinarith
  rw [sigma_div_eq_beta h0 h1 hσ, div_mul_eq_mul_div, le_div_iff₀ hd]
  unfold betaBar
  rw [div_le_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 35: `q*` is incentive-feasible under public record keeping
iff `β ≥ β̄(σ)`. -/
theorem qstar_IF_iff_betaBar {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    (∃ y, (P.qstar, y) ∈ APR P (rate β) σ) ↔ betaBar P σ ≤ β :=
  (eq_2_25 P _ _).trans (eq_2_25_iff_betaBar P h0 h1 hσ)

/-- Nosal and Rocheteau (2011), p. 35: `β̄(σ) ∈ (0, 1)` for `σ > 0`. -/
theorem betaBar_mem_Ioo {σ : ℝ} (hσ : 0 < σ) : betaBar P σ ∈ Set.Ioo 0 1 := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  have hc := P.c_pos P.qstar_pos
  have hden : 0 < P.c P.qstar + σ * (P.u P.qstar - P.c P.qstar) := by nlinarith
  refine ⟨div_pos hc hden, (div_lt_one hden).mpr (by nlinarith)⟩

/-- Nosal and Rocheteau (2011), p. 35: the threshold `β̄(σ)` is strictly decreasing in `σ`. -/
theorem betaBar_strictAntiOn : StrictAntiOn (betaBar P) (Set.Ioi 0) := by
  intro σ₁ (h₁ : 0 < σ₁) σ₂ (h₂ : 0 < σ₂) hlt
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  have hc := P.c_pos P.qstar_pos
  unfold betaBar
  rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [mul_lt_mul_of_pos_left hlt (mul_pos hc hS)]

/-- Nosal and Rocheteau (2011), p. 35: if `β < β̄(σ)`, every incentive-feasible allocation
has `q < q*`. -/
theorem lt_qstar_of_lt_betaBar {β σ q y : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ)
    (hβ : β < betaBar P σ) (hx : (q, y) ∈ APR P (rate β) σ) : q < P.qstar := by
  have hnot : ¬ P.c P.qstar ≤ σ / (rate β + σ) * P.u P.qstar := by
    rw [eq_2_25_iff_betaBar P h0 h1 hσ]
    exact not_le.mpr hβ
  obtain ⟨hq, hc, hk⟩ := (mem_APR P).mp hx
  by_contra hge
  push Not at hge
  have hqpos : 0 < q := P.qstar_pos.trans_le hge
  have hmono : P.c P.qstar / P.u P.qstar ≤ P.c q / P.u q :=
    P.c_div_u_strictMonoOn.monotoneOn (Set.mem_Ioi.mpr P.qstar_pos) (Set.mem_Ioi.mpr hqpos) hge
  have h2 : P.c q / P.u q ≤ σ / (rate β + σ) := (P.c_le_mul_u_iff hqpos).mp (hc.trans hk)
  exact hnot ((P.c_le_mul_u_iff P.qstar_pos).mpr (hmono.trans h2))

/-- Nosal and Rocheteau (2011), p. 36, eqs. (2.26)–(2.28): the constraint set of the buyer's
take-it-or-leave-it offer given `W = βV^b`: `q ≥ 0`, `−c(q) + y ≥ 0`, `−y + W ≥ 0`. -/
def tioliSet (W : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ P.c x.1 ≤ x.2 ∧ x.2 ≤ W}

/-- Nosal and Rocheteau (2011), p. 36: the solution of (2.26)–(2.28): `(q*, c(q*))` if
`c(q*) ≤ βV^b`, otherwise `(c⁻¹(βV^b), βV^b)`. -/
noncomputable def tioliSol (W : ℝ) : ℝ × ℝ :=
  if P.c P.qstar ≤ W then (P.qstar, P.c P.qstar) else (P.cinv W, W)

/-- Nosal and Rocheteau (2011), p. 36: the unconstrained case of `tioliSol`. -/
theorem tioliSol_of_le {W : ℝ} (h : P.c P.qstar ≤ W) : tioliSol P W = (P.qstar, P.c P.qstar) := by
  simp only [tioliSol, h, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 36: the constrained case of `tioliSol`. -/
theorem tioliSol_of_lt {W : ℝ} (h : W < P.c P.qstar) : tioliSol P W = (P.cinv W, W) := by
  simp only [tioliSol, not_le.mpr h, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 36: with `W < 0` the constraint set (2.27)–(2.28) is empty
(the seller would need `y ≥ c(q) ≥ 0`). -/
theorem tioliSet_eq_empty {W : ℝ} (hW : W < 0) : tioliSet P W = ∅ := by
  ext x
  simp only [tioliSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hq, hc, hy⟩
  linarith [P.c_nonneg hq]

/-- Nosal and Rocheteau (2011), p. 36, eqs. (2.26)–(2.28): for `W = βV^b ≥ 0`, `tioliSol W` is
feasible, gives the buyer at least the surplus of every feasible offer, and is the only feasible
offer doing so. -/
theorem tioli_solution {W : ℝ} (hW : 0 ≤ W) :
    tioliSol P W ∈ tioliSet P W ∧ ∀ x ∈ tioliSet P W,
      P.u x.1 - x.2 ≤ P.u (tioliSol P W).1 - (tioliSol P W).2 ∧
        (P.u x.1 - x.2 = P.u (tioliSol P W).1 - (tioliSol P W).2 → x = tioliSol P W) := by
  by_cases hW' : P.c P.qstar ≤ W
  · rw [tioliSol_of_le P hW']
    refine ⟨⟨P.qstar_pos.le, le_rfl, hW'⟩, fun x hx => ?_⟩
    obtain ⟨hq, hc, _⟩ := hx
    refine ⟨tioli_le P hq hc, fun heq => ?_⟩
    obtain ⟨e1, e2⟩ := (tioli_eq_iff P hq hc).mp heq
    exact Prod.ext e1 e2
  · have hlt : W < P.c P.qstar := lt_of_not_ge hW'
    rw [tioliSol_of_lt P hlt]
    have hq₀ : 0 ≤ P.cinv W := P.cinv_nonneg W
    have hcq₀ : P.c (P.cinv W) = W := P.c_cinv hW
    have hq₀s : P.cinv W < P.qstar := (P.cinv_lt_iff hW P.qstar_pos.le).mpr hlt
    refine ⟨⟨hq₀, hcq₀.le, le_rfl⟩, fun x hx => ?_⟩
    obtain ⟨hq, hc, hy⟩ := hx
    have hqq₀ : x.1 ≤ P.cinv W := by
      by_contra h
      push Not at h
      have := P.c_strictMonoOn (Set.mem_Ici.mpr hq₀) (Set.mem_Ici.mpr hq) h
      linarith
    have hmem₁ : x.1 ∈ Set.Icc 0 P.qstar := ⟨hq, hqq₀.trans hq₀s.le⟩
    have hmem₀ : P.cinv W ∈ Set.Icc 0 P.qstar := ⟨hq₀, hq₀s.le⟩
    have hS : P.surplus x.1 ≤ P.surplus (P.cinv W) :=
      P.surplus_strictMonoOn.monotoneOn hmem₁ hmem₀ hqq₀
    unfold DMPrefs.surplus at hS
    refine ⟨by simp only; linarith, fun heq => ?_⟩
    simp only at heq
    have hy' : x.2 = P.c x.1 := by linarith
    have hSeq : P.surplus x.1 = P.surplus (P.cinv W) := by
      unfold DMPrefs.surplus
      linarith
    have hqe : x.1 = P.cinv W := P.surplus_strictMonoOn.injOn hmem₁ hmem₀ hSeq
    exact Prod.ext hqe (by rw [hy', hqe, hcq₀])

/-- Nosal and Rocheteau (2011), p. 36, eqs. (2.26)–(2.28): for `W = βV^b ≥ 0` a feasible offer
solves the buyer's problem iff it is `tioliSol W`. -/
theorem tioli_isMaxOn_iff {W : ℝ} (hW : 0 ≤ W) {x : ℝ × ℝ} (hx : x ∈ tioliSet P W) :
    IsMaxOn (fun z : ℝ × ℝ => P.u z.1 - z.2) (tioliSet P W) x ↔ x = tioliSol P W := by
  obtain ⟨hmem, hsol⟩ := tioli_solution P hW
  constructor
  · intro h
    have h1 := isMaxOn_iff.mp h _ hmem
    exact (hsol x hx).2 (le_antisymm (hsol x hx).1 h1)
  · rintro rfl
    exact isMaxOn_iff.mpr fun z hz => (hsol z hz).1

/-- Nosal and Rocheteau (2011), p. 36: in the take-it-or-leave-it solution the seller gets no
surplus, `y = c(q)`. -/
theorem tioliSol_snd {W : ℝ} (hW : 0 ≤ W) : (tioliSol P W).2 = P.c (tioliSol P W).1 := by
  by_cases h : P.c P.qstar ≤ W
  · rw [tioliSol_of_le P h]
  · rw [tioliSol_of_lt P (lt_of_not_ge h)]
    exact (P.c_cinv hW).symm

/-- Nosal and Rocheteau (2011), p. 36: the take-it-or-leave-it offer trades `q*` iff
`c(q*) ≤ βV^b`. -/
theorem tioliSol_fst_eq_qstar_iff {W : ℝ} (hW : 0 ≤ W) :
    (tioliSol P W).1 = P.qstar ↔ P.c P.qstar ≤ W := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rw [tioliSol_of_lt P hlt] at h
    exact ((P.cinv_lt_iff hW P.qstar_pos.le).mpr hlt).ne h
  · intro h
    rw [tioliSol_of_le P h]

/-- Nosal and Rocheteau (2011), p. 36: a stationary equilibrium of the take-it-or-leave-it game
under public record keeping: `V^b ≥ 0` and `V^b` is the stationary buyer value (2.1) of the
offer `tioliSol (βV^b)`. -/
def IsTioliEq (β σ Vb : ℝ) : Prop :=
  0 ≤ Vb ∧ Vb = buyerValue P β σ (tioliSol P (β * Vb)).1 (tioliSol P (β * Vb)).2

/-- Nosal and Rocheteau (2011), p. 36: in every take-it-or-leave-it equilibrium the seller's
value is `V^s = 0`. -/
theorem isTioliEq_sellerValue {β σ Vb : ℝ} (h0 : 0 < β) (h : IsTioliEq P β σ Vb) :
    sellerValue P β σ (tioliSol P (β * Vb)).1 (tioliSol P (β * Vb)).2 = 0 := by
  unfold sellerValue
  rw [tioliSol_snd P (mul_nonneg h0.le h.1)]
  simp

/-- Nosal and Rocheteau (2011), p. 36: in every take-it-or-leave-it equilibrium
`V^b = σ(u(q) − c(q))/(1 − β)`. -/
theorem isTioliEq_buyerValue {β σ Vb : ℝ} (h0 : 0 < β) (h : IsTioliEq P β σ Vb) :
    Vb = σ * P.surplus (tioliSol P (β * Vb)).1 / (1 - β) := by
  have e := h.2
  unfold buyerValue at e
  rw [tioliSol_snd P (mul_nonneg h0.le h.1)] at e
  exact e

/-- Nosal and Rocheteau (2011), p. 36: the identity behind the take-it-or-leave-it fixed point:
`β · σ(u(q) − c(q))/(1 − β) = c(q)` iff `c(q) = σu(q)/(r + σ)`. -/
theorem key_eq {β σ q : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    β * (σ * (P.u q - P.c q) / (1 - β)) = P.c q ↔ P.c q = σ / (rate β + σ) * P.u q := by
  have hD : (1 : ℝ) - β ≠ 0 := by linarith
  have hd : 0 < 1 - β + β * σ := by nlinarith
  rw [sigma_div_eq_beta h0 h1 hσ, div_mul_eq_mul_div, eq_div_iff hd.ne', mul_div_assoc',
    div_eq_iff hD]
  constructor <;> intro h <;> linear_combination -h

/-- Nosal and Rocheteau (2011), p. 36: the condition `c(q*) ≤ σ(u(q*) − c(q*))/r` of the book
is equivalent to (2.25). -/
theorem tioli_condition_iff_2_25 {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    P.c P.qstar ≤ σ * (P.u P.qstar - P.c P.qstar) / rate β ↔
      P.c P.qstar ≤ σ / (rate β + σ) * P.u P.qstar := by
  rw [← le_beta_value_iff h0 h1 hσ]
  have hr := beta_div_one_sub h0 h1
  have e : β * (σ * (P.u P.qstar - P.c P.qstar) / (1 - β)) =
      σ * (P.u P.qstar - P.c P.qstar) / rate β := by
    calc β * (σ * (P.u P.qstar - P.c P.qstar) / (1 - β))
        = σ * (P.u P.qstar - P.c P.qstar) * (β / (1 - β)) := by ring
      _ = σ * (P.u P.qstar - P.c P.qstar) / rate β := by rw [hr]; ring
  rw [e]

/-- Nosal and Rocheteau (2011), p. 36: the buyer's value in the efficient credit equilibrium,
`σ(u(q*) − c(q*))/(1 − β)`. -/
noncomputable def VbStar (β σ : ℝ) : ℝ := buyerValue P β σ P.qstar (P.c P.qstar)

/-- Nosal and Rocheteau (2011), p. 38: the buyer's value in the inefficient credit equilibrium,
`σ(u(q_e) − c(q_e))/(1 − β)` with `q_e = q̂(σ/(r + σ))`. -/
noncomputable def VbE (β σ : ℝ) : ℝ :=
  buyerValue P β σ (P.qhat (σ / (rate β + σ))) (P.c (P.qhat (σ / (rate β + σ))))

/-- Nosal and Rocheteau (2011), p. 36: if (2.25) holds, `V^b = σ(u(q*) − c(q*))/(1 − β)` is an
equilibrium and the buyer offers `(q*, c(q*))`. -/
theorem isTioliEq_VbStar {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ)
    (heff : P.c P.qstar ≤ σ / (rate β + σ) * P.u P.qstar) :
    IsTioliEq P β σ (VbStar P β σ) ∧
      tioliSol P (β * VbStar P β σ) = (P.qstar, P.c P.qstar) := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  have hc : P.c P.qstar ≤ β * VbStar P β σ := by
    unfold VbStar buyerValue
    exact (le_beta_value_iff h0 h1 hσ).mpr heff
  have hsol := tioliSol_of_le P hc
  refine ⟨⟨?_, ?_⟩, hsol⟩
  · unfold VbStar buyerValue
    exact div_nonneg (mul_nonneg hσ.le (by linarith)) (by linarith)
  · rw [hsol]
    rfl

/-- Nosal and Rocheteau (2011), pp. 36–38: if (2.25) fails, `V^b = σ(u(q_e) − c(q_e))/(1 − β)`
is an equilibrium and the buyer offers `(q_e, c(q_e))`, `q_e = q̂(σ/(r + σ)) < q*`. -/
theorem isTioliEq_VbE {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ)
    (hineff : σ / (rate β + σ) * P.u P.qstar < P.c P.qstar) :
    IsTioliEq P β σ (VbE P β σ) ∧
      tioliSol P (β * VbE P β σ) =
        (P.qhat (σ / (rate β + σ)), P.c (P.qhat (σ / (rate β + σ)))) ∧
      P.qhat (σ / (rate β + σ)) < P.qstar := by
  have hr := rate_pos h0 h1
  have hk0 := sigma_div_pos hr.le hσ
  have hk1 := sigma_div_lt_one hr hσ
  have hroot := P.exists_root_of_le_one hk0 hk1.le
  obtain ⟨hpos, hspec⟩ := P.qhat_spec hroot
  have hlt : P.qhat (σ / (rate β + σ)) < P.qstar := by
    by_contra hge
    push Not at hge
    exact absurd ((P.qstar_le_qhat_iff hroot).mp hge) (not_le.mpr hineff)
  have hW : β * VbE P β σ = P.c (P.qhat (σ / (rate β + σ))) := by
    unfold VbE buyerValue
    exact (key_eq P h0 h1 hσ).mpr hspec
  have hclt : P.c (P.qhat (σ / (rate β + σ))) < P.c P.qstar :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hpos.le) (Set.mem_Ici.mpr P.qstar_pos.le) hlt
  have hsol : tioliSol P (β * VbE P β σ) =
      (P.qhat (σ / (rate β + σ)), P.c (P.qhat (σ / (rate β + σ)))) := by
    rw [hW, tioliSol_of_lt P hclt, P.cinv_c hpos.le]
  refine ⟨⟨?_, ?_⟩, hsol, hlt⟩
  · unfold VbE buyerValue
    have hu := P.u_pos hpos
    have : P.c (P.qhat (σ / (rate β + σ))) ≤ P.u (P.qhat (σ / (rate β + σ))) := by
      rw [hspec]; nlinarith
    exact div_nonneg (mul_nonneg hσ.le (by linarith)) (by linarith)
  · rw [hsol]
    rfl

/-- Nosal and Rocheteau (2011), p. 38: autarky `V^b = 0` (offer `(0, 0)`) is always an
equilibrium of the take-it-or-leave-it game. -/
theorem autarky_isTioliEq (β σ : ℝ) : IsTioliEq P β σ 0 ∧ tioliSol P (β * 0) = (0, 0) := by
  have hsol : tioliSol P (β * 0) = (0, 0) := by
    rw [mul_zero, tioliSol_of_lt P (P.c_pos P.qstar_pos), P.cinv_zero]
  refine ⟨⟨le_rfl, ?_⟩, hsol⟩
  rw [hsol]
  unfold buyerValue
  simp [P.u_zero]

/-- Nosal and Rocheteau (2011), pp. 36–38: the take-it-or-leave-it equilibria are exactly
autarky `V^b = 0` and one credit equilibrium: `V^b = σ(u(q*) − c(q*))/(1 − β)` if (2.25) holds,
`V^b = σ(u(q_e) − c(q_e))/(1 − β)` with `q_e = q̂(σ/(r + σ))` otherwise. -/
theorem isTioliEq_iff {β σ Vb : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    IsTioliEq P β σ Vb ↔ Vb = 0 ∨
      (P.c P.qstar ≤ σ / (rate β + σ) * P.u P.qstar ∧ Vb = VbStar P β σ) ∨
      (σ / (rate β + σ) * P.u P.qstar < P.c P.qstar ∧ Vb = VbE P β σ) := by
  constructor
  · rintro ⟨hV, hfix⟩
    have hW : 0 ≤ β * Vb := mul_nonneg h0.le hV
    by_cases hc : P.c P.qstar ≤ β * Vb
    · rw [tioliSol_of_le P hc] at hfix
      simp only at hfix
      refine Or.inr (Or.inl ⟨?_, hfix⟩)
      have hc' := hc
      rw [hfix] at hc'
      unfold buyerValue at hc'
      exact (le_beta_value_iff h0 h1 hσ).mp hc'
    · push Not at hc
      rw [tioliSol_of_lt P hc] at hfix
      simp only at hfix
      have hcq : P.c (P.cinv (β * Vb)) = β * Vb := P.c_cinv hW
      have hqs : P.cinv (β * Vb) < P.qstar := (P.cinv_lt_iff hW P.qstar_pos.le).mpr hc
      set q := P.cinv (β * Vb) with hqdef
      have hfix' : Vb = buyerValue P β σ q (P.c q) := by rw [hcq]; exact hfix
      have hroot : P.c q = σ / (rate β + σ) * P.u q := by
        have e : β * buyerValue P β σ q (P.c q) = P.c q := by rw [← hfix', hcq]
        unfold buyerValue at e
        exact (key_eq P h0 h1 hσ).mp e
      rcases (P.cinv_nonneg (β * Vb)).lt_or_eq with hpos | hzero
      · have hqhat : q = P.qhat (σ / (rate β + σ)) := P.eq_qhat hpos hroot
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · by_contra hle
          push Not at hle
          have hr := rate_pos h0 h1
          have hroot' := P.exists_root_of_le_one (sigma_div_pos hr.le hσ)
            (sigma_div_lt_one hr hσ).le
          have := (P.qstar_le_qhat_iff hroot').mpr hle
          rw [← hqhat] at this
          linarith
        · rw [hfix', hqhat]
          rfl
      · left
        have hq0 : q = 0 := hzero.symm
        rw [hfix', hq0, P.c_zero]
        unfold buyerValue
        simp [P.u_zero]
  · rintro (rfl | ⟨heff, rfl⟩ | ⟨hineff, rfl⟩)
    · exact (autarky_isTioliEq P β σ).1
    · exact (isTioliEq_VbStar P h0 h1 hσ heff).1
    · exact (isTioliEq_VbE P h0 h1 hσ hineff).1

/-- Nosal and Rocheteau (2011), p. 36: there is at most one credit (non-autarky)
take-it-or-leave-it equilibrium. -/
theorem credit_eq_unique {β σ V₁ V₂ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ)
    (e₁ : IsTioliEq P β σ V₁) (e₂ : IsTioliEq P β σ V₂) (n₁ : V₁ ≠ 0) (n₂ : V₂ ≠ 0) :
    V₁ = V₂ := by
  rcases (isTioliEq_iff P h0 h1 hσ).mp e₁ with h | ⟨a, h⟩ | ⟨a, h⟩ <;>
    rcases (isTioliEq_iff P h0 h1 hσ).mp e₂ with g | ⟨b, g⟩ | ⟨b, g⟩
  all_goals first
    | exact absurd h n₁
    | exact absurd g n₂
    | (exfalso; linarith)
    | (rw [h, g])

/-- Nosal and Rocheteau (2011), p. 36: the take-it-or-leave-it game implements the efficient
allocation in some equilibrium iff `c(q*) ≤ σ(u(q*) − c(q*))/r`, i.e. iff (2.25). -/
theorem tioli_efficient_iff {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    (∃ Vb, IsTioliEq P β σ Vb ∧ (tioliSol P (β * Vb)).1 = P.qstar) ↔
      P.c P.qstar ≤ σ * (P.u P.qstar - P.c P.qstar) / rate β := by
  rw [tioli_condition_iff_2_25 P h0 h1 hσ]
  constructor
  · rintro ⟨Vb, ⟨hV, hfix⟩, hq⟩
    have hW : 0 ≤ β * Vb := mul_nonneg h0.le hV
    have hc := (tioliSol_fst_eq_qstar_iff P hW).mp hq
    rw [tioliSol_of_le P hc] at hfix
    simp only at hfix
    rw [hfix] at hc
    unfold buyerValue at hc
    exact (le_beta_value_iff h0 h1 hσ).mp hc
  · intro heff
    obtain ⟨he, hsol⟩ := isTioliEq_VbStar P h0 h1 hσ heff
    exact ⟨_, he, by rw [hsol]⟩

/-- Nosal and Rocheteau (2011), p. 38: the quantity traded in the credit equilibrium,
`min(q*, q̂(σ/(r + σ)))`. -/
noncomputable def qe (r σ : ℝ) : ℝ := min P.qstar (P.qhat (σ / (r + σ)))

/-- Nosal and Rocheteau (2011), p. 36: `q_e = q*` iff (2.25) (`r > 0`, `σ > 0`). -/
theorem qe_eq_qstar_iff {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    qe P r σ = P.qstar ↔ P.c P.qstar ≤ σ / (r + σ) * P.u P.qstar := by
  have hroot := P.exists_root_of_le_one (sigma_div_pos hr.le hσ) (sigma_div_lt_one hr hσ).le
  rw [← P.qstar_le_qhat_iff hroot]
  unfold qe
  exact min_eq_left_iff

/-- Nosal and Rocheteau (2011), p. 38: if (2.25) fails, `q_e = q̂(σ/(r + σ))`. -/
theorem qe_eq_qhat {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (hineff : σ / (r + σ) * P.u P.qstar < P.c P.qstar) :
    qe P r σ = P.qhat (σ / (r + σ)) := by
  have hroot := P.exists_root_of_le_one (sigma_div_pos hr.le hσ) (sigma_div_lt_one hr hσ).le
  have : ¬ P.qstar ≤ P.qhat (σ / (r + σ)) := by
    rw [P.qstar_le_qhat_iff hroot]
    exact not_le.mpr hineff
  unfold qe
  exact min_eq_right (le_of_not_ge this)

/-- Nosal and Rocheteau (2011), pp. 36–38: in every credit (non-autarky) take-it-or-leave-it
equilibrium the quantity traded is `q_e = min(q*, q̂(σ/(r + σ)))` and the payment is `c(q_e)`. -/
theorem isTioliEq_fst_eq_qe {β σ Vb : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ)
    (h : IsTioliEq P β σ Vb) (hne : Vb ≠ 0) :
    tioliSol P (β * Vb) = (qe P (rate β) σ, P.c (qe P (rate β) σ)) := by
  have hr := rate_pos h0 h1
  rcases (isTioliEq_iff P h0 h1 hσ).mp h with g | ⟨heff, g⟩ | ⟨hineff, g⟩
  · exact absurd g hne
  · rw [g, (isTioliEq_VbStar P h0 h1 hσ heff).2, (qe_eq_qstar_iff P hr hσ).mpr heff]
  · rw [g, (isTioliEq_VbE P h0 h1 hσ hineff).2.1, qe_eq_qhat P hr hσ hineff]

/-- Nosal and Rocheteau (2011), p. 38 ("the largest solution"): for `0 < k ≤ 1` the solutions
of `c(q) = k u(q)` in `ℝ₊` are exactly `0` and `q̂(k)`; `q̂(k)` is the largest. -/
theorem roots_eq {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    {q | 0 ≤ q ∧ P.c q = k * P.u q} = {0, P.qhat k} ∧
      IsGreatest {q | 0 ≤ q ∧ P.c q = k * P.u q} (P.qhat k) := by
  have hroot := P.exists_root_of_le_one hk hk1
  obtain ⟨hpos, hspec⟩ := P.qhat_spec hroot
  have hset : {q | 0 ≤ q ∧ P.c q = k * P.u q} = {0, P.qhat k} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hq, he⟩
      rcases hq.lt_or_eq with hq | hq
      · exact Or.inr (P.eq_qhat hq he)
      · exact Or.inl hq.symm
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, by rw [P.c_zero, P.u_zero, mul_zero]⟩
      · exact ⟨hpos.le, hspec⟩
  refine ⟨hset, ?_, ?_⟩
  · exact ⟨hpos.le, hspec⟩
  · intro q hq
    rw [hset] at hq
    rcases hq with rfl | hq
    · exact hpos.le
    · exact le_of_eq hq

/-- Nosal and Rocheteau (2011), p. 38: `q̂(σ/(r + σ))` is strictly increasing in `σ` (`r > 0`). -/
theorem qhat_strictMonoOn_sigma {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun σ => P.qhat (σ / (r + σ))) (Set.Ioi 0) := by
  intro σ₁ (h₁ : 0 < σ₁) σ₂ (h₂ : 0 < σ₂) hlt
  have hk := sigma_div_strictMonoOn hr (Set.mem_Ioi.mpr h₁) (Set.mem_Ioi.mpr h₂) hlt
  exact (P.qhat_strictMono (sigma_div_pos hr.le h₁) hk
    (P.exists_root_of_le_one (sigma_div_pos hr.le h₂) (sigma_div_lt_one hr h₂).le)).2

/-- Nosal and Rocheteau (2011), p. 38: `q̂(σ/(r + σ))` is strictly decreasing in `r ≥ 0`. -/
theorem qhat_strictAntiOn_r {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (fun r => P.qhat (σ / (r + σ))) (Set.Ici 0) := by
  intro r₁ (h₁ : 0 ≤ r₁) r₂ (h₂ : 0 ≤ r₂) hlt
  have hk := sigma_div_strictAntiOn hσ (Set.mem_Ici.mpr h₁) (Set.mem_Ici.mpr h₂) hlt
  have hk1 : σ / (r₁ + σ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  exact (P.qhat_strictMono (sigma_div_pos h₂ hσ) hk
    (P.exists_root_of_le_one (sigma_div_pos h₁ hσ) hk1)).2

/-- Nosal and Rocheteau (2011), p. 38: the equilibrium quantity `q_e` is nondecreasing in `σ`
(strictly increasing where (2.25) fails, by `qhat_strictMonoOn_sigma`). -/
theorem qe_monotoneOn_sigma {r : ℝ} (hr : 0 < r) :
    MonotoneOn (fun σ => qe P r σ) (Set.Ioi 0) := by
  intro σ₁ h₁ σ₂ h₂ hle
  exact min_le_min_left _ ((qhat_strictMonoOn_sigma P hr).monotoneOn h₁ h₂ hle)

/-- Nosal and Rocheteau (2011), p. 38: the equilibrium quantity `q_e` is nonincreasing in `r`
(strictly decreasing where (2.25) fails, by `qhat_strictAntiOn_r`). -/
theorem qe_antitoneOn_r {σ : ℝ} (hσ : 0 < σ) :
    AntitoneOn (fun r => qe P r σ) (Set.Ici 0) := by
  intro r₁ h₁ r₂ h₂ hle
  exact min_le_min_left _ ((qhat_strictAntiOn_r P hσ).antitoneOn h₁ h₂ hle)

/-- Nosal and Rocheteau (2011), p. 38: if agents expect no future credit (`V^b = V^s = 0`),
the only allocation satisfying (2.19) and (2.21) is autarky `(0, 0)`. -/
theorem autarky_only_allocation {β q y : ℝ} (hq : 0 ≤ q) :
    (sellerPartPR P β 0 q y ∧ buyerIC β 0 y) ↔ (q, y) = (0, 0) := by
  unfold sellerPartPR buyerIC
  simp only [mul_zero, add_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨hs, hb⟩
    have hc : P.c q ≤ 0 := by linarith
    have hq0 : q = 0 := by
      by_contra hne
      exact absurd hc (not_le.mpr (P.c_pos (lt_of_le_of_ne hq (Ne.symm hne))))
    subst hq0
    rw [P.c_zero] at hs
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    simp [P.c_zero]

/-- Nosal and Rocheteau (2011), p. 35 with `u = 2√q`, `c = q` (instance): `u(q*) = 2`. -/
theorem sqrtLinear_u_qstar : sqrtLinear.u sqrtLinear.qstar = 2 := by
  rw [sqrtLinear_qstar]
  change 2 * Real.sqrt 1 = 2
  rw [Real.sqrt_one, mul_one]

/-- Nosal and Rocheteau (2011), p. 35 with `u = 2√q`, `c = q` (instance): `c(q*) = 1`. -/
theorem sqrtLinear_c_qstar : sqrtLinear.c sqrtLinear.qstar = 1 := by
  rw [sqrtLinear_qstar]
  rfl

/-- Nosal and Rocheteau (2011), p. 35 with `u = 2√q`, `c = q` (instance): `β̄(σ) = 1/(1 + σ)`. -/
theorem sqrtLinear_betaBar (σ : ℝ) : betaBar sqrtLinear σ = 1 / (1 + σ) := by
  unfold betaBar
  rw [sqrtLinear_u_qstar, sqrtLinear_c_qstar]
  ring

/-- Nosal and Rocheteau (2011), p. 38 with `u = 2√q`, `c = q` (instance): `q̂(k) = 4k²`. -/
theorem sqrtLinear_qhat {k : ℝ} (hk : 0 < k) : sqrtLinear.qhat k = 4 * k ^ 2 := by
  refine (sqrtLinear.eq_qhat (by positivity) ?_).symm
  change 4 * k ^ 2 = k * (2 * Real.sqrt (4 * k ^ 2))
  rw [show 4 * k ^ 2 = (2 * k) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

/-- Nosal and Rocheteau (2011), p. 15: `r = 2` for `β = 1/3`. -/
theorem rate_one_third : rate (1 / 3) = 2 := by
  unfold rate
  norm_num

/-- Nosal and Rocheteau (2011), p. 15: `r = 1/9` for `β = 9/10`. -/
theorem rate_nine_tenths : rate (9 / 10) = 1 / 9 := by
  unfold rate
  norm_num

/-- Nosal and Rocheteau (2011), pp. 36–38 with `u = 2√q`, `c = q`, `σ = 1` (instance): for
`β = 1/3 < β̄(1) = 1/2`, (2.25) fails and the credit equilibrium trades `q_e = 4/9 < q* = 1`. -/
theorem sqrtLinear_inefficient :
    1 / (rate (1 / 3) + 1) * sqrtLinear.u sqrtLinear.qstar < sqrtLinear.c sqrtLinear.qstar ∧
      qe sqrtLinear (rate (1 / 3)) 1 = 4 / 9 := by
  have hr := rate_pos (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  have hineff : 1 / (rate (1 / 3) + 1) * sqrtLinear.u sqrtLinear.qstar <
      sqrtLinear.c sqrtLinear.qstar := by
    rw [sqrtLinear_u_qstar, sqrtLinear_c_qstar, rate_one_third]
    norm_num
  refine ⟨hineff, ?_⟩
  rw [qe_eq_qhat sqrtLinear hr one_pos hineff, rate_one_third,
    sqrtLinear_qhat (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 36 with `u = 2√q`, `c = q`, `σ = 1` (instance): for
`β = 9/10 ≥ β̄(1) = 1/2`, (2.25) holds and the credit equilibrium is efficient. -/
theorem sqrtLinear_efficient :
    sqrtLinear.c sqrtLinear.qstar ≤ 1 / (rate (9 / 10) + 1) * sqrtLinear.u sqrtLinear.qstar ∧
      qe sqrtLinear (rate (9 / 10)) 1 = sqrtLinear.qstar := by
  have hr := rate_pos (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num)
  have heff : sqrtLinear.c sqrtLinear.qstar ≤
      1 / (rate (9 / 10) + 1) * sqrtLinear.u sqrtLinear.qstar := by
    rw [sqrtLinear_u_qstar, sqrtLinear_c_qstar, rate_nine_tenths]
    norm_num
  exact ⟨heff, (qe_eq_qstar_iff sqrtLinear hr one_pos).mpr heff⟩

end NosalRocheteau.PureCredit.PublicRecord
