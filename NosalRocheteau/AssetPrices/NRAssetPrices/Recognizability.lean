/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRAssetPrices.ProportionalSurplus

/-!
# Endogenous recognizability, information and liquidity

Nosal and Rocheteau (2011), Chapter 11, Section 11.5 "Endogenous Recognizability, Information,
and Liquidity", pp. 305–313, eqs. (11.37)–(11.51).

A seller can pay `ψ > 0` to recognise genuine claims on the real asset; `ν` is the fraction of
informed sellers. Buyers bargain proportionally (share `θ ∈ (0, 1)`), `ω(q) = θc(q) + (1 − θ)u(q)`,
`S(Ω) = u(q(Ω)) − c(q(Ω))` (`ProportionalSurplus`).

**Equilibrium (pp. 306–308).** The CM problem (11.9) with the DM value (11.39) reduces to (11.40)
(`cm_objective_eq`). Its first-order conditions (11.41)–(11.42) are necessary and sufficient
(`isMaxOn_iff_foc`, wherever the buyer holds money or `ν = 1`); a solution exists only if
`p ≥ p*` (`pstar_le_of_isMaxOn`). The seller's choice (11.43) gives (11.44)
(`seller_choice_iff`). A stationary symmetric equilibrium is `IsEquilibrium` ((11.37) with
`a = A`, (11.38), buyer optimality, (11.44)).

**Recognizable assets, `ν = 1` (pp. 308–309).** `q₁` solves (11.45) (`liq_qProp`),
`p₁ = (1 + i)κ/(r − i)` (`p1_identity`), `z₁ = ω(q₁) − (p₁ + κ)A` (11.46). `z₁` is strictly
decreasing in `i` (`z1_strictAntiOn`), tends to `ω(q*) − (p* + κ)A` as `i → 0`
(`tendsto_z1_zero`) and to `−∞` as `i → r` (`tendsto_z1_r`); if `(p* + κ)A < ω(q*)` there is
`ī ∈ (0, r)` with `z₁ > 0` iff `i < ī` (`exists_ibar`, intermediate value theorem). The monetary
equilibrium with `ν = 1` exists iff `ψ ≤ ψ₁` (11.47) (`isEquilibrium_one_iff`), and is the only
`ν = 1` equilibrium with valued money (`isEquilibrium_one_unique`); `ψ₁ > 0` (`psi1_pos`). For
`i ≥ ī` it is nonmonetary, priced by (11.42) at equality with `ω(q) = (p + κ)A`
(`isEquilibrium_one_nonmonetary_iff`, `not_isEquilibrium_one_monetary`), and if
`(p* + κ)A ≥ ω(q*)` money is never valued and `q = q*` (`z1_neg_of_le`,
`isEquilibrium_one_satiated_iff`). The book's implicit hypothesis: money is valued under (4.43)
for every `i < r`, `σθ − r(1 − θ) ≥ 0` (`wedge_pos`).

**Unrecognizable assets, `ν = 0` (pp. 309–310).** `q₀ᵘ` solves (11.48), `p₀ = p*`, `z₀ = ω(q₀ᵘ)`;
the equilibrium exists iff `ψ ≥ ψ₀` (11.49) (`isEquilibrium_zero_iff`) and is the only `ν = 0`
equilibrium with valued money (`isEquilibrium_zero_unique`). As `i → 0`, `q₀ᵘ, q₀ → q*` and
`ψ₀ → 0` (`tendsto_q0u`, `tendsto_q0`, `tendsto_psi0`): the Friedman rule.

**Multiplicity (pp. 310–312).** If the `ν = 1` monetary equilibrium exists, (11.50) and (11.51)
hold (`ineq_1150`, `ineq_1151`), so `ψ₀ < ψ₁` (`psi0_lt_psi1`) and for `ψ ∈ [ψ₀, ψ₁]` both
equilibria exist (`multiple_equilibria`). The two special cases: `i → 0` with
`(p* + κ)A < ω(q*)` (`tendsto_psi1`, `special_case_one`) and `(p* + κ)A ≥ ω(q*)`
(`special_case_two`).

**Corrections (p. 311).** The deviant uninformed seller's quantity in the first special case is
`q₁ᵘ = ω⁻¹(z₁) → ω⁻¹[ω(q*) − (p* + κ)A]`, not the printed `ω⁻¹[(p* + κ)A]`
(`tendsto_qu1`, `printed_qu1_limit_wrong`). "`q₀ᵘ = ω⁻¹(z₀) = q*`" and "`ψ₀ = 0`" hold only in
the limit `i → 0`: for every `i > 0`, `q₀ᵘ < q*` and `ψ₀ > 0` (`q0u_lt_qstar`, `psi0_pos`).
-/

namespace NosalRocheteau.AssetPrices.Recognizability

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Proportional
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PhaseLine NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.AssetPrices.ProportionalSurplus

/-! ### The buyer's problem (11.39)–(11.42) -/

/-- Nosal and Rocheteau (2011), Ch 11, (11.39), p. 307: the buyer's DM value with portfolio
`(a, z)`, `σνθ[u(q) − c(q)] + σ(1 − ν)θ[u(qᵘ) − c(qᵘ)] + z + a(p + κ) + W^b(0, 0)`. -/
noncomputable def Vb (P : DMPrefs) (θ σ κ p ν W0 a z : ℝ) : ℝ :=
  σ * ν * θ * P.surplus (qP P θ (z + (p + κ) * a)) + σ * (1 - ν) * θ * P.surplus (qP P θ z) +
    z + a * (p + κ) + W0

/-- Nosal and Rocheteau (2011), Ch 11, (11.9), (11.39)–(11.40), p. 307: with `β = 1/(1 + r)` and
`γ = β(1 + i)`, the CM portfolio objective `−pa − γz + βV^b(a, z)` is `β[Ψ(a, z) + W^b(0, 0)]`,
`Ψ` the objective of (11.40). -/
theorem cm_objective_eq (P : DMPrefs) {θ σ i r κ p ν W0 : ℝ} (hr : 0 < r) (a z : ℝ) :
    -p * a - (1 / (1 + r) * (1 + i)) * z + 1 / (1 + r) * Vb P θ σ κ p ν W0 a z =
      1 / (1 + r) * (Psi P θ σ i r κ p ν a z + W0) := by
  have h1 : (1 + r) ≠ 0 := by linarith
  simp only [Vb, Psi, S]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 11, (11.39), p. 307: "`u(q) − ω(q) = θ[u(q) − c(q)]`", the
buyer's share of the match surplus (Ch 4 core `u_sub_zP`). -/
theorem u_sub_omega (P : DMPrefs) (θ q : ℝ) : P.u q - zP P θ q = θ * P.surplus q :=
  u_sub_zP θ q

/-- Nosal and Rocheteau (2011), Ch 11, (11.41), p. 307: the first-order condition for real
balances, `−i/(σθ) + ν S'(q) + (1 − ν) S'(qᵘ) ≤ 0`, with equality if `z > 0`. -/
def Foc1141 (P : DMPrefs) (θ σ i ν q qu z : ℝ) : Prop :=
  -(i / (σ * θ)) + ν * liq P θ q + (1 - ν) * liq P θ qu ≤ 0 ∧
    (0 < z → -(i / (σ * θ)) + ν * liq P θ q + (1 - ν) * liq P θ qu = 0)

/-- Nosal and Rocheteau (2011), Ch 11, (11.42), p. 307: the first-order condition for the real
asset, `−r(p − p*)/(σθ(p + κ)) + ν S'(q) ≤ 0`, with equality if `a > 0`. -/
def Foc1142 (P : DMPrefs) (θ σ r κ p ν q a : ℝ) : Prop :=
  -(r * (p - κ / r) / (σ * θ * (p + κ))) + ν * liq P θ q ≤ 0 ∧
    (0 < a → -(r * (p - κ / r) / (σ * θ * (p + κ))) + ν * liq P θ q = 0)

/-- Nosal and Rocheteau (2011), Ch 11, pp. 307–308: rescaling a Kuhn–Tucker condition by a
positive factor. -/
theorem kkt_scale_iff {k L : ℝ} (hk : 0 < k) (c : Prop) :
    (L ≤ 0 ∧ (c → L = 0)) ↔ (k * L ≤ 0 ∧ (c → k * L = 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hk.le h1, fun hc => by rw [h2 hc, mul_zero]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, fun hc => (mul_eq_zero.mp (h2 hc)).resolve_left hk.ne'⟩

/-- Nosal and Rocheteau (2011), Ch 11, pp. 307–308 ("condition (11.41) is satisfied with an
equality if `z > 0`"): a maximiser `x ≥ 0` of `g` on `[0, ∞)` with derivative `G` has `G ≤ 0`,
and `G = 0` if `x > 0`. -/
theorem kkt_of_isMaxOn {g : ℝ → ℝ} {x G : ℝ} (hx : 0 ≤ x) (hmax : IsMaxOn g (Set.Ici 0) x)
    (hd : HasDerivAt g G x) : G ≤ 0 ∧ (0 < x → G = 0) := by
  have hpos : 0 < x → G = 0 := fun h => (hmax.isLocalMax (Ici_mem_nhds h)).hasDerivAt_eq_zero hd
  refine ⟨?_, hpos⟩
  rcases hx.lt_or_eq with h | h
  · rw [hpos h]
  · subst h
    have hred : reduced 0 1 g = g := by
      funext y
      simp only [reduced, zero_mul, neg_zero, one_mul, zero_add]
    have := mul_rightDeriv_le_of_isMaxOn le_rfl (hred ▸ hmax) hd.hasDerivWithinAt
    linarith

namespace EqmDef

variable (P : DMPrefs) (θ σ i r κ A ψ q qu z p ν : ℝ)

/-- Nosal and Rocheteau (2011), Ch 11, p. 308: a stationary symmetric equilibrium
`(q, qᵘ, z, p, ν)`: (11.37) with `a = A`, (11.38), the buyer's portfolio `(A, z)` solves (11.40)
(equivalently (11.41)–(11.42), `isMaxOn_iff_foc`), and the measure of informed sellers satisfies
(11.44). -/
structure IsEquilibrium : Prop where
  nu_mem : ν ∈ Set.Icc (0 : ℝ) 1
  z_nonneg : 0 ≤ z
  eq_1137 : q = qP P θ (z + (p + κ) * A)
  eq_1138 : qu = qP P θ z
  buyer : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) (A, z)
  seller_informed : 0 < ν → σ * (1 - θ) * P.surplus qu ≤ -ψ + σ * (1 - θ) * P.surplus q
  seller_uninformed : ν < 1 → -ψ + σ * (1 - θ) * P.surplus q ≤ σ * (1 - θ) * P.surplus qu

end EqmDef

open EqmDef

variable {P : DMPrefs} {θ : ℝ}

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S(Ω) ≥ 0`. -/
theorem S_nonneg (θ Ω : ℝ) : 0 ≤ S P θ Ω := by
  have hm := qP_mem (P := P) θ Ω
  have := P.surplus_strictMonoOn.monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ hm hm.1
  rw [P.surplus_zero] at this
  exact this

/-- Nosal and Rocheteau (2011), Ch 11, p. 307 (as p. 288 for (11.5)): the buyer's problem (11.40)
has a solution only if `r(p − p*) ≥ 0` (else holding more of the asset is profitable without
bound). -/
theorem pstar_le_of_isMaxOn (h0 : 0 ≤ θ) {σ i r κ p ν a z : ℝ} (hσ : 0 ≤ σ)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hz : 0 ≤ z)
    (hmax : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    0 ≤ r * (p - κ / r) := by
  by_contra hneg
  push Not at hneg
  set K := r * (p - κ / r)
  set V := Psi P θ σ i r κ p ν a z
  have hK : 0 < -K := by linarith
  set a' := (|V| + |i * z| + 1) / (-K) with ha'_def
  have ha' : 0 ≤ a' := div_nonneg (by positivity) hK.le
  have hprod : a' * (-K) = |V| + |i * z| + 1 := div_mul_cancel₀ _ hK.ne'
  have h2 := isMaxOn_iff.mp hmax (a', z) ⟨Set.mem_Ici.mpr ha', Set.mem_Ici.mpr hz⟩
  have e1 := mul_nonneg (mul_nonneg (mul_nonneg hσ hν0) h0)
    (S_nonneg (P := P) θ (z + (p + κ) * a'))
  have e2 := mul_nonneg (mul_nonneg (mul_nonneg hσ (by linarith : (0 : ℝ) ≤ 1 - ν)) h0)
    (S_nonneg (P := P) θ z)
  have h3 : -i * z - a' * K ≤ Psi P θ σ i r κ p ν a' z := by
    simp only [Psi]
    linarith
  have h4 := le_abs_self V
  have h5 := le_abs_self (i * z)
  have h2' : Psi P θ σ i r κ p ν a' z ≤ V := h2
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, (11.43)–(11.44), p. 308: a fraction `ν ∈ [0, 1]` of
informed sellers is optimal for the sellers (the payoff `ν(−ψ + X) + (1 − ν)Y` of informed
`X = σ(1 − θ)[u(q) − c(q)]` and uninformed `Y = σ(1 − θ)[u(qᵘ) − c(qᵘ)]` sellers is maximal
over `[0, 1]`) iff (11.44): `ν = 1` if `−ψ + X > Y`, `ν = 0` if `<`, any `ν` if `=`. -/
theorem seller_choice_iff {ψ X Y ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    IsMaxOn (fun v => v * (-ψ + X) + (1 - v) * Y) (Set.Icc 0 1) ν ↔
      (0 < ν → Y ≤ -ψ + X) ∧ (ν < 1 → -ψ + X ≤ Y) := by
  obtain ⟨hν0, hν1⟩ := hν
  constructor
  · intro hmax
    have h0 := isMaxOn_iff.mp hmax 0 ⟨le_rfl, zero_le_one⟩
    have h1 := isMaxOn_iff.mp hmax 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hc
      push Not at hc
      nlinarith
    · by_contra hc
      push Not at hc
      nlinarith
  · rintro ⟨hA, hB⟩
    refine isMaxOn_iff.mpr fun v hv => ?_
    obtain ⟨hv0, hv1⟩ := hv
    rcases lt_trichotomy (-ψ + X) Y with h | h | h
    · have hν : ν = 0 := by
        by_contra hne
        have := hA (lt_of_le_of_ne hν0 (Ne.symm hne))
        linarith
      subst hν
      nlinarith
    · rw [h]
      ring_nf
      exact le_refl _
    · have hν : ν = 1 := by
        by_contra hne
        have := hB (lt_of_le_of_ne hν1 hne)
        linarith
      subst hν
      nlinarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: with `ν = 1` the uninformed matches carry no
weight, and `Ψ` has derivative `Ψ_z` in `z` wherever `z + (p + κ)a > 0` (also at `z = 0`). -/
theorem hasDerivAt_Psi_z_one (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p a z : ℝ}
    (hΩ : 0 < z + (p + κ) * a) :
    HasDerivAt (fun z' => Psi P θ σ i r κ p 1 a z') (PsiZ P θ σ i κ p 1 a z) z := by
  have hA := (hasDerivAt_S hS h0 h1 hΩ).comp_add_const z ((p + κ) * a)
  have h := (((hasDerivAt_id z).const_mul (-i)).sub_const (a * (r * (p - κ / r)))).add
    (hA.const_mul (σ * 1 * θ))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [PsiZ]
    ring
  · simp only [Psi, id, Pi.add_apply]
    ring

/-- Nosal and Rocheteau (2011), Ch 11, (11.41)–(11.42), p. 307: "the first-order (necessary and
sufficient) conditions". For a portfolio `(a, z) ≥ 0` with liquid wealth `z + (p + κ)a > 0` and
either `z > 0` or `ν = 1` (where `S'(qᵘ)` at `qᵘ = 0` is not needed), `(a, z)` solves (11.40) iff
(11.41) and (11.42) hold. -/
theorem isMaxOn_iff_foc (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν a z : ℝ}
    (hσ : 0 < σ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hpk : 0 < p + κ) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hΩ : 0 < z + (p + κ) * a) (hzν : 0 < z ∨ ν = 1) :
    IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) (a, z) ↔
      Foc1141 P θ σ i ν (qP P θ (z + (p + κ) * a)) (qP P θ z) z ∧
        Foc1142 P θ σ r κ p ν (qP P θ (z + (p + κ) * a)) a := by
  have hk : 0 < σ * θ := mul_pos hσ h0
  have hk2 : 0 < σ * θ * (p + κ) := mul_pos hk hpk
  have eZ : PsiZ P θ σ i κ p ν a z = σ * θ * (-(i / (σ * θ)) +
      ν * liq P θ (qP P θ (z + (p + κ) * a)) + (1 - ν) * liq P θ (qP P θ z)) := by
    simp only [PsiZ]
    field_simp
  have eA : PsiA P θ σ r κ p ν a z = σ * θ * (p + κ) * (-(r * (p - κ / r) / (σ * θ * (p + κ))) +
      ν * liq P θ (qP P θ (z + (p + κ) * a))) := by
    simp only [PsiA]
    field_simp
  have hdz : HasDerivAt (fun z' => Psi P θ σ i r κ p ν a z') (PsiZ P θ σ i κ p ν a z) z := by
    rcases hzν with h | h
    · exact hasDerivAt_Psi_z hS h0 h1 h hΩ
    · subst h
      exact hasDerivAt_Psi_z_one hS h0 h1 hΩ
  have hda := hasDerivAt_Psi_a (σ := σ) (i := i) (r := r) (ν := ν) hS h0 h1 hΩ
  have e1 : Foc1141 P θ σ i ν (qP P θ (z + (p + κ) * a)) (qP P θ z) z ↔
      (PsiZ P θ σ i κ p ν a z ≤ 0 ∧ (0 < z → PsiZ P θ σ i κ p ν a z = 0)) := by
    rw [Foc1141, eZ]
    exact kkt_scale_iff hk _
  have e2 : Foc1142 P θ σ r κ p ν (qP P θ (z + (p + κ) * a)) a ↔
      (PsiA P θ σ r κ p ν a z ≤ 0 ∧ (0 < a → PsiA P θ σ r κ p ν a z = 0)) := by
    rw [Foc1142, eA]
    exact kkt_scale_iff hk2 _
  rw [e1, e2]
  constructor
  · intro hmax
    exact ⟨kkt_of_isMaxOn hz (isMaxOn_snd ha hmax) hdz,
      kkt_of_isMaxOn ha (isMaxOn_fst hz hmax) hda⟩
  · rintro ⟨⟨hZ1, hZ2⟩, ⟨hA1, hA2⟩⟩
    refine isMaxOn_iff.mpr fun x hx => ?_
    obtain ⟨a', z'⟩ := x
    obtain ⟨ha', hz'⟩ := hx
    simp only [Set.mem_Ici] at ha' hz'
    change Psi P θ σ i r κ p ν a' z' ≤ Psi P θ σ i r κ p ν a z
    have hc1 : 0 ≤ σ * ν * θ := by positivity
    have hc2 : 0 ≤ σ * (1 - ν) * θ := mul_nonneg (mul_nonneg hσ.le (by linarith)) h0.le
    have hT1 := mul_le_mul_of_nonneg_left (S_le_tangent hS h0 h1 hΩ
      (show 0 ≤ z' + (p + κ) * a' by positivity)) hc1
    have hT2 : σ * (1 - ν) * θ * S P θ z' ≤
        σ * (1 - ν) * θ * (S P θ z + liq P θ (qP P θ z) * (z' - z)) := by
      rcases hzν with h | h
      · exact mul_le_mul_of_nonneg_left (S_le_tangent hS h0 h1 h hz') hc2
      · subst h
        simp
    have hG : PsiZ P θ σ i κ p ν a z * (z' - z) ≤ 0 := by
      rcases hz.lt_or_eq with h | h
      · rw [hZ2 h, zero_mul]
      · rw [show z' - z = z' by rw [← h, sub_zero]]
        exact mul_nonpos_of_nonpos_of_nonneg hZ1 hz'
    have hH : PsiA P θ σ r κ p ν a z * (a' - a) ≤ 0 := by
      rcases ha.lt_or_eq with h | h
      · rw [hA2 h, zero_mul]
      · rw [show a' - a = a' by rw [← h, sub_zero]]
        exact mul_nonpos_of_nonpos_of_nonneg hA1 ha'
    simp only [PsiZ, PsiA] at hG hH
    simp only [Psi]
    nlinarith

/-! ### Equilibria with recognizable assets, `ν = 1` (pp. 308–309) -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: the asset price with informed sellers,
`p₁ = (1 + i)κ/(r − i)`. -/
noncomputable def p1 (κ r i : ℝ) : ℝ := (1 + i) * κ / (r - i)

/-- Nosal and Rocheteau (2011), Ch 11, (11.46), p. 309: real balances with informed sellers,
`z₁ = ω(q₁) − (p₁ + κ)A`, `q₁` the solution of (11.45). -/
noncomputable def z1 (P : DMPrefs) (θ σ r κ A i : ℝ) : ℝ :=
  zP P θ (qProp P θ σ i) - (p1 κ r i + κ) * A

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: the output `q₁ᵘ = ω⁻¹(z₁)` if a seller stays
uninformed when all others are informed (`0` if `z₁ ≤ 0`). -/
noncomputable def qu1 (P : DMPrefs) (θ σ r κ A i : ℝ) : ℝ := qP P θ (z1 P θ σ r κ A i)

/-- Nosal and Rocheteau (2011), Ch 11, (11.47), p. 309:
`ψ₁ = σ(1 − θ){[u(q₁) − c(q₁)] − [u(q₁ᵘ) − c(q₁ᵘ)]}`. -/
noncomputable def psi1 (P : DMPrefs) (θ σ r κ A i : ℝ) : ℝ :=
  σ * (1 - θ) * (P.surplus (qProp P θ σ i) - P.surplus (qu1 P θ σ r κ A i))

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "the cost of investing in one unit of the asset,
`r(p₁ − p*)`, must equal the cost of obtaining an equivalent payoff by holding money,
`i(p₁ + κ)`". -/
theorem p1_identity {κ r i : ℝ} (hr : r ≠ 0) (hir : i ≠ r) :
    r * (p1 κ r i - κ / r) = i * (p1 κ r i + κ) := by
  have : r - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hir)
  simp only [p1]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: `p₁` is the only price with
`r(p − p*) = i(p + κ)`. -/
theorem p1_unique {κ r i p : ℝ} (hr : r ≠ 0) (hir : i ≠ r)
    (h : r * (p - κ / r) = i * (p + κ)) : p = p1 κ r i := by
  have hri : r - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hir)
  have h' : r * p - κ = i * (p + κ) := by
    rw [← h, mul_sub, mul_div_cancel₀ _ hr]
  rw [p1, eq_div_iff hri]
  linear_combination h'

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: "`p₁ ≥ p₀ = p*`", strictly for `i ∈ (0, r)`. -/
theorem pstar_lt_p1 {κ r i : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hi : 0 < i) (hir : i < r) :
    κ / r < p1 κ r i := by
  rw [p1, div_lt_div_iff₀ hr (sub_pos.mpr hir)]
  nlinarith [mul_pos (mul_pos hκ hi) (by linarith : (0 : ℝ) < 1 + r)]

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: `p₁` is strictly increasing in `i < r`. -/
theorem p1_strictMonoOn {κ r : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    StrictMonoOn (p1 κ r) (Set.Iio r) := by
  intro i (hi : i < r) j (hj : j < r) hij
  rw [p1, p1, div_lt_div_iff₀ (sub_pos.mpr hi) (sub_pos.mpr hj)]
  nlinarith [mul_pos hκ (mul_pos (sub_pos.mpr hij) (by linarith : (0 : ℝ) < 1 + r))]

/-- Nosal and Rocheteau (2011), Ch 11, p. 309 (the book's implicit hypothesis): if money is
valued under (4.43) at `i = r`, i.e. `σθ − r(1 − θ) ≥ 0`, then `σθ − i(1 − θ) > 0` for every
`i < r` (Ch 4 `wedge_pos_iff`). -/
theorem wedge_pos (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r i : ℝ} (hσ : 0 < σ)
    (hW : 0 ≤ σ * θ - r * (1 - θ)) (hir : i < r) : 0 < σ * θ - i * (1 - θ) := by
  rcases h1.lt_or_eq with h | h
  · nlinarith [mul_pos (sub_pos.mpr hir) (sub_pos.mpr h)]
  · subst h
    simp only [sub_self, mul_zero, sub_zero, mul_one]
    exact hσ

/-- Nosal and Rocheteau (2011), Ch 11, (11.45), p. 309: `q₁` is strictly decreasing in
`i ∈ (0, r)`. -/
theorem qProp_strictAntiOn (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r : ℝ} (hσ : 0 < σ)
    (hW : 0 ≤ σ * θ - r * (1 - θ)) :
    StrictAntiOn (fun i => qProp P θ σ i) (Set.Ioo 0 r) := by
  intro i hi j hj hij
  have wi := wedge_pos h0 h1 hσ hW hi.2
  have wj := wedge_pos h0 h1 hσ hW hj.2
  have hlt : i / (σ * θ - i * (1 - θ)) < j / (σ * θ - j * (1 - θ)) := by
    rw [div_lt_div_iff₀ wi wj]
    nlinarith [mul_pos (mul_pos hσ h0) (sub_pos.mpr hij)]
  exact qD_strictAntiOn hS one_pos (div_pos hi.1 wi) (div_pos hj.1 wj) hlt

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: `0 ≤ ω(q) ≤ ω(q*)` on `[0, q*]`. -/
theorem zP_mem (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) :
    zP P θ q ∈ Set.Icc 0 (zP P θ P.qstar) := by
  refine ⟨?_, (zP_strictMonoOn h0 h1).monotoneOn (Set.mem_Ici.mpr hq.1)
    (Set.mem_Ici.mpr P.qstar_pos.le) hq.2⟩
  rw [← zP_zero (P := P) θ]
  exact (zP_strictMonoOn h0 h1).monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq.1) hq.1

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: `ω(q₁) < ω(q*)`. -/
theorem zP_qProp_lt (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i : ℝ} (hi : 0 < i)
    (hW : 0 < σ * θ - i * (1 - θ)) : zP P θ (qProp P θ σ i) < zP P θ P.qstar := by
  have hm := qProp_mem (θ := θ) (σ := σ) hS hi hW
  exact zP_strictMonoOn h0.le h1 (Set.mem_Ici.mpr hm.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hm.2

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "the right side of (11.46) is decreasing in
`i`" (strictly, on `(0, r)`). -/
theorem z1_strictAntiOn (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hr : 0 < r) (hκ : 0 < κ) (hA : 0 ≤ A) (hW : 0 ≤ σ * θ - r * (1 - θ)) :
    StrictAntiOn (z1 P θ σ r κ A) (Set.Ioo 0 r) := by
  intro i hi j hj hij
  have hq := qProp_strictAntiOn (P := P) hS h0 h1 hσ hW hi hj hij
  have mi := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi.1 (wedge_pos h0 h1 hσ hW hi.2)
  have mj := qProp_mem (θ := θ) (σ := σ) (P := P) hS hj.1 (wedge_pos h0 h1 hσ hW hj.2)
  have hz := zP_strictMonoOn (P := P) h0.le h1 (Set.mem_Ici.mpr mj.1.le)
    (Set.mem_Ici.mpr mi.1.le) hq
  have hp := p1_strictMonoOn hr hκ (Set.mem_Iio.mpr hi.2) (Set.mem_Iio.mpr hj.2) hij
  have := mul_le_mul_of_nonneg_right (by linarith : p1 κ r i + κ ≤ p1 κ r j + κ) hA
  simp only [z1] at *
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "if `i = 0`, then `z₁ = ω(q*) − (p* + κ)A`" (as
the limit `i → 0⁺`). -/
theorem tendsto_z1_zero (hS : P.Smooth) (h0 : 0 < θ) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    Tendsto (z1 P θ σ r κ A) (𝓝[>] 0) (𝓝 (zP P θ P.qstar - (κ / r + κ) * A)) := by
  have hq := tendsto_qProp (P := P) hS h0 hσ
  have hzc : ContinuousAt (zP P θ) P.qstar :=
    (zP_continuousOn θ).continuousAt (Ici_mem_nhds P.qstar_pos)
  have hpc : ContinuousAt (p1 κ r) 0 :=
    ((continuousAt_const.add continuousAt_id).mul continuousAt_const).div
      (continuousAt_const.sub continuousAt_id) (by simp only [sub_zero]; exact hr.ne')
  have hp : Tendsto (p1 κ r) (𝓝[>] 0) (𝓝 (κ / r)) := by
    have := hpc.tendsto
    rw [show p1 κ r 0 = κ / r by simp [p1]] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact (hzc.tendsto.comp hq).sub ((hp.add_const κ).mul_const A)

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "as `i` approaches `r`, `z₁` approaches minus
infinity". -/
theorem tendsto_z1_r (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hr : 0 < r) (hκ : 0 < κ) (hA : 0 < A) (hW : 0 ≤ σ * θ - r * (1 - θ)) :
    Tendsto (z1 P θ σ r κ A) (𝓝[<] r) atBot := by
  have hnum : Tendsto (fun i : ℝ => (1 + i) * κ) (𝓝[<] r) (𝓝 ((1 + r) * κ)) :=
    (((continuous_const.add continuous_id).mul continuous_const).tendsto r).mono_left
      nhdsWithin_le_nhds
  have hsub : Tendsto (fun i : ℝ => r - i) (𝓝[<] r) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun i : ℝ => r - i := continuous_const.sub continuous_id
      have := hc.tendsto r
      simp only [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with i (hi : i < r)
      exact sub_pos.mpr hi
  have hden := tendsto_inv_nhdsGT_zero.comp hsub
  have hp : Tendsto (p1 κ r) (𝓝[<] r) atTop := by
    refine (hnum.pos_mul_atTop (by positivity) hden).congr fun i => ?_
    simp only [p1, Function.comp_apply, div_eq_mul_inv]
  have hX := (tendsto_atTop_add_const_right _ κ hp).atTop_mul_const hA
  have hB := tendsto_atBot_add_const_left _ (zP P θ P.qstar) (tendsto_neg_atTop_atBot.comp hX)
  refine tendsto_atBot_mono' _ ?_ hB
  filter_upwards [Ioo_mem_nhdsLT hr] with i hi
  have := zP_qProp_lt (P := P) (σ := σ) hS h0 h1 hi.1 (wedge_pos h0 h1 hσ hW hi.2)
  simp only [z1, Function.comp_apply]
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "if `(p* + κ)A < θc(q*) + (1 − θ)u(q*)`, then
there is a `ī ∈ (0, r)` such that for all `i < ī` there is an equilibrium with informed sellers
and valued fiat money" (and none for `i ≥ ī`): `z₁(ī) = 0` and `z₁(i) > 0` iff `i < ī` (by
the intermediate value theorem; uses `C2Prefs` for continuity of `q₁` in `i`). -/
theorem exists_ibar (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ) (hA : 0 < A) (hW : 0 ≤ σ * θ - r * (1 - θ))
    (hlow : (κ / r + κ) * A < zP P θ P.qstar) :
    ∃ ib ∈ Set.Ioo 0 r, z1 P θ σ r κ A ib = 0 ∧
      ∀ i ∈ Set.Ioo 0 r, (0 < z1 P θ σ r κ A i ↔ i < ib) := by
  have hk : 0 < σ * θ := mul_pos hσ h0
  have hpos : 0 < zP P θ P.qstar - (κ / r + κ) * A := by linarith
  obtain ⟨i₁, hi₁z, hi₁⟩ := (((tendsto_z1_zero (P := P) (A := A) (κ := κ) hS h0 hσ hr).eventually
    (lt_mem_nhds hpos)).and (Ioo_mem_nhdsGT hr)).exists
  obtain ⟨i₀, hi₀z, hi₀⟩ := (((tendsto_z1_r (P := P) hS h0 h1 hσ hr hκ hA hW).eventually
    (eventually_lt_atBot 0)).and (Ioo_mem_nhdsLT hi₁.2)).exists
  have hi₀' : i₀ ∈ Set.Ioo 0 r := ⟨hi₁.1.trans hi₀.1, hi₀.2⟩
  have hanti := z1_strictAntiOn (P := P) hS h0 h1 hσ hr hκ hA.le hW
  have hqa := qProp_strictAntiOn (P := P) hS h0 h1 hσ hW
  have hL := liq_strictAntiOn (P := P) hS h0 h1
  set g : ℝ → ℝ := fun q => zP P θ q - (p1 κ r (σ * θ * liq P θ q) + κ) * A with hg
  have hgq : ∀ i ∈ Set.Ioo 0 r, g (qProp P θ σ i) = z1 P θ σ r κ A i := by
    intro i hi
    simp only [hg, z1]
    rw [liq_qProp hS h0 h1 hσ hi.1 (wedge_pos h0 h1 hσ hW hi.2), mul_div_cancel₀ _ hk.ne']
  set qa := qProp P θ σ i₀
  set qb := qProp P θ σ i₁
  have hab : qa < qb := hqa hi₁ hi₀' hi₀.1
  have ma := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi₀'.1 (wedge_pos h0 h1 hσ hW hi₀'.2)
  have mb := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi₁.1 (wedge_pos h0 h1 hσ hW hi₁.2)
  have hla : σ * θ * liq P θ qa = i₀ := by
    rw [liq_qProp hS h0 h1 hσ hi₀'.1 (wedge_pos h0 h1 hσ hW hi₀'.2), mul_div_cancel₀ _ hk.ne']
  have hlb : σ * θ * liq P θ qb = i₁ := by
    rw [liq_qProp hS h0 h1 hσ hi₁.1 (wedge_pos h0 h1 hσ hW hi₁.2), mul_div_cancel₀ _ hk.ne']
  have hliq : ∀ q ∈ Set.Icc qa qb, σ * θ * liq P θ q ∈ Set.Icc i₁ i₀ := by
    intro q hq
    have hq0 : 0 < q := ma.1.trans_le hq.1
    constructor
    · rw [← hlb]
      exact mul_le_mul_of_nonneg_left (hL.antitoneOn (Set.mem_Ioi.mpr hq0)
        (Set.mem_Ioi.mpr mb.1) hq.2) hk.le
    · rw [← hla]
      exact mul_le_mul_of_nonneg_left (hL.antitoneOn (Set.mem_Ioi.mpr ma.1)
        (Set.mem_Ioi.mpr hq0) hq.1) hk.le
  have hsub : Set.Icc qa qb ⊆ Set.Ioi 0 := fun q hq => ma.1.trans_le hq.1
  have hlc : ContinuousOn (fun q => σ * θ * liq P θ q) (Set.Icc qa qb) :=
    continuousOn_const.mul ((liq_continuousOn hS hC h0 h1).mono hsub)
  have hcont : ContinuousOn g (Set.Icc qa qb) := by
    refine ((zP_continuousOn θ).mono fun q hq => Set.mem_Ici.mpr (hsub hq).le).sub
      (ContinuousOn.mul (ContinuousOn.add (ContinuousOn.div ((continuousOn_const.add hlc).mul
        continuousOn_const) (continuousOn_const.sub hlc) fun q hq => ?_) continuousOn_const)
        continuousOn_const)
    have := hliq q hq
    have : σ * θ * liq P θ q < r := this.2.trans_lt hi₀.2
    exact (sub_pos.mpr this).ne'
  have hga : g qa < 0 := by rw [hgq i₀ hi₀']; exact hi₀z
  have hgb : 0 < g qb := by rw [hgq i₁ hi₁]; exact hi₁z
  obtain ⟨qbar, hqbar, hg0⟩ := intermediate_value_Icc hab.le hcont ⟨hga.le, hgb.le⟩
  set ib := σ * θ * liq P θ qbar with hib_def
  have hib : ib ∈ Set.Icc i₁ i₀ := hliq qbar hqbar
  have hibr : ib ∈ Set.Ioo 0 r := ⟨hi₁.1.trans_le hib.1, hib.2.trans_lt hi₀.2⟩
  have hq1 : qbar = qProp P θ σ ib := by
    refine eq_qProp_of_liq hS h0 h1 hσ hibr.1 (wedge_pos h0 h1 hσ hW hibr.2)
      (ma.1.trans_le hqbar.1) ?_
    rw [hib_def, mul_div_cancel_left₀ _ hk.ne']
  have hz : z1 P θ σ r κ A ib = 0 := by rw [← hgq ib hibr, ← hq1]; exact hg0
  refine ⟨ib, hibr, hz, fun i hi => ⟨fun hp => ?_, fun hlt => ?_⟩⟩
  · by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with h | h
    · have := hanti hibr hi h
      linarith
    · rw [← h] at hp
      linarith
  · have := hanti hi hibr hlt
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "if `(p* + κ)A ≥ θc(q*) + (1 − θ)u(q*)`, then fiat
money is not valued": `z₁ < 0` for every `i ∈ (0, r)`. -/
theorem z1_neg_of_le (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A i : ℝ} (hr : 0 < r)
    (hκ : 0 < κ) (hA : 0 ≤ A) (hi : 0 < i) (hir : i < r) (hW : 0 < σ * θ - i * (1 - θ))
    (hhigh : zP P θ P.qstar ≤ (κ / r + κ) * A) : z1 P θ σ r κ A i < 0 := by
  have h1' := zP_qProp_lt (P := P) (σ := σ) hS h0 h1 hi hW
  have h2 := mul_le_mul_of_nonneg_right
    (by linarith [pstar_lt_p1 hr hκ hi hir] : κ / r + κ ≤ p1 κ r i + κ) hA
  simp only [z1]
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `q(Ω) = 0` for `Ω ≤ 0`. -/
theorem qP_of_nonpos {Ω : ℝ} (h : Ω ≤ 0) : qP P θ Ω = 0 := by
  simp only [qP, Inverse.invQ, h, ↓reduceIte]

/-- Nosal and Rocheteau (2011), Ch 11, (11.37)–(11.47), pp. 306–309: with `i ∈ (0, r)` and
`z₁ > 0`, `(q₁, q₁ᵘ, z₁, p₁, ν = 1)` is an equilibrium iff `ψ ≤ ψ₁` (11.47): "there exists an
equilibrium where all sellers are informed, provided that the cost to be informed is
sufficiently low". -/
theorem isEquilibrium_one_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ A ψ : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hir : i < r) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hW : 0 < σ * θ - i * (1 - θ)) (hz : 0 < z1 P θ σ r κ A i) :
    IsEquilibrium P θ σ i r κ A ψ (qProp P θ σ i) (qu1 P θ σ r κ A i) (z1 P θ σ r κ A i)
      (p1 κ r i) 1 ↔ ψ ≤ psi1 P θ σ r κ A i := by
  have hr : 0 < r := hi.trans hir
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hΩ : z1 P θ σ r κ A i + (p1 κ r i + κ) * A = zP P θ (qProp P θ σ i) := by
    simp only [z1]
    ring
  have hpk : 0 ≤ p1 κ r i + κ := by linarith [pstar_lt_p1 hr hκ hi hir, div_pos hκ hr]
  have hbuy := (isMaxOn_Psi_nu_one_iff hS h0 h1 hσ hi hW (p1_identity hr.ne' hir.ne) hpk hA
    hz.le).mpr hΩ
  constructor
  · intro h
    have := h.seller_informed one_pos
    simp only [psi1]
    linarith
  · intro hψ
    simp only [psi1] at hψ
    exact
      { nu_mem := ⟨zero_le_one, le_rfl⟩
        z_nonneg := hz.le
        eq_1137 := by rw [hΩ, qP_zP h0.le h1 ⟨hm.1.le, hm.2.le⟩]
        eq_1138 := rfl
        buyer := hbuy
        seller_informed := fun _ => by linarith
        seller_uninformed := fun h => absurd h (lt_irrefl 1) }

/-- Nosal and Rocheteau (2011), Ch 11, (11.45)–(11.46), p. 309: every equilibrium with `ν = 1`
and valued money (`z > 0`) is `(q₁, q₁ᵘ, z₁, p₁)`. -/
theorem isEquilibrium_one_unique (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ A ψ : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hir : i < r) (hκ : 0 < κ) (hA : 0 < A)
    (hW : 0 < σ * θ - i * (1 - θ)) {q qu z p : ℝ} (h : IsEquilibrium P θ σ i r κ A ψ q qu z p 1)
    (hz : 0 < z) :
    q = qProp P θ σ i ∧ qu = qu1 P θ σ r κ A i ∧ z = z1 P θ σ r κ A i ∧ p = p1 κ r i := by
  have hr : 0 < r := hi.trans hir
  have hk : 0 < σ * θ := mul_pos hσ h0
  have hpp := pstar_le_of_isMaxOn h0.le hσ.le zero_le_one le_rfl h.z_nonneg h.buyer
  have hpge : κ / r ≤ p := by
    by_contra hc
    push Not at hc
    nlinarith
  have hpk : 0 < p + κ := by linarith [div_pos hκ hr]
  have hΩ : 0 < z + (p + κ) * A := by positivity
  obtain ⟨⟨-, f1⟩, ⟨-, f2⟩⟩ := (isMaxOn_iff_foc hS h0 h1 hσ zero_le_one le_rfl hpk hA.le
    h.z_nonneg hΩ (Or.inl hz)).mp h.buyer
  have e1 := f1 hz
  have e2 := f2 hA
  simp only [sub_self, zero_mul, add_zero, one_mul] at e1 e2
  have hL : liq P θ (qP P θ (z + (p + κ) * A)) = i / (σ * θ) := by linarith
  have hq := eq_qProp_of_liq hS h0 h1 hσ hi hW (qP_pos h0.le h1 hΩ) hL
  have hX : r * (p - κ / r) / (σ * θ * (p + κ)) = i / (σ * θ) := by linarith
  rw [div_eq_div_iff (mul_pos hk hpk).ne' hk.ne'] at hX
  have hpr : r * (p - κ / r) = i * (p + κ) := by
    have : r * (p - κ / r) * (σ * θ) = i * (p + κ) * (σ * θ) := by rw [hX]; ring
    exact mul_right_cancel₀ hk.ne' this
  have hp := p1_unique hr.ne' hir.ne hpr
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hlt : z + (p + κ) * A ≤ zP P θ P.qstar := by
    by_contra hc
    push Not at hc
    have := qP_of_le (P := P) h0.le h1 hc.le
    rw [hq] at this
    exact hm.2.ne this
  have hzP := zP_qP_of_le (P := P) h0.le h1 hΩ.le hlt
  rw [hq] at hzP
  have hzz : z = z1 P θ σ r κ A i := by
    simp only [z1]
    rw [← hp]
    linarith
  refine ⟨h.eq_1137.trans hq, ?_, hzz, hp⟩
  rw [h.eq_1138, hzz]
  rfl

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "hence ... `ψ₁ > 0`" (for `θ < 1`): the deviant
uninformed seller trades less, `q₁ᵘ < q₁`. -/
theorem psi1_pos (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hir : i < r) (hκ : 0 < κ) (hA : 0 < A) (hW : 0 < σ * θ - i * (1 - θ)) :
    0 < psi1 P θ σ r κ A i := by
  have hr : 0 < r := hi.trans hir
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hpk : 0 < p1 κ r i + κ := by linarith [pstar_lt_p1 hr hκ hi hir, div_pos hκ hr]
  have hzlt : z1 P θ σ r κ A i < zP P θ (qProp P θ σ i) := by
    simp only [z1]
    nlinarith [mul_pos hpk hA]
  have hqu : qu1 P θ σ r κ A i < qProp P θ σ i := by
    simp only [qu1]
    rcases le_or_gt (z1 P θ σ r κ A i) 0 with h | h
    · rw [qP_of_nonpos h]
      exact hm.1
    · have hzm := zP_mem (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
      have := qP_strictMonoOn (P := P) h0.le h1.le ⟨h.le, hzlt.le.trans hzm.2⟩ hzm hzlt
      rwa [qP_zP h0.le h1.le ⟨hm.1.le, hm.2.le⟩] at this
  have hs := P.surplus_strictMonoOn (qP_mem θ _) ⟨hm.1.le, hm.2.le⟩ hqu
  simp only [psi1]
  exact mul_pos (mul_pos hσ (by linarith)) (by simp only [qu1] at hs ⊢; linarith)

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "if `i > ī`, then the equilibrium will be a
nonmonetary one, and the asset price will be given by the solution to (11.42) at equality,
with `ω(q) = (p + κ)A`": for `i ∈ [ī, r)`, `(q₁(ī), 0, 0, p₁(ī), ν = 1)` is an equilibrium iff
`ψ ≤ σ(1 − θ)[u(q) − c(q)]` (with `q₁ᵘ = 0`). -/
theorem isEquilibrium_one_nonmonetary_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1)
    {σ i r κ A ψ ib : ℝ} (hσ : 0 < σ) (hib : ib ∈ Set.Ioo 0 r) (hii : ib ≤ i) (hκ : 0 < κ)
    (hA : 0 < A) (hW : 0 < σ * θ - ib * (1 - θ)) (hz : z1 P θ σ r κ A ib = 0) :
    IsEquilibrium P θ σ i r κ A ψ (qProp P θ σ ib) 0 0 (p1 κ r ib) 1 ↔
      ψ ≤ σ * (1 - θ) * P.surplus (qProp P θ σ ib) := by
  have hr : 0 < r := hib.1.trans hib.2
  have hk : 0 < σ * θ := mul_pos hσ h0
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hib.1 hW
  have hpk : 0 < p1 κ r ib + κ := by linarith [pstar_lt_p1 hr hκ hib.1 hib.2, div_pos hκ hr]
  have hΩe : 0 + (p1 κ r ib + κ) * A = zP P θ (qProp P θ σ ib) := by
    simp only [z1] at hz
    linarith
  have hq : qP P θ (0 + (p1 κ r ib + κ) * A) = qProp P θ σ ib := by
    rw [hΩe, qP_zP h0.le h1 ⟨hm.1.le, hm.2.le⟩]
  have hΩ : 0 < 0 + (p1 κ r ib + κ) * A := by positivity
  have hL := liq_qProp (P := P) hS h0 h1 hσ hib.1 hW
  have hpr := p1_identity (κ := κ) hr.ne' hib.2.ne
  have hbuy : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ (p1 κ r ib) 1 x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (A, 0) := by
    refine (isMaxOn_iff_foc hS h0 h1 hσ zero_le_one le_rfl hpk hA.le le_rfl hΩ
      (Or.inr rfl)).mpr ⟨⟨?_, fun h => absurd h (lt_irrefl 0)⟩, ⟨?_, fun _ => ?_⟩⟩
    · rw [hq, hL]
      simp only [sub_self, zero_mul, add_zero, one_mul]
      rw [neg_add_le_iff_le_add, add_zero]
      exact div_le_div_of_nonneg_right hii hk.le
    · rw [hq, hL, hpr, mul_comm (σ * θ) (p1 κ r ib + κ), ← div_div,
        mul_div_cancel_right₀ _ hpk.ne']
      simp
    · rw [hq, hL, hpr, mul_comm (σ * θ) (p1 κ r ib + κ), ← div_div,
        mul_div_cancel_right₀ _ hpk.ne']
      simp
  have hq0 : qP P θ 0 = 0 := qP_of_nonpos le_rfl
  constructor
  · intro h
    have := h.seller_informed one_pos
    rw [P.surplus_zero, mul_zero] at this
    linarith
  · intro hψ
    exact
      { nu_mem := ⟨zero_le_one, le_rfl⟩
        z_nonneg := le_rfl
        eq_1137 := hq.symm
        eq_1138 := hq0.symm
        buyer := hbuy
        seller_informed := fun _ => by rw [P.surplus_zero, mul_zero]; linarith
        seller_uninformed := fun h => absurd h (lt_irrefl 1) }

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: for `i ∈ [ī, r)` there is no equilibrium with
`ν = 1` and valued money. -/
theorem not_isEquilibrium_one_monetary (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1)
    {σ i r κ A ψ ib : ℝ} (hσ : 0 < σ) (hib : ib ∈ Set.Ioo 0 r) (hii : ib ≤ i) (hir : i < r)
    (hκ : 0 < κ) (hA : 0 < A) (hW : 0 ≤ σ * θ - r * (1 - θ)) (hz : z1 P θ σ r κ A ib = 0)
    {q qu z p : ℝ} (h : IsEquilibrium P θ σ i r κ A ψ q qu z p 1) : ¬ 0 < z := by
  intro hzpos
  have hr : 0 < r := hib.1.trans hib.2
  have hi : 0 < i := hib.1.trans_le hii
  obtain ⟨-, -, hzz, -⟩ := isEquilibrium_one_unique hS h0 h1 hσ hi hir hκ hA
    (wedge_pos h0 h1 hσ hW hir) h hzpos
  have hle : z1 P θ σ r κ A i ≤ z1 P θ σ r κ A ib :=
    (z1_strictAntiOn (P := P) hS h0 h1 hσ hr hκ hA.le hW).antitoneOn hib ⟨hi, hir⟩ hii
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "if `(p* + κ)A ≥ θc(q*) + (1 − θ)u(q*)`, then fiat
money is not valued and `q₁ = q*` in all matches": `(q*, 0, 0, p*, ν = 1)` is an equilibrium iff
`ψ ≤ σ(1 − θ)[u(q*) − c(q*)]` (then `q₁ᵘ = 0`). -/
theorem isEquilibrium_one_satiated_iff (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ A ψ : ℝ}
    (hσ : 0 ≤ σ) (hi : 0 ≤ i) (hhigh : zP P θ P.qstar ≤ (κ / r + κ) * A) :
    IsEquilibrium P θ σ i r κ A ψ P.qstar 0 0 (κ / r) 1 ↔
      ψ ≤ σ * (1 - θ) * P.surplus P.qstar := by
  have hq : qP P θ (0 + (κ / r + κ) * A) = P.qstar := qP_of_le h0.le h1 (by linarith)
  have hq0 : qP P θ 0 = 0 := qP_of_nonpos le_rfl
  have hbuy : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ (κ / r) 1 x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (A, 0) := by
    refine isMaxOn_iff.mpr fun x hx => ?_
    have hx2 : 0 ≤ x.2 := hx.2
    change Psi P θ σ i r κ (κ / r) 1 x.1 x.2 ≤ Psi P θ σ i r κ (κ / r) 1 A 0
    simp only [Psi, sub_self, mul_zero, zero_mul, add_zero, sub_zero]
    rw [S_of_le h0.le h1 (show zP P θ P.qstar ≤ 0 + (κ / r + κ) * A by linarith)]
    have h2 := mul_le_mul_of_nonneg_left (S_le (P := P) θ (x.2 + (κ / r + κ) * x.1))
      (by positivity : (0 : ℝ) ≤ σ * 1 * θ)
    nlinarith [mul_nonneg hi hx2]
  constructor
  · intro h
    have := h.seller_informed one_pos
    rw [P.surplus_zero, mul_zero] at this
    linarith
  · intro hψ
    exact
      { nu_mem := ⟨zero_le_one, le_rfl⟩
        z_nonneg := le_rfl
        eq_1137 := hq.symm
        eq_1138 := hq0.symm
        buyer := hbuy
        seller_informed := fun _ => by rw [P.surplus_zero, mul_zero]; linarith
        seller_uninformed := fun h => absurd h (lt_irrefl 1) }

/-! ### Equilibria with unrecognizable assets, `ν = 0` (pp. 309–310) -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 310: real balances with uninformed sellers,
`z₀ = ω(q₀ᵘ)`, `q₀ᵘ` the solution of (11.48). -/
noncomputable def z0 (P : DMPrefs) (θ σ i : ℝ) : ℝ := zP P θ (qProp P θ σ i)

/-- Nosal and Rocheteau (2011), Ch 11, p. 310: the output `q₀` if a seller gets informed when all
others are not, given by (11.37) with `p = p*`, `a = A`, `z = z₀`. -/
noncomputable def q0 (P : DMPrefs) (θ σ r κ A i : ℝ) : ℝ := qP P θ (z0 P θ σ i + (κ / r + κ) * A)

/-- Nosal and Rocheteau (2011), Ch 11, (11.49), p. 310:
`ψ₀ = σ(1 − θ){[u(q₀) − c(q₀)] − [u(q₀ᵘ) − c(q₀ᵘ)]}`. -/
noncomputable def psi0 (P : DMPrefs) (θ σ r κ A i : ℝ) : ℝ :=
  σ * (1 - θ) * (P.surplus (q0 P θ σ r κ A i) - P.surplus (qProp P θ σ i))

/-- Nosal and Rocheteau (2011), Ch 11, (11.48), p. 310: `q₀ᵘ` solves
`i/(σθ) = (u'(q) − c'(q))/(θc'(q) + (1 − θ)u'(q))` (identical to (4.43) and to (11.45):
`q₀ᵘ = q₁`). -/
theorem foc_1148 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i : ℝ} (hσ : 0 < σ) (hi : 0 < i)
    (hW : 0 < σ * θ - i * (1 - θ)) : i / (σ * θ) = liq P θ (qProp P θ σ i) :=
  (liq_qProp hS h0 h1 hσ hi hW).symm

/-- Nosal and Rocheteau (2011), Ch 11, (11.48)–(11.49), p. 310: with valued money (`i > 0`,
`σθ − i(1 − θ) > 0`), `(q₀, q₀ᵘ, z₀, p* , ν = 0)` is an equilibrium iff `ψ ≥ ψ₀`: "it is optimal
for sellers to remain uninformed"; the asset is priced at its fundamental value. -/
theorem isEquilibrium_zero_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ A ψ : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hW : 0 < σ * θ - i * (1 - θ)) :
    IsEquilibrium P θ σ i r κ A ψ (q0 P θ σ r κ A i) (qProp P θ σ i) (z0 P θ σ i) (κ / r) 0 ↔
      psi0 P θ σ r κ A i ≤ ψ := by
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hzm := zP_mem (P := P) h0.le h1 ⟨hm.1.le, hm.2.le⟩
  have hPsi : ∀ a z, Psi P θ σ i r κ (κ / r) 0 a z = demandObj (propSb P θ) σ i z := by
    intro a z
    simp only [Psi, demandObj, ← theta_mul_S, sub_self, mul_zero]
    ring
  have hdem := (prop_isMaxOn_demand_iff hS h0 h1 hσ hi hW hzm.1).mpr rfl
  have hbuy : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ (κ / r) 0 x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (A, z0 P θ σ i) := by
    refine isMaxOn_iff.mpr fun x hx => ?_
    change Psi P θ σ i r κ (κ / r) 0 x.1 x.2 ≤ Psi P θ σ i r κ (κ / r) 0 A (z0 P θ σ i)
    rw [hPsi, hPsi]
    exact isMaxOn_iff.mp hdem x.2 hx.2
  constructor
  · intro h
    have := h.seller_uninformed zero_lt_one
    simp only [psi0]
    linarith
  · intro hψ
    simp only [psi0] at hψ
    exact
      { nu_mem := ⟨le_rfl, zero_le_one⟩
        z_nonneg := hzm.1
        eq_1137 := rfl
        eq_1138 := (qP_zP h0.le h1 ⟨hm.1.le, hm.2.le⟩).symm
        buyer := hbuy
        seller_informed := fun h => absurd h (lt_irrefl 0)
        seller_uninformed := fun _ => by linarith }

/-- Nosal and Rocheteau (2011), Ch 11, pp. 309–310: every equilibrium with `ν = 0` and valued
money (`z > 0`, `A > 0`) is `(q₀, q₀ᵘ, z₀, p* )`: "the asset is priced at its fundamental value
since it cannot be used as medium of exchange". -/
theorem isEquilibrium_zero_unique (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ A ψ : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hr : 0 < r) (hκ : 0 < κ) (hA : 0 < A)
    (hW : 0 < σ * θ - i * (1 - θ)) {q qu z p : ℝ} (h : IsEquilibrium P θ σ i r κ A ψ q qu z p 0)
    (hz : 0 < z) :
    q = q0 P θ σ r κ A i ∧ qu = qProp P θ σ i ∧ z = z0 P θ σ i ∧ p = κ / r := by
  have hk : 0 < σ * θ := mul_pos hσ h0
  have hpp := pstar_le_of_isMaxOn h0.le hσ.le le_rfl zero_le_one h.z_nonneg h.buyer
  have hpge : κ / r ≤ p := by
    by_contra hc
    push Not at hc
    nlinarith
  have hpk : 0 < p + κ := by linarith [div_pos hκ hr]
  have hΩ : 0 < z + (p + κ) * A := by positivity
  obtain ⟨⟨-, f1⟩, ⟨-, f2⟩⟩ := (isMaxOn_iff_foc hS h0 h1 hσ le_rfl zero_le_one hpk hA.le
    h.z_nonneg hΩ (Or.inl hz)).mp h.buyer
  have e1 := f1 hz
  have e2 := f2 hA
  simp only [zero_mul, add_zero, sub_zero, one_mul] at e1 e2
  have hp : p = κ / r := by
    have h3 : r * (p - κ / r) / (σ * θ * (p + κ)) = 0 := by linarith
    rcases div_eq_zero_iff.mp h3 with h4 | h4
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · exact absurd h5 hr.ne'
      · linarith
    · exact absurd h4 (mul_pos hk hpk).ne'
  have hL : liq P θ (qP P θ z) = i / (σ * θ) := by linarith
  have hqu := eq_qProp_of_liq hS h0 h1 hσ hi hW (qP_pos h0.le h1 hz) hL
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hlt : z ≤ zP P θ P.qstar := by
    by_contra hc
    push Not at hc
    have := qP_of_le (P := P) h0.le h1 hc.le
    rw [hqu] at this
    exact hm.2.ne this
  have hzP := zP_qP_of_le (P := P) h0.le h1 hz.le hlt
  rw [hqu] at hzP
  have hzz : z = z0 P θ σ i := hzP.symm
  refine ⟨?_, h.eq_1138.trans hqu, hzz, hp⟩
  rw [h.eq_1137, hzz, hp]
  rfl

/-- Nosal and Rocheteau (2011), Ch 11, p. 310: "if `i` tends to `0`, then `q₀ᵘ` approaches
`q*`". -/
theorem tendsto_q0u (hS : P.Smooth) (h0 : 0 < θ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun i => qProp P θ σ i) (𝓝[>] 0) (𝓝 P.qstar) :=
  tendsto_qProp hS h0 hσ

/-- Nosal and Rocheteau (2011), Ch 11, p. 310: "and `z₀` approaches
`θc(q*) + (1 − θ)u(q*)`". -/
theorem tendsto_z0 (hS : P.Smooth) (h0 : 0 < θ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (z0 P θ σ) (𝓝[>] 0) (𝓝 (zP P θ P.qstar)) :=
  ((zP_continuousOn θ).continuousAt (Ici_mem_nhds P.qstar_pos)).tendsto.comp
    (tendsto_qProp hS h0 hσ)

/-- Nosal and Rocheteau (2011), Ch 11, p. 310: "consequently `q₀ = q*`" (in the limit
`i → 0⁺`). -/
theorem tendsto_q0 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hpk : 0 ≤ (κ / r + κ) * A) :
    Tendsto (q0 P θ σ r κ A) (𝓝[>] 0) (𝓝 P.qstar) := by
  have h := ((qP_continuous (P := P) h0.le h1).tendsto _).comp
    ((tendsto_z0 (P := P) hS h0 hσ).add_const ((κ / r + κ) * A))
  rwa [qP_of_le h0.le h1 (by linarith)] at h

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `u − c` is continuous at `q*`. -/
theorem surplus_continuousAt_qstar : ContinuousAt P.surplus P.qstar :=
  P.surplus_continuousOn.continuousAt (Ici_mem_nhds P.qstar_pos)

/-- Nosal and Rocheteau (2011), Ch 11, p. 310: "and `ψ₀ = 0`. Hence, if the monetary authority
implements the Friedman rule, then there exists an equilibrium where agents trade the
first-best level of output in all matches" (as the limit `i → 0⁺`). -/
theorem tendsto_psi0 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hpk : 0 ≤ (κ / r + κ) * A) :
    Tendsto (psi0 P θ σ r κ A) (𝓝[>] 0) (𝓝 0) := by
  have hc := (surplus_continuousAt_qstar (P := P)).tendsto
  have h := ((hc.comp (tendsto_q0 (P := P) hS h0 h1 hσ hpk)).sub
    (hc.comp (tendsto_q0u (P := P) hS h0 hσ))).const_mul (σ * (1 - θ))
  rw [sub_self, mul_zero] at h
  exact h

/-- Nosal and Rocheteau (2011), Ch 11, pp. 310–311 (**printed error**): "`q₀ᵘ = ω⁻¹(z₀) = q*`"
holds only in the limit `i → 0`: for every `i > 0` (with valued money), `q₀ᵘ < q*`. -/
theorem q0u_lt_qstar (hS : P.Smooth) {σ i : ℝ} (hi : 0 < i) (hW : 0 < σ * θ - i * (1 - θ)) :
    qProp P θ σ i < P.qstar :=
  (qProp_mem hS hi hW).2

/-- Nosal and Rocheteau (2011), Ch 11, pp. 310–311 (**printed error**): "`ψ₀ = 0`" holds only in
the limit `i → 0`: for every `i > 0` (with valued money), `θ < 1` and `(p* + κ)A > 0`,
`ψ₀ > 0`. -/
theorem psi0_pos (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hW : 0 < σ * θ - i * (1 - θ)) (hpk : 0 < (κ / r + κ) * A) :
    0 < psi0 P θ σ r κ A i := by
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hzm := zP_mem (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
  have hlt := zP_qProp_lt (P := P) (σ := σ) hS h0 h1.le hi hW
  have hq : qProp P θ σ i < q0 P θ σ r κ A i := by
    simp only [q0, z0]
    rcases le_or_gt (zP P θ P.qstar) (zP P θ (qProp P θ σ i) + (κ / r + κ) * A) with h | h
    · rw [qP_of_le h0.le h1.le h]
      exact hm.2
    · have := qP_strictMonoOn (P := P) h0.le h1.le hzm ⟨by linarith [hzm.1], h.le⟩
        (by linarith : zP P θ (qProp P θ σ i) < zP P θ (qProp P θ σ i) + (κ / r + κ) * A)
      rwa [qP_zP h0.le h1.le ⟨hm.1.le, hm.2.le⟩] at this
  have hs := P.surplus_strictMonoOn ⟨hm.1.le, hm.2.le⟩ (qP_mem θ _) hq
  simp only [psi0]
  exact mul_pos (mul_pos hσ (by linarith)) (by simp only [q0] at hs ⊢; linarith)

/-! ### Multiple monetary equilibria (pp. 310–312) -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: "`z₁ + (p₁ + κ)A = z₀`" (with `q₀ᵘ = q₁`, both the
solution of (11.45) = (11.48)). -/
theorem z1_add_eq_z0 (P : DMPrefs) (θ σ r κ A i : ℝ) :
    z1 P θ σ r κ A i + (p1 κ r i + κ) * A = z0 P θ σ i := by
  simp only [z1, z0]
  ring

/-- Nosal and Rocheteau (2011), Ch 11, (11.50), p. 311: if the `ν = 1` monetary equilibrium exists
(`z₁ > 0`), `σ(1 − θ) S'(z₀)(p₁ + κ)A < ψ₁` (strict concavity of `S`; `S'(z₀) = S'` at
`q₁`). -/
theorem ineq_1150 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hir : i < r) (hκ : 0 < κ) (hA : 0 < A) (hW : 0 < σ * θ - i * (1 - θ))
    (hz : 0 < z1 P θ σ r κ A i) :
    σ * (1 - θ) * liq P θ (qProp P θ σ i) * ((p1 κ r i + κ) * A) < psi1 P θ σ r κ A i := by
  have hr : 0 < r := hi.trans hir
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hzm := zP_mem (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
  have hpk : 0 < p1 κ r i + κ := by linarith [pstar_lt_p1 hr hκ hi hir, div_pos hκ hr]
  have he := z1_add_eq_z0 P θ σ r κ A i
  simp only [z0] at he
  have hlt : z1 P θ σ r κ A i < zP P θ (qProp P θ σ i) := by nlinarith [mul_pos hpk hA]
  have hstrict := S_lt_tangent hS h0 h1.le (Ω := zP P θ (qProp P θ σ i))
    (Ω' := z1 P θ σ r κ A i) ⟨hz.trans hlt, hzm.2⟩ ⟨hz.le, hlt.le.trans hzm.2⟩ hlt.ne
  have hq := qP_zP (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
  have hS0 : S P θ (zP P θ (qProp P θ σ i)) = P.surplus (qProp P θ σ i) := by rw [S, hq]
  rw [hq, hS0] at hstrict
  have hsub : z1 P θ σ r κ A i - zP P θ (qProp P θ σ i) = -((p1 κ r i + κ) * A) := by linarith
  rw [hsub] at hstrict
  have hc : 0 < σ * (1 - θ) := mul_pos hσ (by linarith)
  have := mul_lt_mul_of_pos_left
    (show liq P θ (qProp P θ σ i) * ((p1 κ r i + κ) * A) <
      P.surplus (qProp P θ σ i) - S P θ (z1 P θ σ r κ A i) by linarith) hc
  simp only [psi1, qu1]
  rw [S] at this
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, (11.51), p. 311: `ψ₀ < σ(1 − θ) S'(z₀)(p* + κ)A`. -/
theorem ineq_1151 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hW : 0 < σ * θ - i * (1 - θ)) (hpk : 0 < (κ / r + κ) * A) :
    psi0 P θ σ r κ A i < σ * (1 - θ) * liq P θ (qProp P θ σ i) * ((κ / r + κ) * A) := by
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hzm := zP_mem (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
  have hwlt := zP_qProp_lt (P := P) (σ := σ) hS h0 h1.le hi hW
  have hz0 : 0 < zP P θ (qProp P θ σ i) := by
    have := zP_strictMonoOn (P := P) h0.le h1.le (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hm.1.le) hm.1
    rwa [zP_zero] at this
  set z₀ := zP P θ (qProp P θ σ i) with hz₀
  set h := (κ / r + κ) * A with hh
  set w := zP P θ P.qstar
  set y := min (z₀ + h) w with hy
  have hy1 : z₀ < y := lt_min (by linarith) hwlt
  have hy2 : y ≤ w := min_le_right _ _
  have hy3 : y ≤ z₀ + h := min_le_left _ _
  have hSy : S P θ (z₀ + h) = S P θ y := (S_surplusShape (P := P) h0 h1.le).eq_min
  have hstrict := S_lt_tangent hS h0 h1.le (Ω := z₀) (Ω' := y) ⟨hz0, hzm.2⟩
    ⟨hz0.le.trans hy1.le, hy2⟩ hy1.ne'
  have hq := qP_zP (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
  rw [hz₀, hq] at hstrict
  rw [← hz₀] at hstrict
  have hD := liq_pos (P := P) hS h0 h1.le hm.1 hm.2
  have hDh := mul_le_mul_of_nonneg_left (show y - z₀ ≤ h by linarith) hD.le
  have hS0 : S P θ z₀ = P.surplus (qProp P θ σ i) := by rw [S, hz₀, hq]
  have hc : 0 < σ * (1 - θ) := mul_pos hσ (by linarith)
  have key : P.surplus (q0 P θ σ r κ A i) - P.surplus (qProp P θ σ i) <
      liq P θ (qProp P θ σ i) * h := by
    have e : P.surplus (q0 P θ σ r κ A i) = S P θ (z₀ + h) := rfl
    rw [e, hSy, ← hS0]
    linarith
  have := mul_lt_mul_of_pos_left key hc
  simp only [psi0]
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: "conditions (11.50) and (11.51) imply that
`ψ₀ < ψ₁`" whenever the `ν = 1` monetary equilibrium exists. -/
theorem psi0_lt_psi1 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hir : i < r) (hκ : 0 < κ) (hA : 0 < A) (hW : 0 < σ * θ - i * (1 - θ))
    (hz : 0 < z1 P θ σ r κ A i) : psi0 P θ σ r κ A i < psi1 P θ σ r κ A i := by
  have hr : 0 < r := hi.trans hir
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hpk : 0 < (κ / r + κ) * A := by have := div_pos hκ hr; positivity
  have h50 := ineq_1150 hS h0 h1 hσ hi hir hκ hA hW hz
  have h51 := ineq_1151 (r := r) (κ := κ) (A := A) hS h0 h1 hσ hi hW hpk
  have hD := liq_pos (P := P) hS h0 h1.le hm.1 hm.2
  have hc : 0 ≤ σ * (1 - θ) * liq P θ (qProp P θ σ i) :=
    (mul_pos (mul_pos hσ (by linarith)) hD).le
  have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith [pstar_lt_p1 hr hκ hi hir] : κ / r + κ ≤ p1 κ r i + κ) hA.le) hc
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 310–311: "if a monetary equilibrium exists with
`ν = 1`, and `ψ ∈ [ψ₀, ψ₁]`, then there is also a monetary equilibrium with `ν = 0` and
`p = p*`": both equilibria exist (and differ: `p₁ ≠ p*`). -/
theorem multiple_equilibria (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A ψ : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hir : i < r) (hκ : 0 < κ) (hA : 0 < A)
    (hW : 0 < σ * θ - i * (1 - θ)) (hz : 0 < z1 P θ σ r κ A i)
    (hψ : ψ ∈ Set.Icc (psi0 P θ σ r κ A i) (psi1 P θ σ r κ A i)) :
    IsEquilibrium P θ σ i r κ A ψ (qProp P θ σ i) (qu1 P θ σ r κ A i) (z1 P θ σ r κ A i)
      (p1 κ r i) 1 ∧
    IsEquilibrium P θ σ i r κ A ψ (q0 P θ σ r κ A i) (qProp P θ σ i) (z0 P θ σ i) (κ / r) 0 ∧
    p1 κ r i ≠ κ / r :=
  ⟨(isEquilibrium_one_iff hS h0 h1.le hσ hi hir hκ hA.le hW hz).mpr hψ.2,
    (isEquilibrium_zero_iff hS h0 h1.le hσ hi hW).mpr hψ.1,
    (pstar_lt_p1 (hi.trans hir) hκ hi hir).ne'⟩

/-! ### The two special cases (pp. 311–312) -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S` is continuous. -/
theorem S_continuous (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Continuous (S P θ) :=
  P.surplus_continuousOn.comp_continuous (qP_continuous h0 h1)
    fun z => Set.mem_Ici.mpr (qP_mem θ z).1

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (first special case, **corrected**): as `i → 0`,
the deviant uninformed seller's output `q₁ᵘ = ω⁻¹(z₁)` tends to
`ω⁻¹[ω(q*) − (p* + κ)A]`. -/
theorem tendsto_qu1 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hr : 0 < r) :
    Tendsto (qu1 P θ σ r κ A) (𝓝[>] 0)
      (𝓝 (qP P θ (zP P θ P.qstar - (κ / r + κ) * A))) :=
  ((qP_continuous (P := P) h0.le h1).tendsto _).comp (tendsto_z1_zero hS h0 hσ hr)

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (first special case): as `i → 0`,
`ψ₁ → σ(1 − θ){[u(q*) − c(q*)] − [u(q̂) − c(q̂)]}`, `q̂ = ω⁻¹[ω(q*) − (p* + κ)A]`. -/
theorem tendsto_psi1 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hr : 0 < r) :
    Tendsto (psi1 P θ σ r κ A) (𝓝[>] 0)
      (𝓝 (σ * (1 - θ) * (P.surplus P.qstar - S P θ (zP P θ P.qstar - (κ / r + κ) * A)))) :=
  (((surplus_continuousAt_qstar (P := P)).tendsto.comp (tendsto_qProp hS h0 hσ)).sub
    (((S_continuous (P := P) h0.le h1).tendsto _).comp
      (tendsto_z1_zero (A := A) (κ := κ) hS h0 hσ hr))).const_mul (σ * (1 - θ))

/-- Nosal and Rocheteau (2011), Ch 11, p. 311, first special case (`i` close to `0`,
`(p* + κ)A < ω(q*)`): `q₁ → q*`, `q₁ᵘ → q̂ = ω⁻¹[ω(q*) − (p* + κ)A] < q*`, `ψ₀ → 0` and
`ψ₁ → σ(1 − θ){[u(q*) − c(q*)] − [u(q̂) − c(q̂)]} > 0`: "if the cost of acquiring information is
sufficiently small, then there are multiple equilibria". -/
theorem special_case_one (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hr : 0 < r) (hpk : 0 < (κ / r + κ) * A) (hlow : (κ / r + κ) * A < zP P θ P.qstar) :
    Tendsto (fun i => qProp P θ σ i) (𝓝[>] 0) (𝓝 P.qstar) ∧
    Tendsto (qu1 P θ σ r κ A) (𝓝[>] 0) (𝓝 (qP P θ (zP P θ P.qstar - (κ / r + κ) * A))) ∧
    qP P θ (zP P θ P.qstar - (κ / r + κ) * A) < P.qstar ∧
    Tendsto (psi0 P θ σ r κ A) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (psi1 P θ σ r κ A) (𝓝[>] 0)
      (𝓝 (σ * (1 - θ) * (P.surplus P.qstar - S P θ (zP P θ P.qstar - (κ / r + κ) * A)))) ∧
    0 < σ * (1 - θ) * (P.surplus P.qstar - S P θ (zP P θ P.qstar - (κ / r + κ) * A)) := by
  have hw := zP_qstar_pos (P := P) h0.le h1.le
  have hmem : zP P θ P.qstar - (κ / r + κ) * A ∈ Set.Icc 0 (zP P θ P.qstar) :=
    ⟨by linarith, by linarith⟩
  have hlt : zP P θ P.qstar - (κ / r + κ) * A < zP P θ P.qstar := by linarith
  have hq := qP_strictMonoOn (P := P) h0.le h1.le hmem ⟨hw.le, le_rfl⟩ hlt
  rw [qP_of_le h0.le h1.le le_rfl] at hq
  have hs := S_strictMonoOn (P := P) h0 h1.le hmem ⟨hw.le, le_rfl⟩ hlt
  rw [S_of_le h0.le h1.le le_rfl] at hs
  exact ⟨tendsto_qProp hS h0 hσ, tendsto_qu1 hS h0 h1.le hσ hr, hq,
    tendsto_psi0 hS h0 h1.le hσ hpk.le, tendsto_psi1 hS h0 h1.le hσ hr,
    mul_pos (mul_pos hσ (by linarith)) (by linarith)⟩

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (**printed error**: "`q₁ᵘ = ω⁻¹[(p* + κ)A]`"):
counterexample with `u = 2√q`, `c = q`, `θ = 1/2`, `σ = r = κ = 1`, `A = 1/4`
(`ω(q*) = 3/2`, `(p* + κ)A = 1/2`): `q₁ᵘ → ω⁻¹(1)`, which differs from the printed
`ω⁻¹(1/2)`. -/
theorem printed_qu1_limit_wrong :
    Tendsto (qu1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 4)) (𝓝[>] 0)
      (𝓝 (qP Examples.sqrtLinear (1 / 2) 1)) ∧
    qP Examples.sqrtLinear (1 / 2) 1 ≠ qP Examples.sqrtLinear (1 / 2) ((1 / 1 + 1) * (1 / 4)) := by
  have hw : zP Examples.sqrtLinear (1 / 2) Examples.sqrtLinear.qstar = 3 / 2 := by
    rw [Examples.sqrtLinear_qstar]
    change (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * (2 * Real.sqrt 1) = 3 / 2
    rw [Real.sqrt_one]
    norm_num
  have ht := tendsto_qu1 (P := Examples.sqrtLinear) (θ := 1 / 2) (σ := 1) (r := 1) (κ := 1)
    (A := 1 / 4) Examples.sqrtLinear_smooth (by norm_num) (by norm_num) one_pos one_pos
  rw [hw, show (3 / 2 : ℝ) - (1 / 1 + 1) * (1 / 4) = 1 by norm_num] at ht
  refine ⟨ht, ?_⟩
  have hmono := qP_strictMonoOn (P := Examples.sqrtLinear) (θ := 1 / 2) (by norm_num)
    (by norm_num)
  rw [hw] at hmono
  have := hmono (a := (1 / 1 + 1) * (1 / 4)) (b := 1) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact this.ne'

/-- Nosal and Rocheteau (2011), Ch 11, p. 312, second special case (`(p* + κ)A ≥ ω(q*)`): the
equilibrium with informed sellers has `q₁ = q*`, `q₁ᵘ = 0` and threshold
`ψ₁ = σ(1 − θ)[u(q*) − c(q*)]`; the monetary equilibrium with uninformed sellers has `q₀ = q*`
and `ψ₀ = σ(1 − θ){[u(q*) − c(q*)] − [u(q₀ᵘ) − c(q₀ᵘ)]} < ψ₁` (as `q₀ᵘ > 0`), so both exist for
every `ψ ∈ [ψ₀, ψ₁]`. -/
theorem special_case_two (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hW : 0 < σ * θ - i * (1 - θ))
    (hhigh : zP P θ P.qstar ≤ (κ / r + κ) * A) :
    q0 P θ σ r κ A i = P.qstar ∧
    psi0 P θ σ r κ A i = σ * (1 - θ) * (P.surplus P.qstar - P.surplus (qProp P θ σ i)) ∧
    psi0 P θ σ r κ A i < σ * (1 - θ) * P.surplus P.qstar ∧
    ∀ ψ ∈ Set.Icc (psi0 P θ σ r κ A i) (σ * (1 - θ) * P.surplus P.qstar),
      IsEquilibrium P θ σ i r κ A ψ P.qstar 0 0 (κ / r) 1 ∧
      IsEquilibrium P θ σ i r κ A ψ (q0 P θ σ r κ A i) (qProp P θ σ i) (z0 P θ σ i)
        (κ / r) 0 := by
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hzm := zP_mem (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
  have hq0 : q0 P θ σ r κ A i = P.qstar := by
    simp only [q0, z0]
    exact qP_of_le h0.le h1.le (by linarith [hzm.1])
  have hpsi : psi0 P θ σ r κ A i =
      σ * (1 - θ) * (P.surplus P.qstar - P.surplus (qProp P θ σ i)) := by
    simp only [psi0, hq0]
  have hpos := P.surplus_pos hm.1 (hm.2.trans P.qstar_lt_qbar)
  have hlt : psi0 P θ σ r κ A i < σ * (1 - θ) * P.surplus P.qstar := by
    rw [hpsi]
    have := mul_pos (mul_pos hσ (by linarith : (0 : ℝ) < 1 - θ)) hpos
    nlinarith
  refine ⟨hq0, hpsi, hlt, fun ψ hψ => ⟨?_, ?_⟩⟩
  · exact (isEquilibrium_one_satiated_iff h0 h1.le hσ.le hi.le hhigh).mpr hψ.2
  · exact (isEquilibrium_zero_iff hS h0 h1.le hσ hi hW).mpr hψ.1

/-! ### Instances (non-vacuity) -/

/-- Nosal and Rocheteau (2011), Ch 11, pp. 308–311 (non-vacuity of `IsEquilibrium`): with
`u = 2√q`, `c = q`, `θ = 1/2`, `σ = 1`, `i = 1/2`, `r = κ = 1` and `A = 1/18`, `q₁ = 1/9`,
`p₁ = 3`, `z₁ = 1/6 > 0`, and at `ψ = ψ₁` both the equilibrium with informed sellers and the
one with uninformed sellers exist. -/
theorem equilibria_sqrtLinear :
    z1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2) = 1 / 6 ∧
    IsEquilibrium Examples.sqrtLinear (1 / 2) 1 (1 / 2) 1 1 (1 / 18)
      (psi1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2)) (1 / 9)
      (qu1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2)) (1 / 6) 3 1 ∧
    IsEquilibrium Examples.sqrtLinear (1 / 2) 1 (1 / 2) 1 1 (1 / 18)
      (psi1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2))
      (q0 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2)) (1 / 9)
      (z0 Examples.sqrtLinear (1 / 2) 1 (1 / 2)) (1 / 1) 0 := by
  have hq : qProp Examples.sqrtLinear (1 / 2) 1 (1 / 2) = 1 / 9 := qProp_sqrtLinear_half
  have hzq : zP Examples.sqrtLinear (1 / 2) (1 / 9) = 7 / 18 := by
    change (1 / 2 : ℝ) * (1 / 9) + (1 - 1 / 2) * (2 * Real.sqrt (1 / 9)) = 7 / 18
    rw [sqrt_one_ninth]
    norm_num
  have hp : p1 1 1 (1 / 2) = 3 := by norm_num [p1]
  have hz : z1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2) = 1 / 6 := by
    simp only [z1, hq, hzq, hp]
    norm_num
  obtain ⟨e1, e0, -⟩ := multiple_equilibria (P := Examples.sqrtLinear) (θ := 1 / 2) (σ := 1)
    (i := 1 / 2) (r := 1) (κ := 1) (A := 1 / 18)
    (ψ := psi1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2)) Examples.sqrtLinear_smooth
    (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by rw [hz]; norm_num)
    ⟨(psi0_lt_psi1 Examples.sqrtLinear_smooth (by norm_num) (by norm_num) one_pos (by norm_num)
      (by norm_num) one_pos (by norm_num) (by norm_num) (by rw [hz]; norm_num)).le, le_rfl⟩
  rw [hq, hz, hp] at e1
  rw [hq] at e0
  exact ⟨hz, e1, e0⟩

/-- Nosal and Rocheteau (2011), Ch 11, p. 309 (non-vacuity of `exists_ibar`): with `u = 2√q`,
`c = q`, `θ = 1/2`, `σ = r = κ = 1` and `A = 1/18` there is `ī ∈ (0, 1)` with `z₁ > 0` iff
`i < ī`. -/
theorem exists_ibar_sqrtLinear :
    ∃ ib ∈ Set.Ioo (0 : ℝ) 1, z1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) ib = 0 ∧
      ∀ i ∈ Set.Ioo (0 : ℝ) 1, (0 < z1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) i ↔ i < ib) := by
  have hw : zP Examples.sqrtLinear (1 / 2) Examples.sqrtLinear.qstar = 3 / 2 := by
    rw [Examples.sqrtLinear_qstar]
    change (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * (2 * Real.sqrt 1) = 3 / 2
    rw [Real.sqrt_one]
    norm_num
  exact exists_ibar Examples.sqrtLinear_smooth sqrtLinear_C2 (by norm_num) (by norm_num) one_pos
    one_pos one_pos (by norm_num) (by norm_num) (by rw [hw]; norm_num)

end NosalRocheteau.AssetPrices.Recognizability
