/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.SteadyState
import NREnvironment.Env

/-!
# Recognizability of money: counterfeiting

Nosal and Rocheteau (2011), Chapter 5, Section 5.3, pp. 115–119, eqs. (5.28)–(5.38) (T5.14).

Buyers can counterfeit at a fixed cost `k`; there are no search frictions (`σ = 1`) and buyers
make take-it-or-leave-it offers `(q, d)`; write `y = φ d` for the real transfer and
`r = β⁻¹ − 1`.

* (5.28)–(5.30): accumulating genuine money is (weakly) better than counterfeiting iff
  `φ d ≤ k` (`counterfeit_le_genuine_iff`).
* (5.31)–(5.33): the offer maximises `−(1 − β) φ d + β [u(q) − φ d]` (`offerObj`) subject to the
  seller's participation `c(q) ≤ φ d` and the no-counterfeiting constraint `φ d ≤ k`
  (`CFeas`). The maximiser exists and is unique for every `k ≥ 0` (`cOffer_isMaxOn`,
  `isMaxOn_iff`): with `q_{r}` the solution of (5.34), `u'(q_{r})/c'(q_{r}) = 1 + r`
  (`ratio_qr`), and the threshold `k̄ = c(q_{r})` (`kbar`), it is `(q_{r}, c(q_{r}))`
  ((5.34)–(5.35)) if `k ≥ k̄` and `(c⁻¹(k), k)` ((5.36)–(5.37)) if `k < k̄`.
* (5.38): `k̄` is the unique `k > 0` with `u'(c⁻¹(k))/c'(c⁻¹(k)) = 1 + r` (`eq_538_iff`); at `k̄`
  the two regimes agree (`cinv_kbar`).
* Equilibrium (`d = M`): `q = min(q_{r}, c⁻¹(k))` (`cq_eq_min`), `φ = k/M` below `k̄`
  (`cphi_of_lt`); `q` and `φ` strictly increase in `k` on `[0, k̄]` and are constant above
  (`cq_strictMonoOn`, `cphi_strictMonoOn`, `cq_of_le`, `cphi_of_le`). A monetary equilibrium
  exists for every `k > 0`, with no counterfeiting (`exists_monetary`). For `u = 2√q`, `c = q`:
  `q_{r} = k̄ = (1/(1 + r))²` (`sqrtLinear_kbar`).
-/

namespace NosalRocheteau.PropertiesOfMoney.Counterfeiting

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-- Nosal and Rocheteau (2011), p. 116, eq. (5.28): lifetime utility of a buyer who accumulates
`d` units of genuine money at price `φ` and trades `q` (`Wb0 = W^b(0)`). -/
def genuineValue (β φ d uq Wb0 : ℝ) : ℝ := -φ * d + β * (uq + Wb0)

/-- Nosal and Rocheteau (2011), p. 116, eq. (5.29): lifetime utility of a buyer who instead
counterfeits `d` units at the fixed cost `k`. -/
def counterfeitValue (β k uq Wb0 : ℝ) : ℝ := -k + β * (uq + Wb0)

/-- Nosal and Rocheteau (2011), p. 117, eq. (5.30): genuine money is (weakly) preferred to
counterfeiting iff `φ d ≤ k`. -/
theorem counterfeit_le_genuine_iff {β φ d k uq Wb0 : ℝ} :
    counterfeitValue β k uq Wb0 ≤ genuineValue β φ d uq Wb0 ↔ φ * d ≤ k := by
  unfold counterfeitValue genuineValue
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 117, eq. (5.31): the buyer's objective
`−(1 − β) φ d + β [u(q) − φ d]` in terms of `q` and `y = φ d`. -/
def offerObj (P : DMPrefs) (β q y : ℝ) : ℝ := -(1 - β) * y + β * (P.u q - y)

/-- Nosal and Rocheteau (2011), p. 117, eqs. (5.32)–(5.33): offers `(q, y)`, `y = φ d`, that the
seller accepts, `c(q) ≤ y`, and that do not invite counterfeiting, `y ≤ k`. -/
def CFeas (P : DMPrefs) (k : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ P.c p.1 ≤ p.2 ∧ p.2 ≤ k}

/-- Nosal and Rocheteau (2011), p. 118, eq. (5.34): `q_{r}`, the solution of `u'(q)/c'(q) = 1 + r`
(the Chapter 4 money-demand quantity with `σ = 1`, `i = r`; equal to `SteadyState.qss P 1 r`). -/
noncomputable def qr (P : DMPrefs) (β : ℝ) : ℝ := qD P 1 (Env.rate β)

/-- Nosal and Rocheteau (2011), p. 118, eq. (5.38): the critical counterfeiting cost
`k̄ = c(q_{r})`. -/
noncomputable def kbar (P : DMPrefs) (β : ℝ) : ℝ := P.c (qr P β)

/-- Nosal and Rocheteau (2011), pp. 117–118, eqs. (5.34)–(5.37): the buyer's offer `(q, φ d)`:
`(q_{r}, c(q_{r}))` if `k ≥ k̄`, `(c⁻¹(k), k)` if `k < k̄`. -/
noncomputable def cOffer (P : DMPrefs) (β k : ℝ) : ℝ × ℝ :=
  if kbar P β ≤ k then (qr P β, kbar P β) else (P.cinv k, k)

variable {P : DMPrefs} {β : ℝ}

/-- Nosal and Rocheteau (2011), p. 117: the objective (5.31) is `β u(q) − φ d`. -/
theorem offerObj_eq (q y : ℝ) : offerObj P β q y = β * P.u q - y := by
  unfold offerObj
  ring

/-- Nosal and Rocheteau (2011), p. 117: `1 − β = β r` with `r = β⁻¹ − 1`. -/
theorem one_sub_beta (hβ0 : 0 < β) : 1 - β = β * Env.rate β := by
  rw [Env.rate]
  field_simp

/-- Nosal and Rocheteau (2011), p. 118, eq. (5.34): `0 < q_{r} < q*`. -/
theorem qr_mem (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) : qr P β ∈ Set.Ioo 0 P.qstar :=
  (qD_mem hS one_pos (Env.rate_pos hβ0 hβ1)).1

/-- Nosal and Rocheteau (2011), p. 118, eq. (5.34): `u'(q_{r})/c'(q_{r}) = 1 + r`. -/
theorem ratio_qr (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ratio P (qr P β) = 1 + Env.rate β := by
  rw [qr, ratio_qD hS one_pos (Env.rate_pos hβ0 hβ1), div_one]

/-- Nosal and Rocheteau (2011), p. 118, eq. (5.34): `q_{r}` is the unique positive solution of
`u'(q)/c'(q) = 1 + r`. -/
theorem eq_qr_iff (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {q : ℝ} (hq : 0 < q) :
    ratio P q = 1 + Env.rate β ↔ q = qr P β := by
  rw [qr, ← eq_qD_iff hS one_pos (Env.rate_pos hβ0 hβ1) hq, div_one]

/-- Nosal and Rocheteau (2011), p. 118: `0 < k̄ < c(q*)`. -/
theorem kbar_mem (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < kbar P β ∧ kbar P β < P.c P.qstar := by
  have h := qr_mem (P := P) hS hβ0 hβ1
  exact ⟨P.c_pos h.1, P.c_strictMonoOn (Set.mem_Ici.mpr h.1.le)
    (Set.mem_Ici.mpr P.qstar_pos.le) h.2⟩

/-- Nosal and Rocheteau (2011), p. 118: `c⁻¹(k̄) = q_{r}` (the solutions of (5.34) and (5.36)
coincide at `k̄`). -/
theorem cinv_kbar (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) : P.cinv (kbar P β) = qr P β :=
  P.cinv_c (qr_mem hS hβ0 hβ1).1.le

/-- Nosal and Rocheteau (2011), p. 118, eq. (5.38): `k̄` is the unique `k > 0` with
`u'(c⁻¹(k))/c'(c⁻¹(k)) = 1 + r`. -/
theorem eq_538_iff (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : 0 < k) :
    ratio P (P.cinv k) = 1 + Env.rate β ↔ k = kbar P β := by
  rw [eq_qr_iff hS hβ0 hβ1 (P.cinv_pos hk)]
  constructor
  · intro h
    rw [kbar, ← h, P.c_cinv hk.le]
  · intro h
    rw [h, cinv_kbar hS hβ0 hβ1]

/-- Nosal and Rocheteau (2011), p. 118: `u ∘ c⁻¹(y) − y` never exceeds the take-it-or-leave-it
surplus `S(y)`. -/
theorem g_le_tS {y : ℝ} (hy : 0 ≤ y) : g P y ≤ tS P y := by
  rcases le_total y (P.c P.qstar) with h | h
  · rw [tS_eq_g hy h]
  · rw [tS_of_le h]
    exact g_le hy

/-- Nosal and Rocheteau (2011), p. 117: every accepted offer gives at most `β` times the
money-demand objective `−r y + S(y)` at `y = φ d`. -/
theorem offerObj_le (hβ0 : 0 < β) {q y : ℝ} (hq : 0 ≤ q) (hcy : P.c q ≤ y) :
    offerObj P β q y ≤ β * P.u (P.cinv y) - y ∧
      β * P.u (P.cinv y) - y ≤ β * demandObj (tS P) 1 (Env.rate β) y := by
  have hy : 0 ≤ y := (P.c_nonneg hq).trans hcy
  have hqc : q ≤ P.cinv y := by
    rw [← P.cinv_c hq]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq)) (Set.mem_Ici.mpr hy)
      hcy
  have hu := P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg y))
    hqc
  have hg := g_le_tS (P := P) hy
  have hb := one_sub_beta hβ0
  refine ⟨?_, ?_⟩
  · rw [offerObj_eq]
    nlinarith
  · unfold demandObj
    unfold g at hg
    nlinarith

/-- Nosal and Rocheteau (2011), p. 118: for `0 ≤ y ≤ c(q*)`, the offer `(c⁻¹(y), y)` attains `β`
times the money-demand objective. -/
theorem offerObj_cinv (hβ0 : 0 < β) {y : ℝ} (hy : 0 ≤ y) (hyq : y ≤ P.c P.qstar) :
    offerObj P β (P.cinv y) y = β * demandObj (tS P) 1 (Env.rate β) y := by
  have hb := one_sub_beta hβ0
  rw [offerObj_eq, demandObj, tS_eq_g hy hyq, g]
  linear_combination (-y) * hb

/-- Nosal and Rocheteau (2011), p. 118: if an accepted offer attains `β` times the money-demand
objective, the seller is held to his participation constraint, `q = c⁻¹(y)`. -/
theorem eq_cinv_of_eq (hβ0 : 0 < β) {q y : ℝ} (hq : 0 ≤ q) (hcy : P.c q ≤ y)
    (h : β * demandObj (tS P) 1 (Env.rate β) y ≤ offerObj P β q y) : q = P.cinv y := by
  obtain ⟨h1, h2⟩ := offerObj_le hβ0 hq hcy
  have hy : 0 ≤ y := (P.c_nonneg hq).trans hcy
  have hqc : q ≤ P.cinv y := by
    rw [← P.cinv_c hq]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq)) (Set.mem_Ici.mpr hy)
      hcy
  rw [offerObj_eq] at h1 h
  have hu : P.u (P.cinv y) ≤ P.u q := by
    have : β * P.u (P.cinv y) ≤ β * P.u q := by linarith
    exact le_of_mul_le_mul_left this hβ0
  by_contra hne
  have := P.u_strictMonoOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg y))
    (lt_of_le_of_ne hqc hne)
  linarith

/-- Nosal and Rocheteau (2011), p. 118: the money-demand objective is maximised on `[0, ∞)` exactly
at `k̄ = c(q_{r})`. -/
theorem demand_isMaxOn_iff (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {y : ℝ} (hy : 0 ≤ y) :
    IsMaxOn (demandObj (tS P) 1 (Env.rate β)) (Set.Ici 0) y ↔ y = kbar P β :=
  tioli_isMaxOn_iff hS one_pos (Env.rate_pos hβ0 hβ1) hy

/-- Nosal and Rocheteau (2011), p. 118, Fig. 5.6: the money-demand objective is strictly increasing
on `[0, k̄]`. -/
theorem demand_strictMonoOn (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (demandObj (tS P) 1 (Env.rate β))
      {x | x ∈ Set.Icc 0 (P.c P.qstar) ∧ x ≤ kbar P β} := by
  have hk := kbar_mem (P := P) hS hβ0 hβ1
  have hmax := (demand_isMaxOn_iff (P := P) hS hβ0 hβ1 hk.1.le).mpr rfl
  exact strictMonoOn_of_isMaxOn_strictConcave
    (demandObj_strictConcaveOn tS_demandShape one_pos)
    (fun z hz => hmax (Set.mem_Ici.mpr hz.1)) ⟨hk.1.le, hk.2.le⟩

/-- Nosal and Rocheteau (2011), pp. 117–118, eqs. (5.31)–(5.37) (T5.14): for `k ≥ 0` the offer
`cOffer` is accepted, does not invite counterfeiting, and maximises (5.31) subject to
(5.32)–(5.33). -/
theorem cOffer_isMaxOn (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : 0 ≤ k) :
    cOffer P β k ∈ CFeas P k ∧
      IsMaxOn (fun p : ℝ × ℝ => offerObj P β p.1 p.2) (CFeas P k) (cOffer P β k) := by
  have hkb := kbar_mem (P := P) hS hβ0 hβ1
  have hq := qr_mem (P := P) hS hβ0 hβ1
  by_cases hle : kbar P β ≤ k
  · simp only [cOffer, hle, ↓reduceIte]
    refine ⟨⟨hq.1.le, le_rfl, hle⟩, fun p hp => ?_⟩
    change offerObj P β p.1 p.2 ≤ offerObj P β (qr P β) (kbar P β)
    obtain ⟨h1, h2⟩ := offerObj_le hβ0 hp.1 hp.2.1
    have hmax := (demand_isMaxOn_iff (P := P) hS hβ0 hβ1 hkb.1.le).mpr rfl
    have h3 := hmax (Set.mem_Ici.mpr ((P.c_nonneg hp.1).trans hp.2.1))
    rw [← cinv_kbar hS hβ0 hβ1, offerObj_cinv hβ0 hkb.1.le hkb.2.le]
    have : β * demandObj (tS P) 1 (Env.rate β) p.2 ≤
        β * demandObj (tS P) 1 (Env.rate β) (kbar P β) := mul_le_mul_of_nonneg_left h3 hβ0.le
    linarith
  · push Not at hle
    simp only [cOffer, not_le.mpr hle, ↓reduceIte]
    refine ⟨⟨P.cinv_nonneg k, (P.c_cinv hk).le, le_rfl⟩, fun p hp => ?_⟩
    change offerObj P β p.1 p.2 ≤ offerObj P β (P.cinv k) k
    obtain ⟨h1, h2⟩ := offerObj_le hβ0 hp.1 hp.2.1
    have hy : 0 ≤ p.2 := (P.c_nonneg hp.1).trans hp.2.1
    have hkq : k ≤ P.c P.qstar := (hle.trans hkb.2).le
    have h3 := (demand_strictMonoOn (P := P) hS hβ0 hβ1).monotoneOn
      ⟨⟨hy, hp.2.2.trans hkq⟩, hp.2.2.trans hle.le⟩ ⟨⟨hk, hkq⟩, hle.le⟩ hp.2.2
    rw [offerObj_cinv hβ0 hk hkq]
    have : β * demandObj (tS P) 1 (Env.rate β) p.2 ≤ β * demandObj (tS P) 1 (Env.rate β) k :=
      mul_le_mul_of_nonneg_left h3 hβ0.le
    linarith

/-- Nosal and Rocheteau (2011), pp. 117–118, eqs. (5.31)–(5.37) (T5.14): the maximiser of (5.31)
subject to (5.32)–(5.33) is unique. -/
theorem cOffer_unique (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : 0 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ CFeas P k)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => offerObj P β p.1 p.2) (CFeas P k) p) :
    p = cOffer P β k := by
  have hkb := kbar_mem (P := P) hS hβ0 hβ1
  obtain ⟨hcf, -⟩ := cOffer_isMaxOn (P := P) hS hβ0 hβ1 hk
  have hge : offerObj P β (cOffer P β k).1 (cOffer P β k).2 ≤ offerObj P β p.1 p.2 := hmax hcf
  obtain ⟨h1, h2⟩ := offerObj_le hβ0 hp.1 hp.2.1
  have hy : 0 ≤ p.2 := (P.c_nonneg hp.1).trans hp.2.1
  by_cases hle : kbar P β ≤ k
  · simp only [cOffer, hle, ↓reduceIte] at hge ⊢
    rw [← cinv_kbar hS hβ0 hβ1, offerObj_cinv hβ0 hkb.1.le hkb.2.le] at hge
    have hmaxD := (demand_isMaxOn_iff (P := P) hS hβ0 hβ1 hkb.1.le).mpr rfl
    have hD : demandObj (tS P) 1 (Env.rate β) (kbar P β) ≤
        demandObj (tS P) 1 (Env.rate β) p.2 := by
      have : β * demandObj (tS P) 1 (Env.rate β) (kbar P β) ≤
          β * demandObj (tS P) 1 (Env.rate β) p.2 := by linarith
      exact le_of_mul_le_mul_left this hβ0
    have hpmax : IsMaxOn (demandObj (tS P) 1 (Env.rate β)) (Set.Ici 0) p.2 :=
      fun z hz => (hmaxD hz).trans hD
    have hp2 := (demand_isMaxOn_iff (P := P) hS hβ0 hβ1 hy).mp hpmax
    have hp1 : p.1 = P.cinv p.2 := by
      refine eq_cinv_of_eq hβ0 hp.1 hp.2.1 ?_
      rw [hp2] at hge ⊢
      exact hge
    exact Prod.ext (by rw [hp1, hp2, cinv_kbar hS hβ0 hβ1]) hp2
  · push Not at hle
    simp only [cOffer, not_le.mpr hle, ↓reduceIte] at hge ⊢
    have hkq : k ≤ P.c P.qstar := (hle.trans hkb.2).le
    rw [offerObj_cinv hβ0 hk hkq] at hge
    have hp2 : p.2 = k := by
      by_contra hne
      have hlt : p.2 < k := lt_of_le_of_ne hp.2.2 hne
      have h3 := (demand_strictMonoOn (P := P) hS hβ0 hβ1)
        ⟨⟨hy, hp.2.2.trans hkq⟩, hp.2.2.trans hle.le⟩ ⟨⟨hk, hkq⟩, hle.le⟩ hlt
      have : β * demandObj (tS P) 1 (Env.rate β) p.2 < β * demandObj (tS P) 1 (Env.rate β) k :=
        mul_lt_mul_of_pos_left h3 hβ0
      linarith
    have hp1 : p.1 = P.cinv p.2 := by
      refine eq_cinv_of_eq hβ0 hp.1 hp.2.1 ?_
      rw [hp2] at hge ⊢
      exact hge
    exact Prod.ext (by rw [hp1, hp2]) hp2

/-- Nosal and Rocheteau (2011), pp. 117–118 (T5.14): an accepted, counterfeiting-proof offer solves
(5.31)–(5.33) iff it is `cOffer`. -/
theorem isMaxOn_iff (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : 0 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ CFeas P k) :
    IsMaxOn (fun p : ℝ × ℝ => offerObj P β p.1 p.2) (CFeas P k) p ↔ p = cOffer P β k :=
  ⟨cOffer_unique hS hβ0 hβ1 hk hp, fun h => h ▸ (cOffer_isMaxOn hS hβ0 hβ1 hk).2⟩

/-- Nosal and Rocheteau (2011), p. 118, eqs. (5.34)–(5.35): if `k ≥ k̄` the constraint (5.33) does
not bind: `q = q_{r}` with `u'(q)/c'(q) = 1 + r`, and `φ d = c(q)`. -/
theorem cOffer_of_le (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : kbar P β ≤ k) :
    ratio P (cOffer P β k).1 = 1 + Env.rate β ∧ (cOffer P β k).2 = P.c (cOffer P β k).1 := by
  simp only [cOffer, hk, ↓reduceIte]
  exact ⟨ratio_qr hS hβ0 hβ1, rfl⟩

/-- Nosal and Rocheteau (2011), p. 118, eqs. (5.36)–(5.37): if `k < k̄` the constraint (5.33)
binds: `q = c⁻¹(k)` and `φ d = k`. -/
theorem cOffer_of_lt {k : ℝ} (hk : k < kbar P β) : cOffer P β k = (P.cinv k, k) := by
  simp only [cOffer, not_le.mpr hk, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 118: the equilibrium DM output `q`. -/
noncomputable def cq (P : DMPrefs) (β k : ℝ) : ℝ := (cOffer P β k).1

/-- Nosal and Rocheteau (2011), p. 118: the equilibrium value of money, from `d = M`:
`φ = (φ d)/M`. -/
noncomputable def cphi (P : DMPrefs) (β k M : ℝ) : ℝ := (cOffer P β k).2 / M

/-- Nosal and Rocheteau (2011), p. 118, Fig. 5.6 (T5.14): `q = min(q_{r}, c⁻¹(k))`. -/
theorem cq_eq_min (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : 0 ≤ k) :
    cq P β k = min (qr P β) (P.cinv k) := by
  have hkb := kbar_mem (P := P) hS hβ0 hβ1
  unfold cq cOffer
  by_cases hle : kbar P β ≤ k
  · simp only [hle, ↓reduceIte]
    refine (min_eq_left ?_).symm
    rw [← cinv_kbar hS hβ0 hβ1]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hkb.1.le) (Set.mem_Ici.mpr hk) hle
  · push Not at hle
    simp only [not_le.mpr hle, ↓reduceIte]
    refine (min_eq_right ?_).symm
    rw [← cinv_kbar hS hβ0 hβ1]
    exact (P.cinv_strictMonoOn (Set.mem_Ici.mpr hk) (Set.mem_Ici.mpr hkb.1.le) hle).le

/-- Nosal and Rocheteau (2011), p. 119 (T5.14): for `k < k̄`, `φ = k/M`. -/
theorem cphi_of_lt {k M : ℝ} (hk : k < kbar P β) : cphi P β k M = k / M := by
  rw [cphi, cOffer_of_lt hk]

/-- Nosal and Rocheteau (2011), p. 118 (T5.14): for `k ≥ k̄`, `q = q_{r}` does not depend on `k`. -/
theorem cq_of_le {k : ℝ} (hk : kbar P β ≤ k) : cq P β k = qr P β := by
  simp only [cq, cOffer, hk, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 118 (T5.14): for `k ≥ k̄`, `φ = c(q_{r})/M` does not depend
on `k`. -/
theorem cphi_of_le {k M : ℝ} (hk : kbar P β ≤ k) : cphi P β k M = kbar P β / M := by
  simp only [cphi, cOffer, hk, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 119 (T5.14): `∂q/∂k > 0` below the threshold: `q` is strictly
increasing in `k` on `[0, k̄]`. -/
theorem cq_strictMonoOn (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (cq P β) (Set.Icc 0 (kbar P β)) := by
  have hkb := kbar_mem (P := P) hS hβ0 hβ1
  have heq : ∀ k ∈ Set.Icc 0 (kbar P β), cq P β k = P.cinv k := by
    intro k hk
    rcases hk.2.lt_or_eq with hlt | heq
    · simp only [cq, cOffer_of_lt hlt]
    · rw [heq, cq_of_le le_rfl, cinv_kbar hS hβ0 hβ1]
  intro k hk k' hk' hlt
  rw [heq k hk, heq k' hk']
  exact P.cinv_strictMonoOn (Set.mem_Ici.mpr hk.1) (Set.mem_Ici.mpr hk'.1) hlt

/-- Nosal and Rocheteau (2011), p. 119 (T5.14): `∂φ/∂k > 0` below the threshold: `φ` is strictly
increasing in `k` on `[0, k̄]`. -/
theorem cphi_strictMonoOn {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (fun k => cphi P β k M) (Set.Icc 0 (kbar P β)) := by
  have heq : ∀ k ∈ Set.Icc 0 (kbar P β), cphi P β k M = k / M := by
    intro k hk
    rcases hk.2.lt_or_eq with hlt | heq
    · exact cphi_of_lt hlt
    · rw [heq, cphi_of_le le_rfl]
  intro k hk k' hk' hlt
  simp only
  rw [heq k hk, heq k' hk']
  exact div_lt_div_of_pos_right hlt hM

/-- Nosal and Rocheteau (2011), p. 118 (T5.14): for every `k > 0` and `M > 0` there is a monetary
equilibrium, `q > 0` and `φ > 0`, in which the seller accepts and no counterfeiting takes place
(`φ M ≤ k`, so genuine money is weakly preferred, (5.30)); the existence condition does not
depend on `k`. -/
theorem exists_monetary (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k M : ℝ} (hk : 0 < k)
    (hM : 0 < M) :
    0 < cq P β k ∧ 0 < cphi P β k M ∧ P.c (cq P β k) ≤ cphi P β k M * M ∧
      cphi P β k M * M ≤ k := by
  have hkb := kbar_mem (P := P) hS hβ0 hβ1
  obtain ⟨hf, -⟩ := cOffer_isMaxOn (P := P) hS hβ0 hβ1 hk.le
  have hmul : cphi P β k M * M = (cOffer P β k).2 := by
    rw [cphi, div_mul_cancel₀ _ hM.ne']
  have h2pos : 0 < (cOffer P β k).2 := by
    unfold cOffer
    split_ifs
    · exact hkb.1
    · exact hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cq_eq_min hS hβ0 hβ1 hk.le]
    exact lt_min (qr_mem hS hβ0 hβ1).1 (P.cinv_pos hk)
  · exact div_pos h2pos hM
  · rw [hmul]; exact hf.2.1
  · rw [hmul]; exact hf.2.2

/-- Nosal and Rocheteau (2011), p. 117 ("no counterfeiting ever takes place"): at the equilibrium
offer, accumulating genuine money is weakly better than counterfeiting. -/
theorem no_counterfeiting (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℝ} (hk : 0 ≤ k)
    (uq Wb0 : ℝ) :
    counterfeitValue β k uq Wb0 ≤ genuineValue β (cOffer P β k).2 1 uq Wb0 := by
  rw [counterfeit_le_genuine_iff, mul_one]
  exact (cOffer_isMaxOn (P := P) hS hβ0 hβ1 hk).1.2.2

/-- Nosal and Rocheteau (2011), p. 118, with `u = 2√q`, `c = q`: `q_{r} = k̄ = (1/(1 + r))²`. -/
theorem sqrtLinear_kbar (hβ0 : 0 < β) (hβ1 : β < 1) :
    qr Examples.sqrtLinear β = (1 / (1 + Env.rate β)) ^ 2 ∧
      kbar Examples.sqrtLinear β = (1 / (1 + Env.rate β)) ^ 2 := by
  have h := sqrtLinear_qD one_pos (Env.rate_pos hβ0 hβ1)
  exact ⟨h, h⟩

end NosalRocheteau.PropertiesOfMoney.Counterfeiting
