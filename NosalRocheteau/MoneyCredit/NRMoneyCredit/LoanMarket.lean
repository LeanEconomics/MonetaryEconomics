/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.MoneyDemand
import NREnvironment.Examples

/-!
# Credit and the reallocation of liquidity

Nosal and Rocheteau (2011), Chapter 8, Section 8.4 "Credit and Reallocation of Liquidity",
pp. 214–219, eqs. (8.32)–(8.40).

Buyers learn whether they want to consume (probability `σ`) before a morning loan market at
nominal rate `i_ℓ`; terms of trade in the DM are take-it-or-leave-it (core `tq`, `tS`).

* **Values (8.33)–(8.35).** With the linear CM value (8.34), a borrower's value (8.33) is the
  core money-demand objective in his post-loan real balances `x = φ(m + ℓ_d)` at rate `i_ℓ` and
  `σ = 1`, and a lender's (8.35) is linear in the loan (`Vhat_borrow`, `Wb_lend`).
* **Loan demand and supply (8.36).** For `i_ℓ > 0` the borrower's optimal real balances are
  `max(z, x*(i_ℓ))`, `x*(i_ℓ) = c(q(i_ℓ))` the core take-it-or-leave-it money demand at `σ = 1`
  (`borrow_isMaxOn_iff`); with derivatives this is (8.36), `u'/c' ≤ 1 + i_ℓ` with equality if
  `ℓ_d > 0` (`eq_836`); loan demand falls with `i_ℓ` (`xStar_strictAntiOn`,
  `loanDemand_antitoneOn`); at `i_ℓ = 0` buyers borrow enough to buy `q*`
  (`borrow_zero_rate_iff`); for `i_ℓ < 0` the problem has no solution (`borrow_not_isMaxOn`).
  Lenders lend everything iff `i_ℓ > 0` (`lend_isMaxOn_iff`, `lend_nominal_isMaxOn_iff`).
* **Equilibrium (8.37)–(8.39).** A stationary monetary equilibrium (`IsLoanEq`: borrower, lender
  and CM optimality with the values (8.35) as suprema, and loan-market clearing) exists and is
  unique: `i_ℓ = i = (γ − β)/β`, `x = x*(i)`, `z = σx`, all money lent (`isLoanEq_iff`). Hence the
  loan market is active (`isLoanEq_active`, `not_isLoanEq_inactive`), the book's contradiction
  argument (`noloan_violates_836`), (8.37) holds (`eq_837`), `u'/c' = 1 + r` and `i_ℓ = r`
  under a constant money supply ((8.38)–(8.39), `eq_838`, `eq_839`), and quantities exceed those
  without a loan market for `σ < 1` (`qloan_gt_qnoloan`, against (8.32), `eq_832`).
* **Loans and prices.** `ℓ_d = (1 − σ)M/σ` (`loan_size`), `φ = σc(q)/M` (8.40) (`eq_840`),
  increasing in `σ` (`phi_strictMono_sigma`); sellers are indifferent to lending
  (`seller_lend_indifferent`); the Fisher effect `i_ℓ = (γ − β)/β` (`isLoanEq_iff`), with the
  exact form of "`≈ (γ − 1) + r`" and of the one-to-one effect (`fisher_identity`,
  `hasDerivAt_fisher`). The book's "Fischer effect" (p. 219) is a misspelling of Fisher.
* **Instance.** `u = 2√q`, `c = q`, `β = 1/2`, `γ = 1`, `σ = 1/2`: `i_ℓ = 1`, `q = 1/4`,
  `z = 1/8` versus `q = 1/9` without loans (`sqrtLinear_isLoanEq`, `sqrtLinear_qnoloan`).
-/

namespace NosalRocheteau.MoneyCredit.LoanMarket

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand

variable {P : DMPrefs}

/-! ### Values (8.33)–(8.35) -/

/-- Nosal and Rocheteau (2011), eq. (8.34), p. 215, after "Hence": the buyer's CM value is
linear, `W^b(m, ℓ) = φm + (1 + i_ℓ)φℓ + W^b(0, 0)`. -/
def Wb (φ iℓ W0 m ℓ : ℝ) : ℝ := φ * m + (1 + iℓ) * φ * ℓ + W0

/-- Nosal and Rocheteau (2011), eq. (8.33), p. 215: the value of a buyer with positive marginal
utility holding `m` after the loan market and loans `ℓ`, `u(q) − c(q) + W^b(m, ℓ)` with
take-it-or-leave-it terms `c(q) = min(c(q*), φm)`. -/
noncomputable def Vhat (P : DMPrefs) (φ iℓ W0 m ℓ : ℝ) : ℝ :=
  P.surplus (tq P (φ * m)) + Wb φ iℓ W0 m ℓ

/-- Nosal and Rocheteau (2011), eqs. (8.33)–(8.35), pp. 215–216: a borrower's value is the core
money-demand objective `−i_ℓ x + S(x)` in his real balances `x = φ(m + ℓ_d)`, plus
`(1 + i_ℓ)φm + W^b(0, 0)`. -/
theorem Vhat_borrow (φ iℓ W0 m ℓd : ℝ) :
    Vhat P φ iℓ W0 (m + ℓd) (-ℓd) =
      demandObj (tS P) 1 iℓ (φ * (m + ℓd)) + (1 + iℓ) * φ * m + W0 := by
  unfold Vhat Wb demandObj
  rw [tS_eq_surplus]
  ring

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: a lender's value is
`W^b(m − ℓ_s, ℓ_s) = φm + i_ℓφℓ_s + W^b(0, 0)`. -/
theorem Wb_lend (φ iℓ W0 m ℓs : ℝ) : Wb φ iℓ W0 (m - ℓs) ℓs = φ * m + iℓ * φ * ℓs + W0 := by
  unfold Wb
  ring

/-! ### The borrower's problem (8.36) -/

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216, in real terms: a buyer who wants to consume,
holding real balances `z`, chooses `x ≥ z` to maximise `S(x) − i_ℓ(x − z)`. -/
noncomputable def borrowObj (P : DMPrefs) (iℓ z x : ℝ) : ℝ := tS P x - iℓ * (x - z)

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: the borrower's objective is the core
money-demand objective at `σ = 1` plus `i_ℓ z`. -/
theorem borrowObj_eq (iℓ z x : ℝ) : borrowObj P iℓ z x = demandObj (tS P) 1 iℓ x + iℓ * z := by
  unfold borrowObj demandObj
  ring

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: maximisers of the borrower's objective are
those of the core objective at `σ = 1`. -/
theorem isMaxOn_borrowObj_iff {iℓ z x : ℝ} {s : Set ℝ} :
    IsMaxOn (borrowObj P iℓ z) s x ↔ IsMaxOn (demandObj (tS P) 1 iℓ) s x := by
  simp only [isMaxOn_iff, borrowObj_eq, add_le_add_iff_right]

/-- Nosal and Rocheteau (2011), eq. (8.36), p. 216: `x*(i_ℓ)`, the real balances a borrower wants
in the DM, the core money demand `z(i_ℓ)` at `σ = 1`. -/
noncomputable def xStar (P : DMPrefs) (iℓ : ℝ) : ℝ := zD (tS P) 1 iℓ

/-- Nosal and Rocheteau (2011), eq. (8.36), p. 216: for `i_ℓ > 0`, `0 < x*(i_ℓ) ≤ c(q*)` and
`x*(i_ℓ)` maximises `−i_ℓ x + S(x)` on `[0, ∞)`. -/
theorem xStar_spec {iℓ : ℝ} (hi : 0 < iℓ) :
    0 < xStar P iℓ ∧ xStar P iℓ ≤ P.c P.qstar ∧
      IsMaxOn (demandObj (tS P) 1 iℓ) (Set.Ici 0) (xStar P iℓ) := by
  have h := zD_spec (σ := 1) (tS_demandShape (P := P)) hi
  exact ⟨pos_of_isMaxOn tS_demandShape one_pos h.2 h.1,
    le_zbar_of_isMaxOn tS_demandShape hi h.2, h.2⟩

/-- Nosal and Rocheteau (2011), p. 216: the objective `−i_ℓ x + S(x)` is strictly decreasing
beyond `x*(i_ℓ)`, for `i_ℓ > 0`. -/
theorem demandObj_strictAntiOn {iℓ : ℝ} (hi : 0 < iℓ) :
    StrictAntiOn (demandObj (tS P) 1 iℓ) (Set.Ici (xStar P iℓ)) := by
  obtain ⟨hx0, hxb, hmax⟩ := xStar_spec (P := P) hi
  have hconc := demandObj_strictConcaveOn (σ := 1) (i := iℓ) (tS_demandShape (P := P)) one_pos
  have hanti := strictAntiOn_of_isMaxOn_strictConcave hconc
    (hmax.on_subset Set.Icc_subset_Ici_self) ⟨hx0.le, hxb⟩
  intro w (hw : xStar P iℓ ≤ w) y (hy : xStar P iℓ ≤ y) hwy
  rcases le_or_gt y (P.c P.qstar) with hyb | hyb
  · exact hanti ⟨⟨hx0.le.trans hw, hwy.le.trans hyb⟩, hw⟩ ⟨⟨hx0.le.trans hy, hyb⟩, hy⟩ hwy
  · have h1 := demandObj_lt_of_gt (σ := 1) (tS_demandShape (P := P)) hi hyb
    rcases le_or_gt w (P.c P.qstar) with hwb | hwb
    · have h2 := hanti.antitoneOn ⟨⟨hx0.le.trans hw, hwb⟩, hw⟩
        ⟨⟨(zbar_pos P).le, le_rfl⟩, hxb⟩ hwb
      linarith
    · unfold demandObj
      rw [tS_demandShape.eq_of_le y hyb.le, tS_demandShape.eq_of_le w hwb.le]
      nlinarith

/-- Nosal and Rocheteau (2011), eqs. (8.35)–(8.36), p. 216: for `i_ℓ > 0` and real balances
`z ≥ 0`, the borrower's optimal real balances are exactly `x = max(z, x*(i_ℓ))`: he borrows
`x*(i_ℓ) − z` if `z < x*(i_ℓ)` and nothing otherwise. -/
theorem borrow_isMaxOn_iff {iℓ z x : ℝ} (hi : 0 < iℓ) (hz : 0 ≤ z) (hx : z ≤ x) :
    IsMaxOn (borrowObj P iℓ z) (Set.Ici z) x ↔ x = max z (xStar P iℓ) := by
  obtain ⟨hx0, -, hmax⟩ := xStar_spec (P := P) hi
  have hsa := demandObj_strictAntiOn (P := P) hi
  rw [isMaxOn_borrowObj_iff]
  rcases le_or_gt z (xStar P iℓ) with h | h
  · rw [max_eq_right h]
    constructor
    · intro hm
      have h1 : demandObj (tS P) 1 iℓ (xStar P iℓ) ≤ demandObj (tS P) 1 iℓ x :=
        (isMaxOn_iff.mp hm) _ h
      have hglob : IsMaxOn (demandObj (tS P) 1 iℓ) (Set.Ici 0) x :=
        isMaxOn_iff.mpr fun y hy => ((isMaxOn_iff.mp hmax) y hy).trans h1
      exact isMaxOn_unique tS_demandShape one_pos hi hglob hmax (hz.trans hx) hx0.le
    · rintro rfl
      exact isMaxOn_iff.mpr fun y (hy : z ≤ y) => (isMaxOn_iff.mp hmax) y (hz.trans hy)
  · rw [max_eq_left h.le]
    constructor
    · intro hm
      by_contra hne
      have hlt : z < x := lt_of_le_of_ne hx (Ne.symm hne)
      have h1 := hsa h.le (h.le.trans hlt.le) hlt
      have h2 : demandObj (tS P) 1 iℓ z ≤ demandObj (tS P) 1 iℓ x :=
        (isMaxOn_iff.mp hm) z (Set.mem_Ici.mpr le_rfl)
      linarith
    · rintro rfl
      refine isMaxOn_iff.mpr fun y (hy : x ≤ y) => ?_
      rcases hy.lt_or_eq with hlt | heq
      · exact (hsa h.le (h.le.trans hlt.le) hlt).le
      · rw [heq]

/-- Nosal and Rocheteau (2011), p. 217: "if `i_ℓ = 0`, then buyers will borrow enough money to
trade `q*`": the optimal real balances are exactly those `x ≥ max(z, c(q*))`. -/
theorem borrow_zero_rate_iff {z x : ℝ} (hz : 0 ≤ z) (hx : z ≤ x) :
    IsMaxOn (borrowObj P 0 z) (Set.Ici z) x ↔ P.c P.qstar ≤ x := by
  rw [isMaxOn_borrowObj_iff]
  have hg : ∀ y, 0 ≤ y → (IsMaxOn (demandObj (tS P) 1 0) (Set.Ici 0) y ↔ P.c P.qstar ≤ y) :=
    fun y hy => tioli_isMaxOn_zero_iff one_pos hy
  constructor
  · intro hm
    have hmz : P.c P.qstar ≤ max z (P.c P.qstar) := le_max_right _ _
    have h1 := (isMaxOn_iff.mp hm) _ (le_max_left z (P.c P.qstar))
    have hm' := (hg _ ((zbar_pos P).le.trans hmz)).mpr hmz
    refine (hg x (hz.trans hx)).mp (isMaxOn_iff.mpr fun y hy => ?_)
    exact ((isMaxOn_iff.mp hm') y hy).trans h1
  · intro h
    have hm := (hg x (hz.trans hx)).mpr h
    exact isMaxOn_iff.mpr fun y (hy : z ≤ y) => (isMaxOn_iff.mp hm) y (hz.trans hy)

/-- Nosal and Rocheteau (2011), p. 216: the buyer's surplus `S` is nondecreasing on `[0, ∞)`. -/
theorem tS_monotoneOn : MonotoneOn (tS P) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [tS_demandShape.eq_min x, tS_demandShape.eq_min y]
  exact tS_strictMonoOn.monotoneOn ⟨le_min hx (zbar_pos P).le, min_le_right _ _⟩
    ⟨le_min hy (zbar_pos P).le, min_le_right _ _⟩ (min_le_min_right _ hxy)

/-- Nosal and Rocheteau (2011), eq. (8.36), p. 216: at a negative loan rate the borrower's
problem has no solution (he would borrow without bound). -/
theorem borrow_not_isMaxOn {iℓ z x : ℝ} (hi : iℓ < 0) (hz : 0 ≤ z) (hx : z ≤ x) :
    ¬ IsMaxOn (borrowObj P iℓ z) (Set.Ici z) x := by
  intro hm
  have h1 := (isMaxOn_iff.mp hm) (x + 1) (by change z ≤ x + 1; linarith)
  have h2 := tS_monotoneOn (P := P) (hz.trans hx : (0 : ℝ) ≤ x)
    (show (0 : ℝ) ≤ x + 1 by linarith) (by linarith)
  unfold borrowObj at h1
  nlinarith

/-- Nosal and Rocheteau (2011), eq. (8.36), p. 216, with derivatives: at the borrower's optimum
`x = max(z, x*(i_ℓ))`, with `q` the take-it-or-leave-it quantity, `u'(q)/c'(q) ≤ 1 + i_ℓ`, with
equality if he borrows (`x > z`). -/
theorem eq_836 (hS : P.Smooth) {iℓ z : ℝ} (hi : 0 < iℓ) (hz : 0 ≤ z) :
    ratio P (tq P (max z (xStar P iℓ))) ≤ 1 + iℓ ∧
      (z < max z (xStar P iℓ) → ratio P (tq P (max z (xStar P iℓ))) = 1 + iℓ) := by
  have hm := zD_mem (σ := 1) tS_demandShape (tS_demandSmooth (P := P) hS) one_pos hi
  have hq := qD_mem (P := P) hS one_pos hi
  have hrq : ratio P (qD P 1 iℓ) = 1 + iℓ := by rw [ratio_qD hS one_pos hi, div_one]
  have htq : tq P (xStar P iℓ) = qD P 1 iℓ := tq_of_lt hm.2
  rcases le_or_gt z (xStar P iℓ) with h | h
  · rw [max_eq_right h, htq, hrq]
    exact ⟨le_rfl, fun _ => rfl⟩
  · rw [max_eq_left h.le]
    refine ⟨?_, fun h' => absurd h' (lt_irrefl _)⟩
    rcases le_or_gt (P.c P.qstar) z with hzb | hzb
    · rw [tq_of_le hzb]
      linarith [ratio_le_one (P := P) hS le_rfl]
    · rw [tq_of_lt hzb, ← hrq]
      have hlt : qD P 1 iℓ < P.cinv z := by
        rw [← htq, tq_of_lt (show xStar P iℓ < P.c P.qstar from hm.2)]
        exact P.cinv_strictMonoOn (Set.mem_Ici.mpr hm.1.le) (Set.mem_Ici.mpr hz) h
      exact ((ratio_strictAntiOn hS) hq.1.1 (hq.1.1.trans hlt) hlt).le

/-- Nosal and Rocheteau (2011), Fig. 8.7, p. 217: "the aggregate demand for loans is downward
sloping": with derivatives `x*(i_ℓ)` is strictly decreasing in `i_ℓ > 0`. -/
theorem xStar_strictAntiOn (hS : P.Smooth) : StrictAntiOn (xStar P) (Set.Ioi 0) :=
  zD_strictAntiOn tS_demandShape (tS_demandSmooth hS) one_pos

/-- Nosal and Rocheteau (2011), Fig. 8.7, p. 217: the aggregate demand for loans
`σ(max(z, x*(i_ℓ)) − z)` is nonincreasing in `i_ℓ > 0`. -/
theorem loanDemand_antitoneOn (hS : P.Smooth) {σ z : ℝ} (hσ : 0 ≤ σ) :
    AntitoneOn (fun iℓ => σ * (max z (xStar P iℓ) - z)) (Set.Ioi 0) := by
  intro a ha b hb hab
  have := (xStar_strictAntiOn (P := P) hS).antitoneOn ha hb hab
  exact mul_le_mul_of_nonneg_left
    (by simp only [sub_le_sub_iff_right]; exact max_le_max le_rfl this) hσ

/-! ### The lender's problem (8.35) -/

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: "the individual supply of loans satisfies
`ℓ_s = m` whenever `i_ℓ > 0`": in real terms a lender with real balances `z ≥ 0` maximises
`i_ℓ s` over `s ∈ [0, z]` iff `s = z`. -/
theorem lend_isMaxOn_iff {iℓ z s : ℝ} (hi : 0 < iℓ) (hs : s ∈ Set.Icc 0 z) :
    IsMaxOn (fun s' => iℓ * s') (Set.Icc 0 z) s ↔ s = z := by
  constructor
  · intro hm
    have h1 : iℓ * z ≤ iℓ * s := (isMaxOn_iff.mp hm) z ⟨hs.1.trans hs.2, le_rfl⟩
    exact le_antisymm hs.2 (le_of_mul_le_mul_left h1 hi)
  · rintro rfl
    exact isMaxOn_iff.mpr fun y hy => mul_le_mul_of_nonneg_left hy.2 hi.le

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: "`ℓ_s ≥ 0` if `i_ℓ = 0`": at a zero loan rate
every loan `s ∈ [0, z]` is optimal. -/
theorem lend_zero_rate {z s : ℝ} : IsMaxOn (fun s' => (0 : ℝ) * s') (Set.Icc 0 z) s :=
  isMaxOn_iff.mpr fun _ _ => by simp

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216, in nominal terms: for `φ, i_ℓ > 0`, a lender
holding `m ≥ 0` maximises `W^b(m − ℓ_s, ℓ_s)` over `ℓ_s ∈ [0, m]` iff `ℓ_s = m`, and then
`max W^b(m − ℓ_s, ℓ_s) = (1 + i_ℓ)φm + W^b(0, 0)`. -/
theorem lend_nominal_isMaxOn_iff {φ iℓ W0 m ℓs : ℝ} (hφ : 0 < φ) (hi : 0 < iℓ)
    (hs : ℓs ∈ Set.Icc 0 m) :
    (IsMaxOn (fun s => Wb φ iℓ W0 (m - s) s) (Set.Icc 0 m) ℓs ↔ ℓs = m) ∧
      Wb φ iℓ W0 (m - m) m = (1 + iℓ) * φ * m + W0 := by
  refine ⟨?_, by rw [Wb_lend]; ring⟩
  simp only [isMaxOn_iff, Wb_lend, add_le_add_iff_right, add_le_add_iff_left]
  have hk : 0 < iℓ * φ := mul_pos hi hφ
  constructor
  · intro hm
    exact le_antisymm hs.2 (le_of_mul_le_mul_left (hm m ⟨hs.1.trans hs.2, le_rfl⟩) hk)
  · rintro rfl y hy
    exact mul_le_mul_of_nonneg_left hy.2 hk.le

/-! ### Values as suprema and the CM problem (8.37) -/

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: the borrower's value
`sup_{x ≥ z} [S(x) − i_ℓ(x − z)]` (net of `z + W^b(0, 0)`). -/
noncomputable def bVal (P : DMPrefs) (iℓ z : ℝ) : ℝ := sSup (borrowObj P iℓ z '' Set.Ici z)

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: the lender's value
`sup_{s ∈ [0, z]} i_ℓ s` (net of `z + W^b(0, 0)`). -/
noncomputable def lVal (iℓ z : ℝ) : ℝ := sSup ((fun s => iℓ * s) '' Set.Icc 0 z)

/-- Nosal and Rocheteau (2011), eqs. (8.34)–(8.35) and (8.37), pp. 215–217: the CM objective in
next-period real balances `z`, `−γz + βV^b(z)` with
`V^b(z) = σ·bVal + (1 − σ)·lVal + z` (constants `T`, `W^b(0, 0)` dropped). -/
noncomputable def cmObj (P : DMPrefs) (σ β γ iℓ z : ℝ) : ℝ :=
  -γ * z + β * (σ * bVal P iℓ z + (1 - σ) * lVal iℓ z + z)

/-- Nosal and Rocheteau (2011), p. 216: for `i_ℓ > 0` the borrower's value is attained at
`max(z, x*(i_ℓ))`. -/
theorem bVal_eq {iℓ z : ℝ} (hi : 0 < iℓ) (hz : 0 ≤ z) :
    bVal P iℓ z = borrowObj P iℓ z (max z (xStar P iℓ)) := by
  have hm := (borrow_isMaxOn_iff (P := P) hi hz (le_max_left z (xStar P iℓ))).mpr rfl
  refine IsGreatest.csSup_eq ⟨⟨_, Set.mem_Ici.mpr (le_max_left _ _), rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (isMaxOn_iff.mp hm) y hy

/-- Nosal and Rocheteau (2011), p. 217: at `i_ℓ = 0` the borrower's value is `u(q*) − c(q*)`. -/
theorem bVal_zero_rate {z : ℝ} (hz : 0 ≤ z) : bVal P 0 z = P.surplus P.qstar := by
  have hm := (borrow_zero_rate_iff (P := P) hz (le_max_left z (P.c P.qstar))).mpr
    (le_max_right _ _)
  have hv : borrowObj P 0 z (max z (P.c P.qstar)) = P.surplus P.qstar := by
    unfold borrowObj
    rw [zero_mul, sub_zero, tS_of_le (le_max_right _ _)]
  rw [← hv]
  refine IsGreatest.csSup_eq ⟨⟨_, Set.mem_Ici.mpr (le_max_left _ _), rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (isMaxOn_iff.mp hm) y hy

/-- Nosal and Rocheteau (2011), p. 216: for `i_ℓ ≥ 0` the lender's value is `i_ℓ z`. -/
theorem lVal_eq {iℓ z : ℝ} (hi : 0 ≤ iℓ) (hz : 0 ≤ z) : lVal iℓ z = iℓ * z := by
  refine IsGreatest.csSup_eq ⟨⟨z, ⟨hz, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact mul_le_mul_of_nonneg_left hy.2 hi

/-! ### Equilibrium (8.37)–(8.40) -/

/-- Nosal and Rocheteau (2011), pp. 216–218: a stationary monetary equilibrium with a loan
market at rate `i_ℓ`: buyers hold real balances `z > 0` (money is valued) solving the CM problem
(8.37); a buyer who wants to consume holds `x ≥ z` after borrowing, optimally (8.35)–(8.36); a
buyer who does not lends `s ∈ [0, z]`, optimally (8.35); the loan market clears,
`σ(x − z) = (1 − σ)s`. -/
def IsLoanEq (P : DMPrefs) (σ β γ iℓ z x s : ℝ) : Prop :=
  0 < z ∧ z ≤ x ∧ IsMaxOn (borrowObj P iℓ z) (Set.Ici z) x ∧ s ∈ Set.Icc 0 z ∧
    IsMaxOn (fun s' => iℓ * s') (Set.Icc 0 z) s ∧ IsMaxOn (cmObj P σ β γ iℓ) (Set.Ici 0) z ∧
    σ * (x - z) = (1 - σ) * s

/-- Nosal and Rocheteau (2011), p. 216: for `i_ℓ > 0` and `0 ≤ w ≤ x*(i_ℓ)` the CM objective is
affine with slope `β(1 + i_ℓ) − γ`. -/
theorem cmObj_of_le {σ β γ iℓ w : ℝ} (hi : 0 < iℓ) (hw : 0 ≤ w) (hwx : w ≤ xStar P iℓ) :
    cmObj P σ β γ iℓ w = β * σ * (tS P (xStar P iℓ) - iℓ * xStar P iℓ) +
      (β * (1 + iℓ) - γ) * w := by
  rw [cmObj, bVal_eq hi hw, lVal_eq hi.le hw, max_eq_right hwx, borrowObj]
  ring

/-- Nosal and Rocheteau (2011), pp. 216–218: for `i_ℓ > 0` and `w ≥ x*(i_ℓ)` the CM objective is
`βσ[S(w) − i_ℓ w] + (β(1 + i_ℓ) − γ)w`. -/
theorem cmObj_of_ge {σ β γ iℓ w : ℝ} (hi : 0 < iℓ) (hw : 0 ≤ w) (hwx : xStar P iℓ ≤ w) :
    cmObj P σ β γ iℓ w = β * σ * (tS P w - iℓ * w) + (β * (1 + iℓ) - γ) * w := by
  rw [cmObj, bVal_eq hi hw, lVal_eq hi.le hw, max_eq_left hwx, borrowObj]
  ring

/-- Nosal and Rocheteau (2011), pp. 216–219: for `σ ∈ (0, 1)`, `β > 0` and `γ > β`
(`i = (γ − β)/β > 0`), `(i_ℓ, z, x, s)` is a stationary monetary equilibrium iff
`i_ℓ = i` ((8.39), the Fisher relation), `x = x*(i)` ((8.38)), `z = σx` ((8.40)) and all money
is lent, `s = z`. -/
theorem isLoanEq_iff {σ β γ iℓ z x s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : 0 < β)
    (hγ : β < γ) :
    IsLoanEq P σ β γ iℓ z x s ↔
      iℓ = (γ - β) / β ∧ x = xStar P ((γ - β) / β) ∧ z = σ * x ∧ s = z := by
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  constructor
  · rintro ⟨hz, hzx, hb, hs, hl, hcm, hclr⟩
    -- the loan rate is nonnegative
    have hi0 : 0 ≤ iℓ := by
      by_contra hneg
      exact borrow_not_isMaxOn (not_le.mp hneg) hz.le hzx hb
    -- and positive
    have hipos : 0 < iℓ := by
      rcases hi0.lt_or_eq with h | h
      · exact h
      exfalso
      subst h
      have h1 := (isMaxOn_iff.mp hcm) 0 (Set.mem_Ici.mpr le_rfl)
      simp only [cmObj, bVal_zero_rate hz.le, bVal_zero_rate (le_refl (0 : ℝ)),
        lVal_eq le_rfl hz.le, lVal_eq le_rfl (le_refl (0 : ℝ))] at h1
      nlinarith
    have hsz : s = z := (lend_isMaxOn_iff hipos hs).mp hl
    subst hsz
    have hxz : s < x := by nlinarith
    have hxmax := (borrow_isMaxOn_iff hipos hz.le hzx).mp hb
    have hxs : x = xStar P iℓ := by
      rcases le_total s (xStar P iℓ) with h | h
      · rwa [max_eq_right h] at hxmax
      · rw [max_eq_left h] at hxmax
        exact absurd hxmax hxz.ne'
    have hsx : s < xStar P iℓ := hxs ▸ hxz
    -- the CM first-order condition: the slope `β(1 + i_ℓ) − γ` vanishes
    have h0 := (isMaxOn_iff.mp hcm) 0 (Set.mem_Ici.mpr le_rfl)
    have h1 := (isMaxOn_iff.mp hcm) (xStar P iℓ) (xStar_spec hipos).1.le
    rw [cmObj_of_le hipos le_rfl (xStar_spec hipos).1.le, cmObj_of_le hipos hz.le hsx.le] at h0
    rw [cmObj_of_le hipos (xStar_spec hipos).1.le le_rfl, cmObj_of_le hipos hz.le hsx.le] at h1
    have hslope : β * (1 + iℓ) - γ = 0 := by
      rcases lt_trichotomy (β * (1 + iℓ) - γ) 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith [mul_pos h (sub_pos.mpr hsx)]
    have hil : iℓ = (γ - β) / β := by
      rw [eq_div_iff hβ.ne']
      linarith
    refine ⟨hil, hxs ▸ hil ▸ rfl, ?_, rfl⟩
    nlinarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hx0, -, hmax⟩ := xStar_spec (P := P) hi
    set xs := xStar P ((γ - β) / β)
    have hzx : σ * xs ≤ xs := by nlinarith
    have hz0 : 0 < σ * xs := mul_pos hσ0 hx0
    refine ⟨hz0, hzx, (borrow_isMaxOn_iff hi hz0.le hzx).mpr (max_eq_right hzx).symm,
      ⟨hz0.le, le_rfl⟩, (lend_isMaxOn_iff hi ⟨hz0.le, le_rfl⟩).mpr rfl, ?_, by ring⟩
    have hslope : β * (1 + (γ - β) / β) - γ = 0 := by
      field_simp
      ring
    refine isMaxOn_iff.mpr fun w (hw : 0 ≤ w) => ?_
    rw [cmObj_of_le hi hz0.le hzx, hslope, zero_mul, add_zero]
    rcases le_total w xs with h | h
    · rw [cmObj_of_le hi hw h, hslope, zero_mul, add_zero]
    · rw [cmObj_of_ge hi hw h, hslope, zero_mul, add_zero]
      have := (isMaxOn_iff.mp hmax) w hw
      unfold demandObj at this
      have hβσ : 0 ≤ β * σ := (mul_pos hβ hσ0).le
      nlinarith [mul_le_mul_of_nonneg_left this hβσ]

/-- Nosal and Rocheteau (2011), p. 218: "the loan market will be active": in every monetary
equilibrium buyers who want to consume borrow (`x > z`) and the others lend (`s > 0`). -/
theorem isLoanEq_active {σ β γ iℓ z x s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : 0 < β)
    (hγ : β < γ) (h : IsLoanEq P σ β γ iℓ z x s) : z < x ∧ 0 < s := by
  have hz := h.1
  obtain ⟨-, -, hzx, rfl⟩ := (isLoanEq_iff hσ0 hσ1 hβ hγ).mp h
  refine ⟨?_, hz⟩
  rw [hzx] at hz ⊢
  have hx : 0 < x := pos_of_mul_pos_right hz hσ0.le
  nlinarith

/-- Nosal and Rocheteau (2011), p. 218: "suppose that instead `ℓ_s = ℓ_d = 0`": there is no
monetary equilibrium with an inactive loan market. -/
theorem not_isLoanEq_inactive {σ β γ iℓ z : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : 0 < β)
    (hγ : β < γ) : ¬ IsLoanEq P σ β γ iℓ z z 0 := fun h =>
  absurd (isLoanEq_active hσ0 hσ1 hβ hγ h).2 (lt_irrefl 0)

/-- Nosal and Rocheteau (2011), p. 218, the book's argument: without loans, `i_ℓ = 0` and the
quantity solves (8.32), so `u'(q)/c'(q) − 1 − i_ℓ = r/σ > 0`, which violates (8.36). -/
theorem noloan_violates_836 (hS : P.Smooth) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ratio P (qD P σ r) - 1 - 0 = r / σ ∧ 0 < ratio P (qD P σ r) - 1 - 0 := by
  rw [ratio_qD hS hσ hr]
  exact ⟨by ring, by rw [add_sub_cancel_left, sub_zero]; exact div_pos hr hσ⟩

/-- Nosal and Rocheteau (2011), eq. (8.32), p. 214: without a loan market the quantity traded
solves `u'(q)/c'(q) = 1 + r/σ` (the core money demand), and it is lower when `σ` is lower. -/
theorem eq_832 (hS : P.Smooth) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ratio P (qD P σ r) = 1 + r / σ ∧ StrictMonoOn (fun s => qD P s r) (Set.Ioi 0) :=
  ⟨ratio_qD hS hσ hr, qD_strictMonoOn_sigma hS hr⟩

/-- Nosal and Rocheteau (2011), eqs. (8.36)–(8.38), pp. 216–218: in equilibrium the DM quantity is
`q = c⁻¹(x) = q(i)`, the core take-it-or-leave-it quantity at `σ = 1`, and
`u'(q)/c'(q) = 1 + i`. -/
theorem eq_838_general (hS : P.Smooth) {σ β γ iℓ z x s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hβ : 0 < β) (hγ : β < γ) (h : IsLoanEq P σ β γ iℓ z x s) :
    tq P x = qD P 1 ((γ - β) / β) ∧ ratio P (tq P x) = 1 + (γ - β) / β := by
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  obtain ⟨-, rfl, -, -⟩ := (isLoanEq_iff hσ0 hσ1 hβ hγ).mp h
  have hm := zD_mem (σ := 1) tS_demandShape (tS_demandSmooth (P := P) hS) one_pos hi
  have htq : tq P (xStar P ((γ - β) / β)) = qD P 1 ((γ - β) / β) := tq_of_lt hm.2
  rw [htq, ratio_qD hS one_pos hi, div_one]
  exact ⟨rfl, rfl⟩

/-- Nosal and Rocheteau (2011), eqs. (8.38)–(8.39), p. 218: with a constant money supply
(`γ = 1`, so `i = r = 1/β − 1`), `u'(q)/c'(q) = 1 + r` and `i_ℓ = r`. -/
theorem eq_838 (hS : P.Smooth) {σ β iℓ z x s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (h : IsLoanEq P σ β 1 iℓ z x s) :
    ratio P (tq P x) = 1 + (1 / β - 1) ∧ iℓ = 1 / β - 1 := by
  have he : (1 - β) / β = 1 / β - 1 := by field_simp
  have h1 := (eq_838_general hS hσ0 hσ1 hβ0 hβ1 h).2
  have h2 := ((isLoanEq_iff hσ0 hσ1 hβ0 hβ1).mp h).1
  rw [he] at h1 h2
  exact ⟨h1, h2⟩

/-- Nosal and Rocheteau (2011), eq. (8.39), p. 218: "the interest rate on a loan is exactly
equal to the rate of time preference": `i_ℓ = r` when `γ = 1`. -/
theorem eq_839 {σ β iℓ z x s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h : IsLoanEq P σ β 1 iℓ z x s) : iℓ = 1 / β - 1 := by
  have h2 := ((isLoanEq_iff hσ0 hσ1 hβ0 hβ1).mp h).1
  rw [h2]
  field_simp

/-- Nosal and Rocheteau (2011), eq. (8.37), p. 217: in equilibrium the CM first-order condition
`φ = β[σ(u'(q)/c'(q))φ + (1 − σ)(1 + i_ℓ)φ]` holds, in the form
`γ = β[σ u'(q)/c'(q) + (1 − σ)(1 + i_ℓ)]` (`γ = φ_t/φ_{t+1}`). -/
theorem eq_837 (hS : P.Smooth) {σ β γ iℓ z x s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : 0 < β)
    (hγ : β < γ) (h : IsLoanEq P σ β γ iℓ z x s) :
    γ = β * (σ * ratio P (tq P x) + (1 - σ) * (1 + iℓ)) := by
  rw [(eq_838_general hS hσ0 hσ1 hβ hγ h).2, ((isLoanEq_iff hσ0 hσ1 hβ hγ).mp h).1]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 218: "the quantities traded when the loan market is active are
greater than the quantities traded when there is no loan market": `q(r)` at `σ = 1` exceeds
`q(r)` at `σ < 1` (compare (8.38) with (8.32)). -/
theorem qloan_gt_qnoloan (hS : P.Smooth) {σ r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hr : 0 < r) :
    qD P σ r < qD P 1 r :=
  qD_strictMonoOn_sigma hS hr (Set.mem_Ioi.mpr hσ0) (Set.mem_Ioi.mpr one_pos) hσ1

/-- Nosal and Rocheteau (2011), p. 219: "the size of the buyer's loan is `ℓ_d = (1 − σ)M/σ`":
with `z = φM` (`φ, M > 0`) the nominal loan `(x − z)/φ` is `(1 − σ)M/σ`. -/
theorem loan_size {σ β γ iℓ z x s φ M : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : 0 < β)
    (hγ : β < γ) (h : IsLoanEq P σ β γ iℓ z x s) (hφ : 0 < φ) (hzM : z = φ * M) :
    (x - z) / φ = (1 - σ) * M / σ := by
  obtain ⟨-, -, hzx, -⟩ := (isLoanEq_iff hσ0 hσ1 hβ hγ).mp h
  have hx : x = φ * M / σ := by
    rw [eq_div_iff hσ0.ne', ← hzM, hzx]
    ring
  rw [hx, hzM]
  field_simp

/-- Nosal and Rocheteau (2011), eq. (8.40), p. 219: with `z = φM`, take-it-or-leave-it terms
`c(q) = φ(M + ℓ_d)` give `φ = σc(q)/M`. -/
theorem eq_840 {σ β γ iℓ z x s φ M : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : 0 < β)
    (hγ : β < γ) (h : IsLoanEq P σ β γ iℓ z x s) (hM : 0 < M) (hzM : z = φ * M) :
    P.c (tq P x) = x ∧ φ = σ * P.c (tq P x) / M := by
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  obtain ⟨-, hx, hzx, -⟩ := (isLoanEq_iff hσ0 hσ1 hβ hγ).mp h
  obtain ⟨hx0, hxb, -⟩ := xStar_spec (P := P) hi
  have hc : P.c (tq P x) = x := by
    rw [hx]
    rcases hxb.lt_or_eq with hlt | heq
    · rw [tq_of_lt hlt, P.c_cinv hx0.le]
    · rw [heq, tq_of_le le_rfl]
  refine ⟨hc, ?_⟩
  rw [hc, eq_div_iff hM.ne', ← hzx, hzM]

/-- Nosal and Rocheteau (2011), p. 219: "as `σ` increases … the value of money increases": the
equilibrium quantity does not depend on `σ`, so for equilibria at `σ₁ < σ₂` (same `β`, `γ`, `M`)
the values of money satisfy `φ₁ < φ₂`. -/
theorem phi_strictMono_sigma {σ₁ σ₂ β γ i₁ i₂ z₁ z₂ x₁ x₂ s₁ s₂ φ₁ φ₂ M : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : σ₂ < 1) (h12 : σ₁ < σ₂) (hβ : 0 < β) (hγ : β < γ) (hM : 0 < M)
    (h₁ : IsLoanEq P σ₁ β γ i₁ z₁ x₁ s₁) (h₂ : IsLoanEq P σ₂ β γ i₂ z₂ x₂ s₂)
    (hz₁ : z₁ = φ₁ * M) (hz₂ : z₂ = φ₂ * M) : φ₁ < φ₂ := by
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  obtain ⟨-, rfl, e₁, -⟩ := (isLoanEq_iff hσ₁ (h12.trans hσ₂) hβ hγ).mp h₁
  obtain ⟨-, rfl, e₂, -⟩ := (isLoanEq_iff (hσ₁.trans h12) hσ₂ hβ hγ).mp h₂
  have hx0 := (xStar_spec (P := P) hi).1
  have : z₁ < z₂ := by rw [e₁, e₂]; exact mul_lt_mul_of_pos_right h12 hx0
  rw [hz₁, hz₂] at this
  exact lt_of_mul_lt_mul_right this hM.le

/-- Nosal and Rocheteau (2011), p. 219: sellers "are indifferent in terms of accumulating money
or not in the CM and lending it": at `i_ℓ = (γ − β)/β` the net return `−γz + β(1 + i_ℓ)z` of
carrying `z` and lending it is zero. -/
theorem seller_lend_indifferent {β γ : ℝ} (hβ : 0 < β) (z : ℝ) :
    -γ * z + β * (1 + (γ - β) / β) * z = 0 := by
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 219: the exact form of "`i_ℓ = (γ − β)/β ≈ (γ − 1) + r`":
with `r = 1/β − 1`, `(γ − β)/β = (γ − 1) + r + (γ − 1)r`. -/
theorem fisher_identity {β γ : ℝ} (hβ : 0 < β) :
    (γ - β) / β = (γ - 1) + (1 / β - 1) + (γ - 1) * (1 / β - 1) := by
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 219, the Fisher effect: `d i_ℓ/dγ = 1/β = 1 + r`, so the
effect of inflation on the loan rate is one-to-one up to the factor `1 + r`. -/
theorem hasDerivAt_fisher (β γ : ℝ) :
    HasDerivAt (fun g => (g - β) / β) (1 + (1 / β - 1)) γ := by
  have h := ((hasDerivAt_id' γ).sub_const β).div_const β
  refine h.congr_deriv ?_
  ring

/-! ### Instance: `u = 2√q`, `c = q` -/

open NosalRocheteau.Environment.Examples in
/-- Nosal and Rocheteau (2011), p. 218, with `u = 2√q`, `c = q`: `x*(1) = q(1) = 1/4`. -/
theorem sqrtLinear_xStar_one : xStar sqrtLinear 1 = 1 / 4 := by
  have h := (qD_mem sqrtLinear_smooth one_pos one_pos).2
  rw [sqrtLinear_qD one_pos one_pos] at h
  rw [xStar, ← h]
  change ((1 : ℝ) / (1 + 1)) ^ 2 = 1 / 4
  norm_num

open NosalRocheteau.Environment.Examples in
/-- Nosal and Rocheteau (2011), pp. 216–219, with `u = 2√q`, `c = q`, `β = 1/2`, `γ = 1`
(`r = 1`) and `σ = 1/2`: the equilibrium has `i_ℓ = 1`, `x = q = 1/4`, `z = 1/8`, `s = 1/8`. -/
theorem sqrtLinear_isLoanEq : IsLoanEq sqrtLinear (1 / 2) (1 / 2) 1 1 (1 / 8) (1 / 4) (1 / 8) := by
  rw [isLoanEq_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    show ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 by norm_num, sqrtLinear_xStar_one]
  norm_num

open NosalRocheteau.Environment.Examples in
/-- Nosal and Rocheteau (2011), (8.32), p. 214, with `u = 2√q`, `c = q`, `σ = 1/2`, `r = 1`:
without a loan market `q = 1/9 < 1/4`. -/
theorem sqrtLinear_qnoloan : qD sqrtLinear (1 / 2) 1 = 1 / 9 ∧ qD sqrtLinear (1 / 2) 1 < 1 / 4 := by
  rw [sqrtLinear_qD (by norm_num) one_pos]
  norm_num

end NosalRocheteau.MoneyCredit.LoanMarket
