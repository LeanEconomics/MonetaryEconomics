/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NROptimumQuantity.FriedmanRule

/-!
# Interest on currency

Nosal and Rocheteau (2011), Chapter 6, Section 6.2 "Interest on Currency", pp. 133–135,
eqs. (6.9)–(6.18).

The government pays interest `i_m ≥ 0` on money held at the start of the CM and finances it,
with the lump-sum transfer `T`, by money creation (6.9): `T = (γ − 1 − i_m) φ_t M_t`
(`transfer_ioc`), so `T = 0` iff `i_m = γ − 1` (`transfer_zero_iff`). Substituting the budget
constraint (6.11) and (6.12) into (6.10) gives (6.13) (`cm_objective_ioc`); with
`W^b(z) = (1 + i_m) z + W^b(0)` the DM value is (6.14) (`dm_value_ioc`).
The buyer's problem (6.15) is `β` times (6.16)
`max_z −[(γ − β(1 + i_m))/β] z + σ S((1 + i_m) z)` (`obj615_eq`), where `S` is the
take-it-or-leave-it surplus. In the units `(1 + i_m) z` that the seller values, (6.16) is the
money-demand problem (6.6) with the effective nominal rate
`ι = [γ − β(1 + i_m)]/[β(1 + i_m)]` (`iEff`, `obj616_eq_demandObj`, `isMaxOn_obj616_iff`).

* `γ ≥ β(1 + i_m)` is needed: otherwise (6.16) has no solution (`not_exists_of_lt`).
* **Corrected (6.17).** For `γ > β(1 + i_m)` the solution is unique,
  `z = c(q)/(1 + i_m)` (`isMaxOn_obj616_iff_of_lt`), and the traded `q` solves
  `u'(q)/c'(q) = 1 + [γ − β(1 + i_m)]/[σ β (1 + i_m)]` (`ratio_617`, `eq_617_iff`). **Printed
  error 2 (p. 134):** the printed `1 + σ [γ − β(1 + i_m)]/[β(1 + i_m)]` puts `σ` in the
  numerator; at `γ = 1.05`, `i_m = 0`, `σ = 1/2`, `β = 0.9` the true ratio is `4/3`, the printed
  one `13/12` (`printed_617_false`, with `u = 2√q`, `c = q`: `sqrtLinear_617`).
* **(6.18).** The traded quantity is `q*` iff `γ = β(1 + i_m)` (`efficient_iff_618`,
  `traded_eq_qstar_iff`); with `i_m = 0` this is `γ = β` (`im_zero_618`), and with a constant
  money supply `γ = 1` it is `i_m = r` (`gamma_one_618`). The rate of return of currency is
  `(1 + i_m)/γ` and (6.18) says it equals `1/β = 1 + r` (`returnOnCurrency_618`).
* **`T = 0` (p. 134).** If interest is financed by money creation alone, `ι = r` for every
  `γ > 0` (`iEff_T_zero`), so `u'/c' = 1 + r/σ` (`ratio_T_zero`) and the traded quantity is the
  Ch 4 steady state `q^ss`, independent of `i_m = γ − 1` and of `γ` (`traded_T_zero`), and
  below `q*`.
  **Printed error 3 (p. 134):** "`u'/c' = 1 + r`" holds only if `σ = 1`
  (`ratio_T_zero_eq_one_add_r_iff`); at `σ = 1/2`, `β = 0.9` the true ratio is `11/9`, the
  printed one `10/9` (`printed_T_zero_false`).
-/

namespace NosalRocheteau.OptimumQuantity.InterestOnCurrency

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.OptimumQuantity.FriedmanRule

/-! ### The government budget and the CM problem, (6.9)–(6.14) -/

/-- Nosal and Rocheteau (2011), eq. (6.9), p. 133: the government budget constraint
`T + i_m φ_t M_t = φ_t (M_{t+1} − M_t)` with `M_{t+1} = γ M_t` gives `T = (γ − 1 − i_m) φ_t M_t`. -/
theorem transfer_ioc {T im φ M γ : ℝ} (h : T + im * φ * M = φ * (γ * M - M)) :
    T = (γ - 1 - im) * φ * M := by
  linear_combination h

/-- Nosal and Rocheteau (2011), eq. (6.9), p. 134: with `φ_t M_t ≠ 0`, `T = 0` iff
`i_m = γ − 1` (interest financed entirely by money creation). -/
theorem transfer_zero_iff {T im φ M γ : ℝ} (hφM : φ * M ≠ 0)
    (h : T + im * φ * M = φ * (γ * M - M)) : T = 0 ↔ im = γ - 1 := by
  rw [transfer_ioc h]
  constructor
  · intro h0
    have : (γ - 1 - im) * (φ * M) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hφM
  · intro h1
    rw [h1]
    ring

/-- Nosal and Rocheteau (2011), eqs. (6.10)–(6.13), p. 133: on the budget constraint (6.11)
`x + φ_t m' = y + z (1 + i_m) + T`, with (6.12) `z' = φ_{t+1} m'` and `φ_t = γ φ_{t+1}`, the CM
objective is `T + (1 + i_m) z + [−γ z' + β V^b(z')]`, as in (6.13). -/
theorem cm_objective_ioc {x y z z' T im φt φt1 m' γ β : ℝ} (V : ℝ → ℝ)
    (hbud : x + φt * m' = y + z * (1 + im) + T) (hz' : z' = φt1 * m') (hφ : φt = γ * φt1) :
    x - y + β * V z' = T + (1 + im) * z + (-γ * z' + β * V z') := by
  subst hz' hφ
  linear_combination hbud

/-- Nosal and Rocheteau (2011), eq. (6.14), p. 133: with `W^b(x) = (1 + i_m) x + W^b(0)`, the DM
value `σ [u(q) + W^b(z − d)] + (1 − σ) W^b(z)` equals `σ [u(q) − (1 + i_m) d] + W^b(z)`; under
take-it-or-leave-it `(1 + i_m) d = c(q)` this is `σ [u(q) − c(q)] + W^b(z)`. -/
theorem dm_value_ioc {σ uq d z im W0 : ℝ} (W : ℝ → ℝ) (hW : ∀ x, W x = (1 + im) * x + W0) :
    σ * (uq + W (z - d)) + (1 - σ) * W z = σ * (uq - (1 + im) * d) + W z := by
  rw [hW (z - d), hW z]
  ring

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), eq. (6.15), p. 134: the buyer's objective
`−γ z + σ β [u(q) − c(q)] + β (1 + i_m) z`, with `q` bought by take-it-or-leave-it offer with
real balances worth `(1 + i_m) z`. -/
noncomputable def obj615 (β γ im σ z : ℝ) : ℝ :=
  -γ * z + σ * β * tS P ((1 + im) * z) + β * (1 + im) * z

/-- Nosal and Rocheteau (2011), eq. (6.16), p. 134: the objective
`−[(γ − β(1 + i_m))/β] z + σ [u(q) − c(q)]`. -/
noncomputable def obj616 (β γ im σ z : ℝ) : ℝ :=
  -((γ - β * (1 + im)) / β) * z + σ * tS P ((1 + im) * z)

/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134: the effective nominal rate
`ι = [γ − β(1 + i_m)]/[β(1 + i_m)]`, the cost of holding one unit of real balances as valued by
the seller. -/
noncomputable def iEff (β γ im : ℝ) : ℝ := (γ - β * (1 + im)) / (β * (1 + im))

variable {P}

/-- Nosal and Rocheteau (2011), eqs. (6.15)–(6.16), p. 134: (6.15) is `β` times (6.16). -/
theorem obj615_eq {β : ℝ} (hβ : 0 < β) (γ im σ z : ℝ) :
    obj615 P β γ im σ z = β * obj616 P β γ im σ z := by
  unfold obj615 obj616
  field_simp
  ring

/-- Nosal and Rocheteau (2011), eqs. (6.15)–(6.16), p. 134: (6.15) and (6.16) have the same
solutions. -/
theorem isMaxOn_obj615_iff {β : ℝ} (hβ : 0 < β) (γ im σ z : ℝ) :
    IsMaxOn (obj615 P β γ im σ) (Set.Ici 0) z ↔ IsMaxOn (obj616 P β γ im σ) (Set.Ici 0) z :=
  isMaxOn_affine_iff (b := 0) hβ (fun x => by rw [obj615_eq hβ, add_zero])

/-- Nosal and Rocheteau (2011), eq. (6.16), p. 134: in the units `(1 + i_m) z`, (6.16) is the
money-demand objective (6.6) at the effective rate `ι`. -/
theorem obj616_eq_demandObj {β im : ℝ} (hk : 0 < 1 + im) (γ σ z : ℝ) :
    obj616 P β γ im σ z = demandObj (tS P) σ (iEff β γ im) ((1 + im) * z) := by
  unfold obj616 demandObj iEff
  have hk' := hk.ne'
  field_simp

/-- Nosal and Rocheteau (2011), eq. (6.16), p. 134 (change of units): for `k > 0`, `z` maximises
`F(k z)` over `z ≥ 0` iff `k z` maximises `F` over `[0, ∞)`. -/
theorem isMaxOn_comp_mul_iff {F : ℝ → ℝ} {k z : ℝ} (hk : 0 < k) :
    IsMaxOn (fun x => F (k * x)) (Set.Ici 0) z ↔ IsMaxOn F (Set.Ici 0) (k * z) := by
  simp only [isMaxOn_iff, Set.mem_Ici]
  constructor
  · intro H y hy
    have := H (y / k) (div_nonneg hy hk.le)
    rwa [mul_div_cancel₀ y hk.ne'] at this
  · intro H x hx
    exact H (k * x) (mul_nonneg hk.le hx)

/-- Nosal and Rocheteau (2011), eq. (6.16), p. 134: `z` solves (6.16) iff `(1 + i_m) z` solves
the money-demand problem (6.6) at the effective rate `ι`. -/
theorem isMaxOn_obj616_iff {β γ im σ z : ℝ} (hk : 0 < 1 + im) :
    IsMaxOn (obj616 P β γ im σ) (Set.Ici 0) z ↔
      IsMaxOn (demandObj (tS P) σ (iEff β γ im)) (Set.Ici 0) ((1 + im) * z) := by
  have hfun : obj616 P β γ im σ = fun x => demandObj (tS P) σ (iEff β γ im) ((1 + im) * x) :=
    funext fun x => obj616_eq_demandObj hk γ σ x
  rw [hfun]
  exact isMaxOn_comp_mul_iff hk

/-- Nosal and Rocheteau (2011), p. 134: `ι ≥ 0` iff `γ ≥ β(1 + i_m)`. -/
theorem iEff_nonneg_iff {β γ im : ℝ} (hβ : 0 < β) (hk : 0 < 1 + im) :
    0 ≤ iEff β γ im ↔ β * (1 + im) ≤ γ := by
  unfold iEff
  rw [div_nonneg_iff]
  have hb : 0 < β * (1 + im) := mul_pos hβ hk
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · linarith
    · linarith
  · intro h; left; exact ⟨by linarith, hb.le⟩

/-- Nosal and Rocheteau (2011), p. 134: `ι > 0` iff `γ > β(1 + i_m)`. -/
theorem iEff_pos_iff {β γ im : ℝ} (hβ : 0 < β) (hk : 0 < 1 + im) :
    0 < iEff β γ im ↔ β * (1 + im) < γ := by
  have hb : 0 < β * (1 + im) := mul_pos hβ hk
  unfold iEff
  constructor
  · intro h; by_contra h'; push Not at h'
    exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le))
  · intro h; exact div_pos (by linarith) hb

/-- Nosal and Rocheteau (2011), p. 134: `ι = 0` iff `γ = β(1 + i_m)`. -/
theorem iEff_eq_zero_iff {β γ im : ℝ} (hβ : 0 < β) (hk : 0 < 1 + im) :
    iEff β γ im = 0 ↔ γ = β * (1 + im) := by
  have hb : 0 < β * (1 + im) := mul_pos hβ hk
  unfold iEff
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hb.ne'
  · intro h; left; linarith

/-- Nosal and Rocheteau (2011), p. 134: "We must assume that `γ ≥ β(1 + i_m)`; otherwise, the
buyer's problem has no solution." -/
theorem not_exists_of_lt {β γ im σ : ℝ} (hβ : 0 < β) (hk : 0 < 1 + im) (hσ : 0 ≤ σ)
    (hγ : γ < β * (1 + im)) : ¬ ∃ z, IsMaxOn (obj616 P β γ im σ) (Set.Ici 0) z := by
  rintro ⟨z, hz⟩
  have hneg : iEff β γ im < 0 := by
    by_contra h; push Not at h
    have := (iEff_nonneg_iff hβ hk).mp h
    linarith
  exact tioli_not_exists_of_neg hσ hneg ⟨_, (isMaxOn_obj616_iff hk).mp hz⟩

/-! ### The first-order condition (6.17), corrected -/

/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134: for `γ > β(1 + i_m)` the unique solution of
(6.16) is `z = c(q)/(1 + i_m)` with `q = q(ι)` the take-it-or-leave-it quantity at rate `ι`. -/
theorem isMaxOn_obj616_iff_of_lt {β γ im σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β)
    (hk : 0 < 1 + im) (hγ : β * (1 + im) < γ) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (obj616 P β γ im σ) (Set.Ici 0) z ↔
      z = P.c (qD P σ (iEff β γ im)) / (1 + im) := by
  rw [isMaxOn_obj616_iff hk,
    tioli_isMaxOn_iff hS hσ ((iEff_pos_iff hβ hk).mpr hγ) (mul_nonneg hk.le hz),
    eq_div_iff hk.ne', mul_comm]

/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134 (corrected): at the solution of (6.16) the
traded quantity `q` satisfies `u'(q)/c'(q) = 1 + [γ − β(1 + i_m)]/[σ β (1 + i_m)]`. -/
theorem ratio_617 {β γ im σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hk : 0 < 1 + im)
    (hγ : β * (1 + im) < γ) {z : ℝ} (hz : 0 ≤ z)
    (hmax : IsMaxOn (obj616 P β γ im σ) (Set.Ici 0) z) :
    tq P ((1 + im) * z) = qD P σ (iEff β γ im) ∧
      ratio P (tq P ((1 + im) * z)) = 1 + (γ - β * (1 + im)) / (σ * β * (1 + im)) := by
  have hi := (iEff_pos_iff hβ hk).mpr hγ
  have hz' := (isMaxOn_obj616_iff_of_lt hS hσ hβ hk hγ hz).mp hmax
  have hq : tq P ((1 + im) * z) = qD P σ (iEff β γ im) := by
    have hm := (qD_mem hS hσ hi).1
    rw [hz', mul_div_cancel₀ _ hk.ne',
      tq_of_lt (P.c_strictMonoOn (Set.mem_Ici.mpr hm.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hm.2),
      P.cinv_c hm.1.le]
  refine ⟨hq, ?_⟩
  rw [hq, ratio_qD hS hσ hi, iEff]
  congr 1
  field_simp

/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134 (corrected): for `γ > β(1 + i_m)`, a positive
`q` solves the corrected (6.17) iff it is the traded quantity `q(ι)`. -/
theorem eq_617_iff {β γ im σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hk : 0 < 1 + im)
    (hγ : β * (1 + im) < γ) {q : ℝ} (hq : 0 < q) :
    ratio P q = 1 + (γ - β * (1 + im)) / (σ * β * (1 + im)) ↔ q = qD P σ (iEff β γ im) := by
  have hi := (iEff_pos_iff hβ hk).mpr hγ
  have he : (γ - β * (1 + im)) / (σ * β * (1 + im)) = iEff β γ im / σ := by
    unfold iEff
    field_simp
  rw [he]
  exact eq_qD_iff hS hσ hi hq

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134, as printed:
`1 + σ [γ − β(1 + i_m)]/[β(1 + i_m)]`. -/
noncomputable def printedRatio617 (β γ im σ : ℝ) : ℝ := 1 + σ * (γ - β * (1 + im)) / (β * (1 + im))

/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134, printed error 2: at `γ = 21/20`, `i_m = 0`,
`σ = 1/2`, `β = 9/10`, for any smooth preferences the traded quantity has `u'/c' = 4/3`, while the
printed right-hand side is `13/12`. -/
theorem printed_617_false (hS : P.Smooth) :
    ratio P (qD P (1 / 2) (iEff (9 / 10) (21 / 20) 0)) = 4 / 3 ∧
      printedRatio617 (9 / 10) (21 / 20) 0 (1 / 2) = 13 / 12 ∧
      ratio P (qD P (1 / 2) (iEff (9 / 10) (21 / 20) 0)) ≠
        printedRatio617 (9 / 10) (21 / 20) 0 (1 / 2) := by
  have hi : iEff (9 / 10) (21 / 20) 0 = 1 / 6 := by unfold iEff; norm_num
  have h1 : ratio P (qD P (1 / 2) (iEff (9 / 10) (21 / 20) 0)) = 4 / 3 := by
    rw [ratio_qD hS (by norm_num) (by rw [hi]; norm_num), hi]
    norm_num
  have h2 : printedRatio617 (9 / 10) (21 / 20) 0 (1 / 2) = 13 / 12 := by
    unfold printedRatio617; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134, printed error 2 with `u = 2√q`, `c = q`: at
`γ = 21/20`, `i_m = 0`, `σ = 1/2`, `β = 9/10` the traded quantity is `q = 9/16` and
`u'(q)/c'(q) = 1/√q = 4/3 ≠ 13/12`. -/
theorem sqrtLinear_617 :
    qD Examples.sqrtLinear (1 / 2) (iEff (9 / 10) (21 / 20) 0) = 9 / 16 ∧
      1 / Real.sqrt (9 / 16) = (4 / 3 : ℝ) ∧ (4 / 3 : ℝ) ≠ 13 / 12 := by
  have hi : iEff (9 / 10) (21 / 20) 0 = 1 / 6 := by unfold iEff; norm_num
  refine ⟨?_, ?_, by norm_num⟩
  · rw [hi, sqrtLinear_qD (by norm_num) (by norm_num)]
    norm_num
  · rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-! ### Efficiency (6.18) -/

/-- Nosal and Rocheteau (2011), eq. (6.18), p. 134: for `γ ≥ β(1 + i_m)`, the equilibrium
quantity at the effective rate is `q*` iff `γ = β(1 + i_m)`. -/
theorem efficient_iff_618 {β γ im σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β)
    (hk : 0 < 1 + im) (hγ : β * (1 + im) ≤ γ) :
    qEq P σ (iEff β γ im) = P.qstar ↔ γ = β * (1 + im) := by
  constructor
  · intro h
    by_contra hne
    have hlt : β * (1 + im) < γ := lt_of_le_of_ne hγ (Ne.symm hne)
    have := (qEq_mem_of_pos hS hσ ((iEff_pos_iff hβ hk).mpr hlt)).2
    linarith
  · intro h
    rw [(iEff_eq_zero_iff hβ hk).mpr h, qEq_zero hσ]

/-- Nosal and Rocheteau (2011), eq. (6.18), p. 134: for `γ ≥ β(1 + i_m)` and any solution `z` of
(6.16), the traded quantity `q` (with `c(q) = min((1 + i_m) z, c(q*))`) is `q*` iff
`γ = β(1 + i_m)`. -/
theorem traded_eq_qstar_iff {β γ im σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β)
    (hk : 0 < 1 + im) (hγ : β * (1 + im) ≤ γ) {z : ℝ} (hz : 0 ≤ z)
    (hmax : IsMaxOn (obj616 P β γ im σ) (Set.Ici 0) z) :
    tq P ((1 + im) * z) = P.qstar ↔ γ = β * (1 + im) := by
  constructor
  · intro h
    by_contra hne
    have hlt : β * (1 + im) < γ := lt_of_le_of_ne hγ (Ne.symm hne)
    have h1 := (ratio_617 hS hσ hβ hk hlt hz hmax).1
    have := (qD_mem hS hσ ((iEff_pos_iff hβ hk).mpr hlt)).1.2
    rw [← h1, h] at this
    exact lt_irrefl _ this
  · intro h
    have h0 := (iEff_eq_zero_iff hβ hk).mpr h
    have hm := (isMaxOn_obj616_iff hk).mp hmax
    rw [h0] at hm
    exact tq_of_isMaxOn_zero hσ (mul_nonneg hk.le hz) hm

/-- Nosal and Rocheteau (2011), eq. (6.18), p. 134: without interest on currency (`i_m = 0`)
efficiency requires `γ = β`, a contraction of the money supply. -/
theorem im_zero_618 {β γ : ℝ} : γ = β * (1 + 0) ↔ γ = β := by
  rw [add_zero, mul_one]

/-- Nosal and Rocheteau (2011), eq. (6.18), p. 134: with a constant money supply `γ = 1`,
efficiency `1 = β(1 + i_m)` holds iff `i_m = r`. -/
theorem gamma_one_618 {β im : ℝ} (hβ : 0 < β) : (1 : ℝ) = β * (1 + im) ↔ im = Env.rate β := by
  unfold Env.rate
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Nosal and Rocheteau (2011), p. 134: the gross rate of return of currency `(1 + i_m)/γ`. -/
noncomputable def returnOnCurrency (γ im : ℝ) : ℝ := (1 + im) / γ

/-- Nosal and Rocheteau (2011), eq. (6.18), p. 134: (6.18) says the rate of return of currency
equals the rate of time preference, `(1 + i_m)/γ = 1/β = 1 + r` (for `γ > 0`). -/
theorem returnOnCurrency_618 {β γ im : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    γ = β * (1 + im) ↔ returnOnCurrency γ im = 1 + Env.rate β := by
  unfold returnOnCurrency Env.rate
  rw [add_sub_cancel, div_eq_iff hγ.ne']
  constructor
  · intro h
    rw [h]
    field_simp
  · intro h
    rw [h]
    field_simp

/-! ### No lump-sum transfers: `T = 0` -/

/-- Nosal and Rocheteau (2011), p. 134: with `T = 0`, `i_m = γ − 1` and the effective rate is
`ι = r` for every `γ > 0`. -/
theorem iEff_T_zero {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    iEff β γ (γ - 1) = Env.rate β := by
  unfold iEff Env.rate
  rw [add_sub_cancel]
  field_simp

/-- Nosal and Rocheteau (2011), p. 134 (corrected): with `T = 0` and `0 < β < 1`, for every
`γ > 0` the traded quantity satisfies `u'(q)/c'(q) = 1 + r/σ`. -/
theorem ratio_T_zero {β γ σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβ1 : β < 1)
    (hγ : 0 < γ) :
    ratio P (qD P σ (iEff β γ (γ - 1))) = 1 + Env.rate β / σ := by
  rw [iEff_T_zero hβ hγ, ratio_qD hS hσ (Env.rate_pos hβ hβ1)]

/-- Nosal and Rocheteau (2011), p. 135: with `T = 0` and `0 < β < 1`, for every `γ > 0` and every
solution `z` of (6.16), the traded quantity is the Ch 4 steady-state quantity `q^ss(σ, r)`,
independent of `i_m = γ − 1` and inefficiently low. -/
theorem traded_T_zero {β γ σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβ1 : β < 1)
    (hγ : 0 < γ) {z : ℝ} (hz : 0 ≤ z)
    (hmax : IsMaxOn (obj616 P β γ (γ - 1) σ) (Set.Ici 0) z) :
    tq P ((1 + (γ - 1)) * z) = qD P σ (Env.rate β) ∧ qD P σ (Env.rate β) < P.qstar := by
  have hk : 0 < 1 + (γ - 1) := by linarith
  have hlt : β * (1 + (γ - 1)) < γ := by
    rw [add_sub_cancel]
    nlinarith
  refine ⟨?_, (qD_mem hS hσ (Env.rate_pos hβ hβ1)).1.2⟩
  rw [(ratio_617 hS hσ hβ hk hlt hz hmax).1, iEff_T_zero hβ hγ]

/-- Nosal and Rocheteau (2011), p. 134, printed error 3: with `r > 0`, `1 + r/σ = 1 + r` iff
`σ = 1`. -/
theorem ratio_T_zero_eq_one_add_r_iff {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    1 + r / σ = 1 + r ↔ σ = 1 := by
  constructor
  · intro h
    have h1 : r / σ = r := by linarith
    rw [div_eq_iff hσ.ne'] at h1
    have : r * (σ - 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h2 | h2
    · exact absurd h2 hr.ne'
    · linarith
  · rintro rfl
    rw [div_one]

/-- Nosal and Rocheteau (2011), p. 134, printed error 3: the printed "`u'(q)/c'(q) = 1 + r`" is
false: with `T = 0`, `σ = 1/2`, `β = 9/10` (`r = 1/9`) and any `γ > 0`, the traded quantity has
`u'/c' = 11/9`, not `1 + r = 10/9`. -/
theorem printed_T_zero_false {γ : ℝ} (hS : P.Smooth) (hγ : 0 < γ) :
    ratio P (qD P (1 / 2) (iEff (9 / 10) γ (γ - 1))) = 11 / 9 ∧ 1 + Env.rate (9 / 10) = 10 / 9 ∧
      ratio P (qD P (1 / 2) (iEff (9 / 10) γ (γ - 1))) ≠ 1 + Env.rate (9 / 10) := by
  have hr : Env.rate (9 / 10) = 1 / 9 := by unfold Env.rate; norm_num
  have h1 : ratio P (qD P (1 / 2) (iEff (9 / 10) γ (γ - 1))) = 11 / 9 := by
    rw [ratio_T_zero hS (by norm_num) (by norm_num) (by norm_num) hγ, hr]
    norm_num
  have h2 : 1 + Env.rate (9 / 10) = 10 / 9 := by rw [hr]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end NosalRocheteau.OptimumQuantity.InterestOnCurrency
