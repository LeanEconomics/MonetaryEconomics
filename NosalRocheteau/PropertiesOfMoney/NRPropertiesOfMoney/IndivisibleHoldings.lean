/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRPropertiesOfMoney.Reservation

/-!
# Optimal holdings of indivisible money

Nosal and Rocheteau (2011), Chapter 5, Appendix "Optimal Choice of Money Holdings in the
Indivisible Money Model", pp. 121–122.

A buyer with `m` indivisible units and shock `ε` spends `d ∈ {0, …, m}` units for the quantity
`c⁻¹(φd)`; spending the `d`-th unit is worthwhile iff `ε ≥ ε_{R,d} = φ / [u∘c⁻¹(φd) −
u∘c⁻¹(φ(d−1))]` (`spend_iff`), and `ε_{R,d}` is strictly increasing in `d` by strict concavity of
`u∘c⁻¹` (`epsRd_lt_succ`). His best DM surplus with `m` units is
`max_{d ≤ m} [ε u∘c⁻¹(φd) − φd]` (`best_isGreatest`), equal to the `d` of the book's interval
decomposition when `ε ∈ [ε_{R,d}, ε_{R,d+1})` (`best_eq_of_mem`). With `υ(m) = σ ∫ (best) dF`:

* `υ(m) − υ(m−1) = σ ∫_{ε_{R,m}}^∞ [ε Δg_m − φ] dF = σ Δg_m ∫_{ε_{R,m}}^∞ (ε − ε_{R,m}) dF
  = σ Δg_m ∫_{ε_{R,m}}^∞ [1 − F(ε)] dε`, `Δg_m = u∘c⁻¹(φm) − u∘c⁻¹(φ(m−1))`
  (`upsilon_succ_sub`, `upsilon_succ_sub_tail`, `upsilon_succ_sub_layercake`);
* it is nonincreasing in `m`, strictly where the tail is positive (`marginal_antitone`,
  `marginal_strictAnti`);
* the optimality inequalities are `σ ∫_{ε_{R,m}}^∞ (1 − F) ≥ r ε_{R,m}` and
  `σ ∫_{ε_{R,m+1}}^∞ (1 − F) ≤ r ε_{R,m+1}` (`marginal_ge_iff`, `marginal_le_iff`);
* with a currency shortage, at the value of money solving (5.5) buyers are indifferent between
  `0` and `1` unit and strictly prefer `1` to `2`, and `m = 1` maximises `υ(m) − rφm` over all
  `m ∈ ℕ` (`holdings_optimal`).

The appendix (and this module) does not show that the money market clears with a fraction `M` of
buyers holding one unit, nor the existence of `φ` (see the module on the reservation rule,
`exists_eq55_iff`).
-/

namespace NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings

open MeasureTheory Filter Topology ProbabilityTheory NosalRocheteau.Environment
open NosalRocheteau.Environment.Prefs NosalRocheteau.PropertiesOfMoney.Reservation
open NosalRocheteau.PropertiesOfMoney.Reservation.Rule
open NosalRocheteau.PropertiesOfMoney.Reservation.Shock
open NosalRocheteau.PropertiesOfMoney.Reservation.Value

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 121: the utility gain of the `(n+1)`-th unit,
`Δg_{n+1} = u∘c⁻¹(φ(n+1)) − u∘c⁻¹(φn)`. -/
noncomputable def gstep (φ : ℝ) (n : ℕ) : ℝ := ucinv P (φ * (n + 1)) - ucinv P (φ * n)

/-- Nosal and Rocheteau (2011), p. 121: the threshold for spending the `d`-th unit,
`ε_{R,d} = φ / [u∘c⁻¹(φd) − u∘c⁻¹(φ(d−1))]`. -/
noncomputable def epsRd (φ : ℝ) (d : ℕ) : ℝ := φ / (ucinv P (φ * d) - ucinv P (φ * (d - 1)))

/-- Nosal and Rocheteau (2011), p. 121: the buyer's surplus from spending `d` units,
`ε u∘c⁻¹(φd) − φd`. -/
noncomputable def payoff (φ ε : ℝ) (d : ℕ) : ℝ := ε * ucinv P (φ * d) - φ * d

/-- Nosal and Rocheteau (2011), p. 121: the gain from spending the `(n+1)`-th unit,
`ε Δg_{n+1} − φ`. -/
noncomputable def delta (φ ε : ℝ) (n : ℕ) : ℝ := ε * gstep P φ n - φ

/-- Nosal and Rocheteau (2011), p. 121: the best DM surplus with `m` units,
`Σ_{n < m} max(ε Δg_{n+1} − φ, 0)` (`= max_{d ≤ m}` of `payoff`, `best_isGreatest`). -/
noncomputable def best (φ ε : ℝ) (m : ℕ) : ℝ := ∑ n ∈ Finset.range m, max (delta P φ ε n) 0

/-- Nosal and Rocheteau (2011), p. 121: the expected DM surplus of a buyer with `m` units,
`υ(m) = σ ∫ max_{d ≤ m} [ε u∘c⁻¹(φd) − φd] dF(ε)`. -/
noncomputable def upsilon (μ : Measure ℝ) (σ φ : ℝ) (m : ℕ) : ℝ := σ * ∫ ε, best P φ ε m ∂μ

variable {P}

/-- Nosal and Rocheteau (2011), p. 121: `ε_{R,n+1} = φ / Δg_{n+1}`. -/
theorem epsRd_succ (φ : ℝ) (n : ℕ) : epsRd P φ (n + 1) = φ / gstep P φ n := by
  rw [epsRd, gstep]; push_cast; ring_nf

/-- Nosal and Rocheteau (2011), p. 121: `ε_{R,1} = ε_R(φ)`. -/
theorem epsRd_one (φ : ℝ) : epsRd P φ 1 = epsR P φ := by
  rw [epsRd, epsR]; simp [ucinv_zero]

/-- Nosal and Rocheteau (2011), p. 121: `Δg_{n+1} > 0`. -/
theorem gstep_pos {φ : ℝ} (hφ : 0 < φ) (n : ℕ) : 0 < gstep P φ n := by
  have h := P.u_cinv_strictMonoOn (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ φ * n))
    (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ φ * (n + 1))) (by nlinarith)
  simp only at h
  rw [gstep, ucinv, ucinv]
  linarith

/-- Nosal and Rocheteau (2011), p. 121: by strict concavity of `u∘c⁻¹`, `Δg_{n+2} < Δg_{n+1}`. -/
theorem gstep_succ_lt {φ : ℝ} (hφ : 0 < φ) (n : ℕ) : gstep P φ (n + 1) < gstep P φ n := by
  have h := P.u_cinv_strictConcaveOn.2 (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ φ * n))
    (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ φ * (n + 2))) (by nlinarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have hmid : 1 / 2 * (φ * n) + 1 / 2 * (φ * (n + 2)) = φ * (n + 1) := by ring
  rw [hmid] at h
  simp only [gstep, ucinv]
  push_cast
  have e : φ * ((n : ℝ) + 1 + 1) = φ * (n + 2) := by ring
  rw [e]
  linarith

/-- Nosal and Rocheteau (2011), p. 121: `Δg` is nonincreasing. -/
theorem gstep_antitone {φ : ℝ} (hφ : 0 < φ) : Antitone (gstep P φ) :=
  antitone_nat_of_succ_le fun n => (gstep_succ_lt hφ n).le

/-- Nosal and Rocheteau (2011), p. 121: "`ε_{R,d}` is increasing in `d`":
`ε_{R,n+1} < ε_{R,n+2}`. -/
theorem epsRd_lt_succ {φ : ℝ} (hφ : 0 < φ) (n : ℕ) : epsRd P φ (n + 1) < epsRd P φ (n + 2) := by
  rw [epsRd_succ, show n + 2 = (n + 1) + 1 by ring, epsRd_succ]
  exact div_lt_div_of_pos_left hφ (gstep_pos hφ (n + 1)) (gstep_succ_lt hφ n)

/-- Nosal and Rocheteau (2011), p. 121: `d ↦ ε_{R,d}` is strictly increasing on `d ≥ 1`. -/
theorem epsRd_strictMono {φ : ℝ} (hφ : 0 < φ) : StrictMono fun n : ℕ => epsRd P φ (n + 1) :=
  strictMono_nat_of_lt_succ fun n => epsRd_lt_succ hφ n

/-- Nosal and Rocheteau (2011), p. 121: `payoff(n+1) = payoff(n) + (ε Δg_{n+1} − φ)`. -/
theorem payoff_succ (φ ε : ℝ) (n : ℕ) :
    payoff P φ ε (n + 1) = payoff P φ ε n + delta P φ ε n := by
  rw [payoff, payoff, delta, gstep]; push_cast; ring

/-- Nosal and Rocheteau (2011), p. 121: spending nothing gives `0`. -/
theorem payoff_zero (φ ε : ℝ) : payoff P φ ε 0 = 0 := by simp [payoff, ucinv_zero]

/-- Nosal and Rocheteau (2011), p. 121: the buyer is willing to spend the `(n+1)`-th unit,
`ε u∘c⁻¹(φ(n+1)) − φ(n+1) ≥ ε u∘c⁻¹(φn) − φn`, iff `ε ≥ ε_{R,n+1}`. -/
theorem spend_iff {φ ε : ℝ} (hφ : 0 < φ) (n : ℕ) :
    payoff P φ ε n ≤ payoff P φ ε (n + 1) ↔ epsRd P φ (n + 1) ≤ ε := by
  rw [payoff_succ, epsRd_succ, div_le_iff₀ (gstep_pos hφ n), delta]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 121: for `ε ≥ 0` the gains `ε Δg_{n+1} − φ` are
nonincreasing in `n`. -/
theorem delta_antitone {φ ε : ℝ} (hφ : 0 < φ) (hε : 0 ≤ ε) : Antitone (delta P φ ε) :=
  fun _ _ h => by
    simp only [delta]
    have := gstep_antitone (P := P) hφ h
    nlinarith

/-- Nosal and Rocheteau (2011), p. 121: `best(m+1) = best(m) + max(ε Δg_{m+1} − φ, 0)`. -/
theorem best_succ (φ ε : ℝ) (m : ℕ) :
    best P φ ε (m + 1) = best P φ ε m + max (delta P φ ε m) 0 := by
  rw [best, best, Finset.sum_range_succ]

/-- Nosal and Rocheteau (2011), p. 121: `best` attains its value at some `d ≤ m` after which
spending stops. -/
theorem best_attained {φ ε : ℝ} (hφ : 0 < φ) (hε : 0 ≤ ε) (m : ℕ) :
    ∃ d ≤ m, best P φ ε m = payoff P φ ε d ∧ (d < m → delta P φ ε d ≤ 0) := by
  induction m with
  | zero => exact ⟨0, le_rfl, by simp [best, payoff_zero], fun h => absurd h (lt_irrefl 0)⟩
  | succ m ih =>
    obtain ⟨d, hdm, hbd, hstop⟩ := ih
    rcases hdm.lt_or_eq with hlt | heq
    · have hneg : delta P φ ε m ≤ 0 := (delta_antitone hφ hε hlt.le).trans (hstop hlt)
      refine ⟨d, by omega, ?_, fun _ => hstop hlt⟩
      rw [best_succ, hbd, max_eq_right hneg, add_zero]
    · subst heq
      by_cases hpos : 0 < delta P φ ε d
      · refine ⟨d + 1, le_rfl, ?_, fun h => absurd h (lt_irrefl _)⟩
        rw [best_succ, hbd, max_eq_left hpos.le, payoff_succ]
      · refine ⟨d, by omega, ?_, fun _ => not_lt.mp hpos⟩
        rw [best_succ, hbd, max_eq_right (not_lt.mp hpos), add_zero]

/-- Nosal and Rocheteau (2011), p. 121: `best(m) ≥ payoff(d)` for every `d ≤ m`. -/
theorem payoff_le_best (φ ε : ℝ) {d m : ℕ} (hdm : d ≤ m) : payoff P φ ε d ≤ best P φ ε m := by
  have h1 : payoff P φ ε d = ∑ n ∈ Finset.range d, delta P φ ε n := by
    induction d with
    | zero => simp [payoff_zero]
    | succ d ih => rw [payoff_succ, ih (by omega), Finset.sum_range_succ]
  rw [h1, best]
  calc ∑ n ∈ Finset.range d, delta P φ ε n ≤ ∑ n ∈ Finset.range d, max (delta P φ ε n) 0 :=
        Finset.sum_le_sum fun n _ => le_max_left _ _
    _ ≤ ∑ n ∈ Finset.range m, max (delta P φ ε n) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdm)
          fun _ _ _ => le_max_right _ _

/-- Nosal and Rocheteau (2011), p. 121: with `m` units the buyer's best DM surplus is
`max_{d ≤ m} [ε u∘c⁻¹(φd) − φd]`. -/
theorem best_isGreatest {φ ε : ℝ} (hφ : 0 < φ) (hε : 0 ≤ ε) (m : ℕ) :
    IsGreatest ((payoff P φ ε) '' Set.Iic m) (best P φ ε m) := by
  obtain ⟨d, hdm, hbd, -⟩ := best_attained (P := P) hφ hε m
  exact ⟨⟨d, hdm, hbd.symm⟩, fun _ ⟨d', hd', he⟩ => he ▸ payoff_le_best φ ε hd'⟩

/-- Nosal and Rocheteau (2011), p. 121 (definition of `υ(m)`): for `ε ∈ [ε_{R,d}, ε_{R,d+1})`
(with `ε_{R,0}` read as `−∞` and `ε_{R,m+1}` as `+∞`) the buyer spends exactly `d ≤ m` units:
`best(m) = ε u∘c⁻¹(φd) − φd`. -/
theorem best_eq_of_mem {φ ε : ℝ} (hφ : 0 < φ) {d m : ℕ} (hdm : d ≤ m)
    (hlo : d = 0 ∨ epsRd P φ d ≤ ε) (hhi : d = m ∨ ε < epsRd P φ (d + 1)) :
    best P φ ε m = payoff P φ ε d := by
  have hgain : ∀ n < d, 0 ≤ delta P φ ε n := by
    intro n hn
    rcases hlo with h0 | hle
    · omega
    · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      have hmono : epsRd P φ (n + 1) ≤ epsRd P φ (k + 1) :=
        (epsRd_strictMono (P := P) hφ).monotone (by omega)
      have := (spend_iff (P := P) (ε := ε) hφ n).mpr (hmono.trans hle)
      rw [payoff_succ] at this
      linarith
  have hloss : ∀ n, d ≤ n → n < m → delta P φ ε n ≤ 0 := by
    intro n hdn hnm
    rcases hhi with heq | hlt
    · omega
    · have hmono : epsRd P φ (d + 1) ≤ epsRd P φ (n + 1) :=
        (epsRd_strictMono (P := P) hφ).monotone hdn
      have h1 : ¬ payoff P φ ε n ≤ payoff P φ ε (n + 1) := by
        rw [spend_iff hφ n]; exact not_le.mpr (hlt.trans_le hmono)
      rw [payoff_succ] at h1
      linarith [not_le.mp h1]
  have hd : best P φ ε d = payoff P φ ε d := by
    have : ∀ k ≤ d, best P φ ε k = payoff P φ ε k := by
      intro k hk
      induction k with
      | zero => simp [best, payoff_zero]
      | succ k ih =>
        rw [best_succ, ih (by omega), payoff_succ, max_eq_left (hgain k (by omega))]
    exact this d le_rfl
  have hm : ∀ k, d ≤ k → k ≤ m → best P φ ε k = best P φ ε d := by
    intro k hdk hkm
    induction k with
    | zero => rw [show d = 0 by omega]
    | succ k ih =>
      rcases hdk.lt_or_eq with h | h
      · rw [best_succ, ih (by omega) (by omega), max_eq_right (hloss k (by omega) (by omega)),
          add_zero]
      · rw [h]
  rw [hm m hdm le_rfl, hd]

variable {μ : Measure ℝ}

/-- Nosal and Rocheteau (2011), p. 122: each gain `max(ε Δg − φ, 0)` is integrable. -/
theorem integrable_gain (F : ShockDist μ) (φ : ℝ) (n : ℕ) :
    Integrable (fun ε => max (delta P φ ε n) 0) μ := by
  have := F.isProb
  exact ((F.integrable.mul_const _).sub (integrable_const φ)).sup (integrable_const 0)

/-- Nosal and Rocheteau (2011), p. 122: the best DM surplus is integrable. -/
theorem integrable_best (F : ShockDist μ) (φ : ℝ) (m : ℕ) :
    Integrable (fun ε => best P φ ε m) μ :=
  integrable_finsetSum _ fun n _ => integrable_gain F φ n

/-- Nosal and Rocheteau (2011), p. 122: "the utility gain associated with the `m`-th unit of
money" (`m = n + 1`): `υ(m) − υ(m−1) = σ ∫ max(ε Δg_m − φ, 0) dF`
`= σ ∫_{ε_{R,m}}^∞ [ε Δg_m − φ] dF`. -/
theorem upsilon_succ_sub (F : ShockDist μ) {σ φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n = σ * ∫ ε, max (delta P φ ε n) 0 ∂μ ∧
      upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n =
        σ * ∫ ε in Set.Ici (epsRd P φ (n + 1)), (ε * gstep P φ n - φ) ∂μ := by
  have h1 : upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n = σ * ∫ ε, max (delta P φ ε n) 0 ∂μ := by
    simp only [upsilon, best_succ]
    rw [integral_add (integrable_best F φ n) (integrable_gain F φ n)]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, ← integral_indicator measurableSet_Ici]
  congr 2
  funext ε
  have hg := gstep_pos (P := P) hφ n
  by_cases h : epsRd P φ (n + 1) ≤ ε
  · have : 0 ≤ delta P φ ε n := by
      rw [epsRd_succ, div_le_iff₀ hg] at h; simp only [delta]; linarith
    rw [Set.indicator_of_mem (Set.mem_Ici.mpr h), max_eq_left this]; rfl
  · have : delta P φ ε n ≤ 0 := by
      rw [epsRd_succ, div_le_iff₀ hg] at h; simp only [delta]; linarith [not_le.mp h]
    rw [Set.indicator_of_notMem (fun hm => h (Set.mem_Ici.mp hm)), max_eq_right this]

/-- Nosal and Rocheteau (2011), p. 122 ("by the definition of `ε_{R,m}`"):
`υ(m) − υ(m−1) = σ Δg_m ∫_{ε_{R,m}}^∞ (ε − ε_{R,m}) dF(ε)`. -/
theorem upsilon_succ_sub_tail (F : ShockDist μ) {σ φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n =
      σ * gstep P φ n * tailInt μ (epsRd P φ (n + 1)) := by
  have hg := gstep_pos (P := P) hφ n
  have hpt : (fun ε => max (delta P φ ε n) 0) =
      fun ε => gstep P φ n * max (ε - epsRd P φ (n + 1)) 0 := by
    funext ε
    rw [epsRd_succ, delta, mul_max_of_nonneg _ _ hg.le, mul_zero, mul_sub,
      mul_div_cancel₀ φ hg.ne', mul_comm]
  rw [(upsilon_succ_sub F hφ n).1, hpt, integral_const_mul, tailInt]
  ring

/-- Nosal and Rocheteau (2011), p. 122 ("integration by parts"):
`υ(m) − υ(m−1) = σ Δg_m ∫_{ε_{R,m}}^∞ [1 − F(ε)] dε`. -/
theorem upsilon_succ_sub_layercake (F : ShockDist μ) {σ φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n =
      σ * gstep P φ n * ∫ t in Set.Ioi (epsRd P φ (n + 1)), (1 - cdf μ t) := by
  rw [upsilon_succ_sub_tail F hφ n, tailInt_eq_layercake F]

/-- Nosal and Rocheteau (2011), p. 122: "`υ(m) − υ(m−1)` is decreasing with `m`". -/
theorem marginal_antitone (F : ShockDist μ) {σ φ : ℝ} (hσ : 0 ≤ σ) (hφ : 0 < φ) (n : ℕ) :
    upsilon P μ σ φ (n + 2) - upsilon P μ σ φ (n + 1) ≤
      upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n := by
  rw [upsilon_succ_sub_tail F hφ (n + 1), upsilon_succ_sub_tail F hφ n]
  have hT := tailInt_antitone F (epsRd_lt_succ (P := P) hφ n).le
  have hT0 := tailInt_nonneg (μ := μ) (epsRd P φ (n + 1 + 1))
  have hg := gstep_succ_lt (P := P) hφ n
  have hg0 := gstep_pos (P := P) hφ (n + 1)
  have e : epsRd P φ (n + 1 + 1) = epsRd P φ (n + 2) := rfl
  rw [e] at hT0 ⊢
  have := mul_le_mul hg.le hT hT0 (gstep_pos (P := P) hφ n).le
  nlinarith

/-- Nosal and Rocheteau (2011), p. 122: the marginal value of money is strictly decreasing where
`∫_{ε_{R,m}}^∞ (1 − F) > 0`. -/
theorem marginal_strictAnti (F : ShockDist μ) {σ φ : ℝ} (hσ : 0 < σ) (hφ : 0 < φ) (n : ℕ)
    (hpos : 0 < tailInt μ (epsRd P φ (n + 1))) :
    upsilon P μ σ φ (n + 2) - upsilon P μ σ φ (n + 1) <
      upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n := by
  rw [upsilon_succ_sub_tail F hφ (n + 1), upsilon_succ_sub_tail F hφ n]
  have hT := tailInt_antitone F (epsRd_lt_succ (P := P) hφ n).le
  have hT0 := tailInt_nonneg (μ := μ) (epsRd P φ (n + 1 + 1))
  have hg := gstep_succ_lt (P := P) hφ n
  have hg0 := gstep_pos (P := P) hφ (n + 1)
  have e : epsRd P φ (n + 1 + 1) = epsRd P φ (n + 2) := rfl
  rw [e] at hT0 ⊢
  have h1 : gstep P φ (n + 1) * tailInt μ (epsRd P φ (n + 2)) ≤
      gstep P φ (n + 1) * tailInt μ (epsRd P φ (n + 1)) :=
    mul_le_mul_of_nonneg_left hT hg0.le
  have h2 : gstep P φ (n + 1) * tailInt μ (epsRd P φ (n + 1)) <
      gstep P φ n * tailInt μ (epsRd P φ (n + 1)) := mul_lt_mul_of_pos_right hg hpos
  nlinarith

/-- Nosal and Rocheteau (2011), p. 122: the first optimality inequality
`υ(m) − υ(m−1) ≥ rφ` is `σ ∫_{ε_{R,m}}^∞ [1 − F] ≥ r ε_{R,m}`. -/
theorem marginal_ge_iff (F : ShockDist μ) {r σ φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    r * φ ≤ upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n ↔
      r * epsRd P φ (n + 1) ≤ σ * ∫ t in Set.Ioi (epsRd P φ (n + 1)), (1 - cdf μ t) := by
  have hg := gstep_pos (P := P) hφ n
  rw [upsilon_succ_sub_layercake F hφ n, epsRd_succ, ← mul_div_assoc,
    div_le_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 122: the second optimality inequality
`υ(m+1) − υ(m) ≤ rφ` is `σ ∫_{ε_{R,m+1}}^∞ [1 − F] ≤ r ε_{R,m+1}`. -/
theorem marginal_le_iff (F : ShockDist μ) {r σ φ : ℝ} (hφ : 0 < φ) (n : ℕ) :
    upsilon P μ σ φ (n + 1) - upsilon P μ σ φ n ≤ r * φ ↔
      σ * ∫ t in Set.Ioi (epsRd P φ (n + 1)), (1 - cdf μ t) ≤ r * epsRd P φ (n + 1) := by
  have hg := gstep_pos (P := P) hφ n
  rw [upsilon_succ_sub_layercake F hφ n, epsRd_succ, ← mul_div_assoc,
    le_div_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 122: with a currency shortage and `φ > 0` solving (5.5), the
first inequality holds with equality at `m = 1` and the second holds strictly
(`ε_{R,2} > ε_{R,1}`): the buyer's net value `υ(m) − rφm` is the same at `m = 0` and `m = 1`,
strictly lower at `m = 2`, and maximised over `ℕ` at `m = 1`. -/
theorem holdings_optimal (F : ShockDist μ) {r σ φ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hφ : 0 < φ)
    (h : Eq55 P μ r σ φ) :
    upsilon P μ σ φ 1 - r * φ * 1 = upsilon P μ σ φ 0 - r * φ * 0 ∧
      upsilon P μ σ φ 2 - r * φ * 2 < upsilon P μ σ φ 1 - r * φ * 1 ∧
      ∀ m : ℕ, upsilon P μ σ φ m - r * φ * m ≤ upsilon P μ σ φ 1 - r * φ * 1 := by
  rw [eq55_iff_eq58 hφ, eq58_iff_tailInt, ← epsRd_one] at h
  have hg1 : gstep P φ 0 = ucinv P φ := by simp [gstep, ucinv_zero]
  have hx1 : epsRd P φ 1 * gstep P φ 0 = φ := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, epsRd_succ, div_mul_cancel₀ _ (gstep_pos hφ 0).ne']
  -- marginal value of the first unit is exactly `rφ`
  have hm1 : upsilon P μ σ φ 1 - upsilon P μ σ φ 0 = r * φ := by
    rw [upsilon_succ_sub_tail F hφ 0]
    have e : (0 + 1 : ℕ) = 1 := rfl
    rw [e]
    linear_combination (-gstep P φ 0) * h + r * hx1
  -- marginal value of the second unit is strictly below `rφ`
  have hm2 : upsilon P μ σ φ 2 - upsilon P μ σ φ 1 < r * φ := by
    rw [upsilon_succ_sub_tail F hφ 1]
    have hlt := epsRd_lt_succ (P := P) hφ 0
    have hT := tailInt_antitone F hlt.le
    have hsT : σ * tailInt μ (epsRd P φ 2) < r * epsRd P φ 2 := by
      have := tailInt_antitone F hlt.le
      have hx1pos : 0 < epsRd P φ 1 := by rw [epsRd_one]; exact epsR_pos hφ
      nlinarith
    have hx2 : epsRd P φ 2 * gstep P φ 1 = φ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, epsRd_succ, div_mul_cancel₀ _ (gstep_pos hφ 1).ne']
    have hg := gstep_pos (P := P) hφ 1
    have e : (1 + 1 : ℕ) = 2 := rfl
    rw [e]
    nlinarith [mul_lt_mul_of_pos_left hsT hg]
  have hanti : ∀ n : ℕ, upsilon P μ σ φ (n + 2) - upsilon P μ σ φ (n + 1) < r * φ := by
    intro n
    induction n with
    | zero => exact hm2
    | succ n ih => exact (marginal_antitone F hσ.le hφ (n + 1)).trans_lt ih
  refine ⟨by linarith, by linarith, fun m => ?_⟩
  induction m with
  | zero => push_cast; linarith
  | succ m ih =>
    rcases m with _ | m
    · push_cast; linarith
    · have := hanti m
      push_cast at ih ⊢
      have e : m + 1 + 1 = m + 2 := rfl
      rw [e] at *
      linarith

end NosalRocheteau.PropertiesOfMoney.IndivisibleHoldings
