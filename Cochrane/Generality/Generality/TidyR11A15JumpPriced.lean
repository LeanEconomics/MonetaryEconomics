/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Generality.TidyR7JumpDiscountFactor

/-!
# A1.5 with jumps: a priced return with a nonzero jump covariation

Cochrane (2023), *The Fiscal Theory of the Price Level*, Online Appendix A1.5, p. 566 (the basic
pricing relation `E_t[d(Λ_tW_t)] = 0` and its expanded form
`E_t[dΛ/Λ + dW/W + dΛdW/(ΛW)] = 0`), and Chapter 3, §3.6.3, (3.44)–(3.45), pp. 76–77 (`dz` a
compensated jump).

`TidyR7JumpDiscountFactor.coin_jump_step` has a return that jumps with `Λ` but is NOT priced
(`E_0[d(ΛW)] = 1`). Here is a priced one: on the fair coin `ξ = ±1` revealed at time `1`
(`TidyR7ProductStepCoin.coinMeasure`, `TidyR7ProductStepCoin.coinFiltration`),
* the discount factor `Λ_u = 1 + (ξ/2)·1{u ≥ 1}` (`pjLam`, a martingale, values `1`, `1/2`, `3/2`);
* the cumulative return `W_u = 1 + (ξ/2 − 1/4)·1{u ≥ 1}` (`pjW`, values `1`, `1/4`, `5/4`): it
  jumps with `Λ` and has expected jump `−1/4`.

## Results

* `pj_pos`: `Λ > 0` and `W > 0` at every date and in every state.
* `pj_lamW`: `Λ_uW_u = 1 + (7/8)ξ·1{u ≥ 1}`; `pj_priced`: **`E_s[Λ_tW_t − Λ_sW_s] = 0` for
  every `s ≤ t`**, exactly (not only a.s.): `E_t[d(ΛW)] = 0` at every date.
* `pj_jumpCov`, `pj_jumpCov_ge`: **the jump covariation is `ΔΛ_1ΔW_1 = 1/4 − ξ/8 ≥ 1/8 > 0` on
  every path**; `pj_condExp_terms`: `E_0∫Λ_− dW = −1/4`, `E_0∫W_− dA = 0`,
  `E_0[ΣΔΛΔW] = 1/4`.
* `pj_pricing_decomp`: the hypotheses of `TidyR7JumpDiscountFactor.jump_pricing_iff` hold
  (`pjData`), and the decomposition `−1/4 + 0 + 1/4 = 0` is the pricing relation: the jump
  covariation exactly offsets the low expected return (a jump risk premium).
* `pj_bookForm_fails`: **dropping `dΛ dW`** (the book's `E_t[dΛ/Λ + dW/W] = 0`, as
  `E_0∫Λ_− dW + E_0∫W_− dA = 0`) **is false here**: it gives `−1/4 ≠ 0`.
* `pj_headline`: all of the above in one statement.
-/

namespace Cochrane.Generality.TidyR11A15JumpPriced

open MeasureTheory Filter Topology
open Cochrane.Generality.TidyR7StieltjesIntegral Cochrane.Generality.TidyR7StieltjesSums
  Cochrane.Generality.TidyR7ProductStep Cochrane.Generality.TidyR7ProductStepCoin
  Cochrane.Generality.TidyR7ProductStepJump Cochrane.Generality.TidyR7JumpSums
  Cochrane.Generality.TidyR7ProductStepJumpCoin Cochrane.Generality.TidyR7JumpDiscountFactor

/-- Cochrane (2023), A1.5, p. 566: **the discount factor** `Λ_u = 1 + (ξ/2)·1{u ≥ 1}` on the
coin. -/
noncomputable def pjLam (u : ℝ) (ω : Bool) : ℝ := 1 + coinXi ω / 2 * stepAt 1 u

/-- Cochrane (2023), A1.5, p. 566: **the cumulative return** `W_u = 1 + (ξ/2 − 1/4)·1{u ≥ 1}` on
the coin. -/
noncomputable def pjW (u : ℝ) (ω : Bool) : ℝ := 1 + (coinXi ω / 2 - 1 / 4) * stepAt 1 u

/-- Cochrane (2023), A1.5, p. 566: the step `1{u ≥ 1}` is `0` or `1`. -/
theorem stepAt_cases (u : ℝ) : stepAt 1 u = 0 ∨ stepAt 1 u = 1 := by
  unfold stepAt
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Cochrane (2023), A1.5, p. 566: **`Λ` and `W` are positive** at every date and in every
state (`Λ ∈ {1, 1/2, 3/2}`, `W ∈ {1, 1/4, 5/4}`). -/
theorem pj_pos (u : ℝ) (ω : Bool) : 0 < pjLam u ω ∧ 0 < pjW u ω := by
  unfold pjLam pjW
  rcases stepAt_cases u with h | h <;> rw [h] <;> cases ω <;> norm_num [coinXi]

/-- Cochrane (2023), A1.5, p. 566: before time `1`, `Λ = 1`. -/
theorem pjLam_lt {u : ℝ} (hu : u < 1) : pjLam u = fun _ => 1 :=
  funext fun ω => by simp [pjLam, stepAt, not_le.2 hu]

/-- Cochrane (2023), A1.5, p. 566: from time `1` on, `Λ = 1 + ξ/2`. -/
theorem pjLam_ge {u : ℝ} (hu : 1 ≤ u) : pjLam u = fun ω => 1 + coinXi ω / 2 :=
  funext fun ω => by simp [pjLam, stepAt, hu]

/-- Cochrane (2023), A1.5, p. 566, (3.44)–(3.45) (`dz` a compensated jump): **`Λ` is a
martingale** for the coin filtration. -/
theorem martingale_pjLam : Martingale pjLam coinFiltration coinMeasure := by
  refine ⟨fun u => ?_, fun i j hij => ?_⟩
  · by_cases hu : u < 1
    · rw [pjLam_lt hu]
      exact stronglyMeasurable_const
    · rw [coinFiltration_ge (not_lt.1 hu)]
      exact (measurable_of_finite _).stronglyMeasurable
  · by_cases hi : i < 1
    · rw [condExp_coin_lt hi, pjLam_lt hi]
      refine Eventually.of_forall fun ω => ?_
      by_cases hj : j < 1
      · simp [pjLam, stepAt, not_le.2 hj]
      · simp only [pjLam, stepAt, not_lt.1 hj, ↓reduceIte, coinXi, Bool.false_eq_true]
        norm_num
    · have hj : 1 ≤ j := (not_lt.1 hi).trans hij
      rw [condExp_coin_ge (not_lt.1 hi), pjLam_ge hj, pjLam_ge (not_lt.1 hi)]

/-- Cochrane (2023), A1.5, p. 566: `W` is adapted to the coin filtration (deterministic before
time `1`). -/
theorem pjW_adapted (u : ℝ) : StronglyMeasurable[coinFiltration u] (pjW u) := by
  by_cases hu : u < 1
  · have e : pjW u = fun _ => 1 := funext fun ω => by simp [pjW, stepAt, not_le.2 hu]
    rw [e]
    exact stronglyMeasurable_const
  · rw [coinFiltration_ge (not_lt.1 hu)]
    exact (measurable_of_finite _).stronglyMeasurable

/-- Cochrane (2023), A1.5, p. 566: the paths of `Λ = A + M` (`A = 0`, `M = pjLam`) in the form
`1 + (ξ/2)·1{u ≥ 1}`. -/
theorem pjX_path (ω : Bool) :
    (fun u => addProc coinA pjLam u ω) = fun u => 1 + coinXi ω / 2 * stepAt 1 u :=
  funext fun u => by simp [addProc, coinA, pjLam]

/-- **Cochrane (2023), A1.5, p. 566: the economy satisfies the hypotheses of the jump step**
(`TidyR7ProductStepJump.JumpStepData`) on `[0, 2]`, with `B = W` (`pjW`), `A = 0`,
`M = Λ` (`pjLam`). -/
theorem pjData : JumpStepData coinMeasure coinFiltration 0 2 pjW coinA pjLam where
  le := by norm_num
  B_adapted u _ := pjW_adapted u
  B_cadlag ω := isCadlag_affine 1 (coinXi ω / 2 - 1 / 4) 1
  B_bv ω := bv_affine 1 (coinXi ω / 2 - 1 / 4) 1 0 2
  A_meas := coinData.A_meas
  A_cadlag := coinData.A_cadlag
  A_bv := coinData.A_bv
  M_mart := martingale_pjLam
  M_cadlag ω := isCadlag_affine 1 (coinXi ω / 2) 1
  int_XB := Integrable.of_finite
  int_BA := Integrable.of_finite
  int_BM _ _ _ _ _ := Integrable.of_finite

/-- Cochrane (2023), A1.5, p. 566: **`Λ_uW_u = 1 + (7/8)ξ·1{u ≥ 1}`** (using `ξ² = 1`). -/
theorem pj_lamW (u : ℝ) (ω : Bool) :
    pjW u ω * addProc coinA pjLam u ω = 1 + 7 / 8 * coinXi ω * stepAt 1 u := by
  simp only [addProc, coinA, pjLam, pjW, zero_add]
  rcases stepAt_cases u with h | h <;> rw [h] <;> cases ω <;> norm_num [coinXi]

/-- **Cochrane (2023), A1.5, p. 566: `E_t[d(Λ_tW_t)] = 0` at every date.** For every `s ≤ t`,
`E_s[Λ_tW_t − Λ_sW_s] = 0` exactly (`ΛW = 1 + (7/8)ξ·1{u ≥ 1}` is a martingale). -/
theorem pj_priced {s t : ℝ} (hst : s ≤ t) :
    coinMeasure[fun ω => pjW t ω * addProc coinA pjLam t ω -
      pjW s ω * addProc coinA pjLam s ω | coinFiltration s] = 0 := by
  simp only [pj_lamW]
  by_cases hs : s < 1
  · rw [condExp_coin_lt hs]
    funext ω
    simp only [stepAt, not_le.2 hs, ↓reduceIte, coinXi, Bool.false_eq_true, Pi.zero_apply]
    split_ifs <;> norm_num
  · have ht : 1 ≤ t := (not_lt.1 hs).trans hst
    rw [condExp_coin_ge (not_lt.1 hs)]
    funext ω
    simp [stepAt, ht, not_lt.1 hs]

/-- Cochrane (2023), A1.5, p. 566: path by path `∫_{(0,2]} Λ_− dW = Λ(1−)·ΔW_1 = ξ/2 − 1/4`. -/
theorem pj_intLeft (ω : Bool) : intLeft 0 2 (addProc coinA pjLam) pjW ω = coinXi ω / 2 - 1 / 4 := by
  simp only [intLeft, pjW]
  rw [rsInt_affine _ 1 (coinXi ω / 2 - 1 / 4) (by norm_num) (by norm_num), pjX_path,
    leftLim_affine]
  simp

/-- Cochrane (2023), A1.5, p. 566: path by path `∫_{(0,2]} W_− dA = 0` (`A = 0`). -/
theorem pj_intBA (ω : Bool) : intLeft 0 2 pjW coinA ω = 0 :=
  rsInt_const_right (by norm_num) _ 0

/-- **Cochrane (2023), A1.5, p. 566: the jump covariation** on `[0, 2]`:
`Σ ΔΛΔW = ΔΛ_1ΔW_1 = (ξ/2)(ξ/2 − 1/4) = 1/4 − ξ/8`, path by path. -/
theorem pj_jumpCov (ω : Bool) :
    jumpCov 0 2 (addProc coinA pjLam) pjW ω = 1 / 4 - coinXi ω / 8 := by
  simp only [jumpCov, pjW]
  rw [pjX_path, jumpSum_eq (by norm_num) (isCadlag_affine 1 (coinXi ω / 2) 1)
    (bv_affine 1 (coinXi ω / 2 - 1 / 4) 1 0 2) (isCadlag_affine 1 (coinXi ω / 2 - 1 / 4) 1),
    rsInt_affine _ 1 _ (by norm_num) (by norm_num), rsInt_affine _ 1 _ (by norm_num)
      (by norm_num), leftLim_affine]
  simp only [stepAt, le_refl, ↓reduceIte, lt_irrefl, mul_one]
  cases ω <;> norm_num [coinXi]

/-- **Cochrane (2023), A1.5, p. 566: the jump covariation is nonzero on every path**:
`ΣΔΛΔW ≥ 1/8` (it is `1/8` or `3/8`). -/
theorem pj_jumpCov_ge (ω : Bool) : 1 / 8 ≤ jumpCov 0 2 (addProc coinA pjLam) pjW ω := by
  rw [pj_jumpCov]
  cases ω <;> norm_num [coinXi]

/-- **Cochrane (2023), A1.5, p. 566: the three terms of the corrected step at time `0`.**
`E_0∫Λ_− dW = −1/4`, `E_0∫W_− dA = 0`, `E_0[ΣΔΛΔW] = 1/4`, exactly. -/
theorem pj_condExp_terms :
    coinMeasure[intLeft 0 2 (addProc coinA pjLam) pjW | coinFiltration 0] = (fun _ => -1 / 4) ∧
      coinMeasure[intLeft 0 2 pjW coinA | coinFiltration 0] = 0 ∧
      coinMeasure[jumpCov 0 2 (addProc coinA pjLam) pjW | coinFiltration 0] =
        (fun _ => 1 / 4) := by
  have e1 : intLeft 0 2 (addProc coinA pjLam) pjW = fun ω => coinXi ω / 2 - 1 / 4 :=
    funext pj_intLeft
  have e2 : intLeft 0 2 pjW coinA = 0 := funext pj_intBA
  have e3 : jumpCov 0 2 (addProc coinA pjLam) pjW = fun ω => 1 / 4 - coinXi ω / 8 :=
    funext pj_jumpCov
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, condExp_coin_lt (by norm_num)]
    funext _
    norm_num [coinXi]
  · rw [e2, condExp_zero]
  · rw [e3, condExp_coin_lt (by norm_num)]
    funext _
    norm_num [coinXi]

/-- **Cochrane (2023), A1.5, p. 566: the corrected pricing relation on the economy.** The
hypotheses of `TidyR7JumpDiscountFactor.jump_pricing_iff` hold (`pjData`), `ΛW` is priced over
`[0, 2]`, and so `E_0∫Λ_− dW + E_0∫W_− dA + E_0[ΣΔΛΔW] = 0` a.s. — here `−1/4 + 0 + 1/4`. -/
theorem pj_pricing_decomp :
    coinMeasure[intLeft 0 2 (addProc coinA pjLam) pjW | coinFiltration 0]
      + coinMeasure[intLeft 0 2 pjW coinA | coinFiltration 0]
      + coinMeasure[jumpCov 0 2 (addProc coinA pjLam) pjW | coinFiltration 0] =ᵐ[coinMeasure]
      0 :=
  (jump_pricing_iff pjData).1 (by rw [pj_priced (by norm_num)])

/-- **Cochrane (2023), A1.5, p. 566: dropping `dΛ dW` fails on the economy.** `ΛW` is priced
(`E_0[Λ_2W_2 − Λ_0W_0] = 0`) but the bracket-free form of the pricing relation,
`E_0∫Λ_− dW + E_0∫W_− dA = 0` (the book's `E_t[dΛ/Λ + dW/W] = 0` without
`dΛdW/(ΛW)`), is false: the left side is `−1/4`. -/
theorem pj_bookForm_fails :
    coinMeasure[fun ω => pjW 2 ω * addProc coinA pjLam 2 ω -
        pjW 0 ω * addProc coinA pjLam 0 ω | coinFiltration 0] = 0 ∧
      coinMeasure[intLeft 0 2 (addProc coinA pjLam) pjW | coinFiltration 0]
        + coinMeasure[intLeft 0 2 pjW coinA | coinFiltration 0] = (fun _ => -1 / 4) := by
  obtain ⟨h1, h2, _⟩ := pj_condExp_terms
  refine ⟨pj_priced (by norm_num), ?_⟩
  rw [h1, h2, add_zero]

/-- **Cochrane (2023), A1.5, p. 566, with jumps: an instance with `E_t[d(ΛW)] = 0` and a nonzero
jump covariation.** `Λ` and `W` are positive; `E_s[Λ_tW_t − Λ_sW_s] = 0` for all `s ≤ t`; the
jump covariation `ΣΔΛΔW` over `(0, 2]` is at least `1/8` on every path, with `E_0[ΣΔΛΔW] = 1/4`;
and the bracket-free pricing terms sum to `−1/4 ≠ 0`. -/
theorem pj_headline :
    (∀ u ω, 0 < pjLam u ω ∧ 0 < pjW u ω) ∧
      (∀ s t : ℝ, s ≤ t → coinMeasure[fun ω => pjW t ω * addProc coinA pjLam t ω -
        pjW s ω * addProc coinA pjLam s ω | coinFiltration s] = 0) ∧
      (∀ ω, 1 / 8 ≤ jumpCov 0 2 (addProc coinA pjLam) pjW ω) ∧
      coinMeasure[jumpCov 0 2 (addProc coinA pjLam) pjW | coinFiltration 0] = (fun _ => 1 / 4) ∧
      coinMeasure[intLeft 0 2 (addProc coinA pjLam) pjW | coinFiltration 0]
        + coinMeasure[intLeft 0 2 pjW coinA | coinFiltration 0] = (fun _ => -1 / 4) :=
  ⟨pj_pos, fun _ _ h => pj_priced h, pj_jumpCov_ge, pj_condExp_terms.2.2,
    pj_bookForm_fails.2⟩

end Cochrane.Generality.TidyR11A15JumpPriced
