/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBRANKCross.ConsumptionFunction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The New Keynesian cross and fiscal multipliers

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 2, pp. 6–10: the planned-expenditure (PE)
curve `c_t = ω y_t - Ω_D r_t` with persistence `p`, the equilibrium-resource condition
`c_t = y_t`, the slope `ω = (1-β)/(1-βp)`, the shift `Ω_D = σβ/(1-βp)`, the total multiplier
`Ω = Ω_D/(1-ω)` and the indirect effect `Ω_I = Ω - Ω_D`; the i.i.d. case ("all shift, no
slope"), and the unit fiscal multiplier under a fixed real rate.

## Main results

* `kc_pe_slope`, `kc_pe_shift`, `kc_equilibrium` (pp. 6–7): `ω` is the slope, `Ω_D` the shift,
  and the equilibrium consumption response to `-r` is `Ω`.
* `kc_one_sub_omega`, `kc_Omega_eq` (p. 7): `1 - ω = β(1-p)/(1-βp)` and `Ω = σ/(1-p)`.
* `kc_hasSum_rounds`, `kc_hasSum_indirect` (pp. 6–7): the rounds `ωⁿ Ω_D` sum to `Ω`, those
  after the first to `Ω_I`.
* `kc_OmegaI_eq`, `kc_omega_eq_share` (p. 7): `Ω_I = ω Ω`, so `ω = Ω_I/Ω`, the indirect
  effect's share in the total effect; `kc_printed_share_false`, `kc_printed_share_counterexample`
  show the printed `ω ≡ Ω_I/Ω_D` fails (`Ω_I/Ω_D = ω/(1-ω)`, `kc_OmegaI_div_OmegaD`).
* `kc_omega_mem` (p. 6): `0 < ω < 1`.
* `kc_iid`, `kc_iid_tendsto` (pp. 7–9): for `p = 0`, `ω = 1-β`, `Ω_D = σβ = βΩ`, `Ω = σ`, and
  `ω → 0` as `β → 1`.
* `kc_fiscal_equilibrium_iff`, `kc_fiscal_multiplier`, `kc_fiscal_multiplier_one`
  (pp. 9–10): with balanced-budget spending the equilibrium consumption set does not depend on
  `g`, and `M = dy/dg = 1`.
* `kc_fiscal_multiplier_sticky` (p. 10): with a static Phillips curve and a Taylor rule
  `i_t = φ π_t`, `M = (1-p)/(1-p+σκ(φ-p)) < 1` (the book states this without a model; the
  specification is ours).

## Departures

* p. 7 prints `ω ≡ Ω_I/Ω_D`; the text's words ("the indirect effect's share in the total
  equilibrium effect") and the algebra give `ω = Ω_I/Ω`.
-/

namespace Bilbiie.RANKCross

open Cochrane.KeynesianStickyPrices Filter Topology

/-- Bilbiie, Ch 2, p. 6: the slope of the PE curve (the MPC), `ω = (1-β)/(1-βp)`. -/
noncomputable def kc_omega (β p : ℝ) : ℝ := (1 - β) / (1 - β * p)

/-- Bilbiie, Ch 2, p. 6: the shift of the PE curve (the direct effect), `Ω_D = σβ/(1-βp)`. -/
noncomputable def kc_OmegaD (σ β p : ℝ) : ℝ := σ * β / (1 - β * p)

/-- Bilbiie, Ch 2, p. 7: the total multiplier `Ω = Ω_D/(1-ω)`. -/
noncomputable def kc_Omega (σ β p : ℝ) : ℝ := kc_OmegaD σ β p / (1 - kc_omega β p)

/-- Bilbiie, Ch 2, p. 7: the indirect effect `Ω_I = Ω - Ω_D`. -/
noncomputable def kc_OmegaI (σ β p : ℝ) : ℝ := kc_Omega σ β p - kc_OmegaD σ β p

/-- Bilbiie, Ch 2, p. 5: the PE curve `c = ω y - Ω_D r`. -/
noncomputable def kc_pe (σ β p y r : ℝ) : ℝ := kc_omega β p * y - kc_OmegaD σ β p * r

/-- Bilbiie, Ch 2, p. 5: the PE curve `c = (1-β)/(1-βp) y - σβ/(1-βp) r` is `ω y - Ω_D r`. -/
theorem kc_pe_eq (σ β p y r : ℝ) :
    kc_pe σ β p y r = (1 - β) / (1 - β * p) * y - σ * β / (1 - β * p) * r := rfl

/-- Bilbiie, Ch 2, p. 6: `ω` is the slope of the PE curve: raising income by `h` raises planned
consumption by `ω h`. -/
theorem kc_pe_slope (σ β p y r h : ℝ) :
    kc_pe σ β p (y + h) r - kc_pe σ β p y r = kc_omega β p * h := by
  unfold kc_pe; ring

/-- Bilbiie, Ch 2, p. 6: `Ω_D = dc_t/d(-r_t)` at given income is the shift of the PE curve:
cutting the rate by `h` at `y = ȳ` raises planned consumption by `Ω_D h`. -/
theorem kc_pe_shift (σ β p ybar r h : ℝ) :
    kc_pe σ β p ybar (r - h) - kc_pe σ β p ybar r = kc_OmegaD σ β p * h := by
  unfold kc_pe; ring

/-- Bilbiie, Ch 2, p. 7: `1 - ω = β(1-p)/(1-βp)`. -/
theorem kc_one_sub_omega {β p : ℝ} (hβp : 1 - β * p ≠ 0) :
    1 - kc_omega β p = β * (1 - p) / (1 - β * p) := by
  unfold kc_omega; field_simp; ring

/-- Bilbiie, Ch 2, p. 7: the total multiplier is `Ω = σ/(1-p)` (for `β ≠ 0`, `p ≠ 1`). -/
theorem kc_Omega_eq {σ β p : ℝ} (hβ : β ≠ 0) (hp : p ≠ 1) (hβp : 1 - β * p ≠ 0) :
    kc_Omega σ β p = σ / (1 - p) := by
  have hp' : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  rw [kc_Omega, kc_one_sub_omega hβp, kc_OmegaD]
  field_simp

/-- Bilbiie, Ch 2, p. 7: in the NK cross the equilibrium-resource condition `c = y` and the PE
curve give `c = Ω (-r)`: `Ω` is the total equilibrium effect of a rate cut. -/
theorem kc_equilibrium {σ β p c y r : ℝ} (hω : kc_omega β p ≠ 1) (hpe : c = kc_pe σ β p y r)
    (herc : c = y) : c = kc_Omega σ β p * (-r) := by
  have h1 : 1 - kc_omega β p ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  rw [kc_pe, ← herc] at hpe
  rw [kc_Omega]
  field_simp
  linear_combination hpe

/-- Bilbiie, Ch 2, p. 6: for `0 < β < 1` and `p < 1`, the MPC satisfies `0 < ω < 1`. -/
theorem kc_omega_mem {β p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hp : p < 1) :
    0 < kc_omega β p ∧ kc_omega β p < 1 := by
  have hβp : 0 < 1 - β * p := by nlinarith
  unfold kc_omega
  refine ⟨div_pos (by linarith) hβp, (div_lt_one hβp).mpr (by nlinarith)⟩

/-- Bilbiie, Ch 2, pp. 6–7: the Keynesian multiplier as a geometric series: the successive
rounds of spending `Ω_D, ω Ω_D, ω² Ω_D, …` sum to `Ω = Ω_D/(1-ω)`. -/
theorem kc_hasSum_rounds {σ β p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hp : p < 1) :
    HasSum (fun n : ℕ => kc_omega β p ^ n * kc_OmegaD σ β p) (kc_Omega σ β p) := by
  obtain ⟨h0, h1⟩ := kc_omega_mem hβ0 hβ1 hp
  have := (hasSum_geometric_of_lt_one h0.le h1).mul_right (kc_OmegaD σ β p)
  rw [kc_Omega, div_eq_inv_mul]
  exact this

/-- Bilbiie, Ch 2, p. 7: `Ω_I = ω Ω`. -/
theorem kc_OmegaI_eq {σ β p : ℝ} (hω : kc_omega β p ≠ 1) :
    kc_OmegaI σ β p = kc_omega β p * kc_Omega σ β p := by
  have h1 : 1 - kc_omega β p ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  unfold kc_OmegaI kc_Omega
  field_simp
  ring

/-- Bilbiie, Ch 2, pp. 6–7: the indirect effect is the sum of the rounds after the first,
`∑_{n ≥ 1} ωⁿ Ω_D = Ω_I`. -/
theorem kc_hasSum_indirect {σ β p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hp : p < 1) :
    HasSum (fun n : ℕ => kc_omega β p ^ (n + 1) * kc_OmegaD σ β p) (kc_OmegaI σ β p) := by
  have h1 := (kc_omega_mem hβ0 hβ1 hp).2.ne
  have := (kc_hasSum_rounds (σ := σ) hβ0 hβ1 hp).mul_left (kc_omega β p)
  rw [← kc_OmegaI_eq h1] at this
  convert this using 1
  funext n
  ring

/-- Bilbiie, Ch 2, p. 7 (corrected): `ω = Ω_I/Ω`, the indirect effect's share in the total
equilibrium effect (for `Ω ≠ 0`). -/
theorem kc_omega_eq_share {σ β p : ℝ} (hω : kc_omega β p ≠ 1) (hΩ : kc_Omega σ β p ≠ 0) :
    kc_omega β p = kc_OmegaI σ β p / kc_Omega σ β p := by
  rw [kc_OmegaI_eq hω]
  field_simp

/-- Bilbiie, Ch 2, p. 7: the printed ratio is `Ω_I/Ω_D = ω/(1-ω)`. -/
theorem kc_OmegaI_div_OmegaD {σ β p : ℝ} (hω : kc_omega β p ≠ 1) (hD : kc_OmegaD σ β p ≠ 0) :
    kc_OmegaI σ β p / kc_OmegaD σ β p = kc_omega β p / (1 - kc_omega β p) := by
  have h1 : 1 - kc_omega β p ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  unfold kc_OmegaI kc_Omega
  field_simp
  ring

/-- Bilbiie, Ch 2, p. 7 (printed error): `ω ≡ Ω_I/Ω_D` is false for every `0 < β < 1`, `p < 1`,
`σ ≠ 0`. -/
theorem kc_printed_share_false {σ β p : ℝ} (hσ : σ ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp : p < 1) : kc_omega β p ≠ kc_OmegaI σ β p / kc_OmegaD σ β p := by
  obtain ⟨h0, h1⟩ := kc_omega_mem hβ0 hβ1 hp
  have hβp : 0 < 1 - β * p := by nlinarith
  have hD : kc_OmegaD σ β p ≠ 0 := by
    unfold kc_OmegaD; exact div_ne_zero (mul_ne_zero hσ hβ0.ne') hβp.ne'
  rw [kc_OmegaI_div_OmegaD h1.ne hD]
  intro h
  have h2 : 0 < 1 - kc_omega β p := by linarith
  rw [eq_div_iff h2.ne'] at h
  nlinarith

/-- Bilbiie, Ch 2, p. 7 (printed error, a concrete instance): at `β = 1/2`, `p = 0`, `σ = 1`,
`ω = 1/2` but `Ω_I/Ω_D = 1`. -/
theorem kc_printed_share_counterexample :
    kc_omega (1 / 2) 0 = 1 / 2 ∧ kc_OmegaI 1 (1 / 2) 0 / kc_OmegaD 1 (1 / 2) 0 = 1 := by
  unfold kc_OmegaI kc_Omega kc_OmegaD kc_omega
  norm_num

/-- Bilbiie, Ch 2, pp. 7–9 (the i.i.d. case `p = 0`): `ω = 1-β`, `Ω_D = σβ`, `Ω = σ`,
`Ω_I = (1-β)σ`, and `Ω_D = β Ω`: "all shift, no slope". -/
theorem kc_iid {σ β : ℝ} (hβ : β ≠ 0) :
    kc_omega β 0 = 1 - β ∧ kc_OmegaD σ β 0 = σ * β ∧ kc_Omega σ β 0 = σ ∧
      kc_OmegaI σ β 0 = (1 - β) * σ ∧ kc_OmegaD σ β 0 = β * kc_Omega σ β 0 := by
  have hΩ : kc_Omega σ β 0 = σ := by
    rw [kc_Omega_eq hβ (by norm_num) (by norm_num)]; ring
  have hD : kc_OmegaD σ β 0 = σ * β := by unfold kc_OmegaD; simp
  refine ⟨by unfold kc_omega; simp, hD, hΩ, ?_, by rw [hD, hΩ]; ring⟩
  rw [kc_OmegaI, hΩ, hD]; ring

/-- Bilbiie, Ch 2, p. 7: in the i.i.d. case the aggregate MPC `ω = 1-β` is close to zero for
`β` close to one: `ω → 0` as `β → 1`. -/
theorem kc_iid_tendsto : Tendsto (fun β => kc_omega β 0) (𝓝 1) (𝓝 0) := by
  have h : (fun β => kc_omega β 0) = fun β => 1 - β := by
    funext β; unfold kc_omega; simp
  rw [h]
  have : Tendsto (fun β : ℝ => 1 - β) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
  simpa using this

/-! ### Fiscal multipliers -/

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 2, pp. 9–10: with spending financed by taxes `t_t = g_t`, the PE curve on
disposable income `c_t = (1-β)(y_t - t_t) - σβ r_t + β E_t c_{t+1}` and goods-market clearing
`y_t = c_t + g_t` hold if and only if `c_t = E_t c_{t+1} - σ r_t`, which does not involve `g`:
the PE curve does not move with government spending. -/
theorem kc_fiscal_equilibrium_iff {β σ : ℝ} (hβ : β ≠ 0) {c g r : ℕ → Ω → ℝ} :
    (∀ t, c t = (1 - β) • ((c t + g t) - g t) - (σ * β) • r t + β • 𝔼.E t (c (t + 1))) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - σ • r t := by
  refine forall_congr' fun t => ?_
  constructor
  · intro h
    funext ω
    have h' := congrFun h ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h' ⊢
    have : β * (c t ω - ((𝔼.E t) (c (t + 1)) ω - σ * r t ω)) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hβ
    · linarith
  · intro h
    funext ω
    have h' := congrFun h ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h' ⊢
    linear_combination β * h'

/-- Bilbiie, Ch 2, p. 10: the fiscal multiplier with fixed prices is one: under the persistence
guess `E_t c_{t+1} = p c_t` (`p ≠ 1`), the PE curve on disposable income and `y = c + g` give
`c = -σ r/(1-p)` whatever `g`, and `y = g - σ r/(1-p)`. -/
theorem kc_fiscal_multiplier {β σ p c y g r : ℝ} (hβ : β ≠ 0) (hp : p ≠ 1)
    (hpe : c = (1 - β) * (y - g) - σ * β * r + β * (p * c)) (hy : y = c + g) :
    c = -(σ / (1 - p)) * r ∧ y = g - σ / (1 - p) * r := by
  have hp' : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hc : c = -(σ / (1 - p)) * r := by
    rw [hy] at hpe
    have : β * ((1 - p) * c + σ * r) = 0 := by linear_combination hpe
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hβ
    · field_simp; linarith
  exact ⟨hc, by rw [hy, hc]; ring⟩

/-- Bilbiie, Ch 2, p. 10: `M = dy_t/dg_t = 1` with fixed prices (given real rate): output in
the NK cross with persistence `p ≠ 1` is `g ↦ g - σ r/(1-p)`, whose derivative is one. -/
theorem kc_fiscal_multiplier_one {σ p r : ℝ} (g : ℝ) :
    HasDerivAt (fun g => g - σ / (1 - p) * r) 1 g := by
  simpa using (hasDerivAt_id g).sub_const (σ / (1 - p) * r)

/-- Bilbiie, Ch 2, p. 10 (stated in the book without a model; specification ours): with the
static Phillips curve `π = κ y`, the Taylor rule `i = φ π`, persistence `p` (so
`E_t π_{t+1} = p π_t`, `E_t c_{t+1} = p c_t`), the Euler equation `c = E c' - σ(i - E π')` and
`y = c + g`, output is `y = M g` with `M = (1-p)/(1-p+σκ(φ-p))`, and `0 < M < 1` when
`σκ > 0`, `φ > p`, `p < 1`. -/
theorem kc_fiscal_multiplier_sticky {σ κ φ p c y g : ℝ} (hσκ : 0 < σ * κ) (hφ : p < φ)
    (hp : p < 1) (heu : c = p * c - σ * (φ * (κ * y) - p * (κ * y))) (hy : y = c + g) :
    y = (1 - p) / (1 - p + σ * κ * (φ - p)) * g ∧
      0 < (1 - p) / (1 - p + σ * κ * (φ - p)) ∧ (1 - p) / (1 - p + σ * κ * (φ - p)) < 1 := by
  have hpos : 0 < σ * κ * (φ - p) := mul_pos hσκ (by linarith)
  have hden : 0 < 1 - p + σ * κ * (φ - p) := by linarith
  refine ⟨?_, div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
  field_simp
  rw [hy] at heu ⊢
  linear_combination heu

end Bilbiie.RANKCross
