/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTANK.KeynesianCross

/-!
# Fiscal multipliers according to TANK

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 3, "Fiscal Multipliers According to TANK",
pp. 14–17. Wasteful spending `g` is financed by lump-sum taxes, of which the hand-to-mouth pay a
share `α`. Then `w = (ϕ+σ⁻¹)c + ϕg`, `c^H = χc + χζg - ζt^H`, and with `t^H = (α/λ)g` the
hand-to-mouth consume `c^H = χŷ + ζ(χ - α/λ)g`. The PE curve and the aggregate Euler-IS acquire
the fiscal term `λζ(χ - α/λ)(g_t - E_t g_{t+1})`, and with a fixed real rate the output multiplier
is `M = 1 + λζ/(1-λχ)·(χ - α/λ)`, which splits into a uniform-tax part and a pure-transfer part.

## Main results

* `fm_tax_split`, `fm_wage`, `fm_cH`, `fm_cH_disposable` (pp. 14–15).
* `fm_pe_curve`, `fm_euler_is` (p. 16): the fiscal PE curve and aggregate Euler-IS.
* `fm_multiplier_eq`, `fm_multiplier_solves`, `fm_multiplier_guess` (p. 16, fn 7): with a fixed
  real rate, `c = (M-1)g` solves the Euler-IS for every spending process (persistence is
  irrelevant), and is forced under the persistence guess; `y = M g`.
* `fm_cons_multiplier_pos_iff` (p. 16): the consumption multiplier is positive iff `χ > α/λ`.
* `fm_decomposition`, `fm_uniform_eq`, `fm_uniform_gt_one_iff`, `fm_uniform_cm` (pp. 16–17).
* `fm_transfer_pos_iff`, `fm_transfer_cm`, `fm_transfer_eq`, `fm_transfer_hasDerivAt`,
  `fm_transfer_lt_iff`, `fm_transfer_increasing_dampening`, `fm_transfer_counterexample`
  (p. 17): the transfer multiplier is positive iff `α < λ`; it is present at `χ = 1`; it is
  increasing in `λ` iff `ζ(1-αχ) > 0` — the book's proviso `α < λ` is not the relevant condition
  (it suffices with `0 ≤ χ < 1`, but not in general).
* `fm_pe_slope_strictMono_chi`, `fm_pe_shift_strictMono_chi`, `fm_pe_shift_strictAnti_alpha`
  (p. 17, corrected): `χ` raises the slope and the shift of the PE curve, and a lower `α` raises
  the shift, unconditionally — the provisos "`χ > 1`" and "`α < λ`" are not needed.

## Departures

* p. 17: "`Ω_Transfer` is still increasing in `λ` provided that taxation is progressive
  (`α < λ`)": the derivative is `ζ(1-αχ)/(1-λχ)²`; the sign is that of `1 - αχ`, which `α < λ`
  does not control when `χ < 0` (`fm_transfer_counterexample`).
* p. 17: the PE-curve shift `βλζ(χ - α/λ)(1-p)` is increasing in `χ` and decreasing in `α`
  without the stated provisos.
* The book calls the multipliers `Ω_Uniform`, `Ω_Transfer`; here `multUniform`, `multTransfer`.
-/

namespace Bilbiie.TANK

open Cochrane.KeynesianStickyPrices Filter Topology

/-- Bilbiie, Ch 3, p. 16: the output multiplier with a fixed real rate,
`M = 1 + λζ/(1-λχ)·(χ - α/λ)`. -/
noncomputable def multiplier (ζ lam χ α : ℝ) : ℝ := 1 + lam * ζ / (1 - lam * χ) * (χ - α / lam)

/-- Bilbiie, Ch 3, p. 17: the multiplier with uniform taxation (`α = λ`),
`Ω_Uniform = 1 + λζ/(1-λχ)·(χ - 1)`. -/
noncomputable def multUniform (ζ lam χ : ℝ) : ℝ := 1 + lam * ζ / (1 - lam * χ) * (χ - 1)

/-- Bilbiie, Ch 3, p. 17: the multiplier of a pure redistributive transfer from S to H,
`Ω_Transfer = λζ/(1-λχ)·(1 - α/λ)`. -/
noncomputable def multTransfer (ζ lam χ α : ℝ) : ℝ := lam * ζ / (1 - lam * χ) * (1 - α / lam)

/-- Bilbiie, Ch 3, p. 16: the consumption multiplier `M - 1 = ζ(λχ - α)/(1-λχ)` (division-free
in `λ`, so that it also makes sense at `λ = 0`). -/
noncomputable def fiscalTerm (ζ lam χ α : ℝ) : ℝ := ζ * (lam * χ - α) / (1 - lam * χ)

/-- Bilbiie, Ch 3, p. 14: with `λt^H = αt` and a balanced budget `t = g`,
`t^H = (α/λ)t = g - (1 - α/λ)g`: a uniform tax plus an exogenous redistribution (`λ ≠ 0`). -/
theorem fm_tax_split {lam α t g tH : ℝ} (hlam : lam ≠ 0) (hH : lam * tH = α * t) (hb : t = g) :
    tH = α / lam * t ∧ tH = g - (1 - α / lam) * g := by
  have h1 : tH = α / lam * t := by field_simp; linear_combination hH
  exact ⟨h1, by rw [h1, hb]; ring⟩

/-- Bilbiie, Ch 3, p. 15: with spending, the aggregate labour supply `ϕn = w - σ⁻¹c` and
`y = c + g = n` give `w = (ϕ+σ⁻¹)c + ϕg`. -/
theorem fm_wage {ϕ σ w c n y g : ℝ} (hn : ϕ * n = w - σ⁻¹ * c) (hy : y = c + g) (hyn : y = n) :
    w = (ϕ + σ⁻¹) * c + ϕ * g := by
  rw [← hyn, hy] at hn
  linear_combination -hn

/-- Bilbiie, Ch 3, p. 15: the hand-to-mouth budget with taxes `c^H = w + n^H + (τ^D/λ)d - t^H`,
their labour supply, `d = -w` and `w = (ϕ+σ⁻¹)c + ϕg` give `c^H = χc + χζg - ζt^H` (for
`ϕ + σ⁻¹ ≠ 0`). -/
theorem fm_cH {ϕ σ τD lam w c g cH nH d tH : ℝ} (hden : ϕ + σ⁻¹ ≠ 0)
    (hb : cH = w + nH + τD / lam * d - tH) (hls : ϕ * nH = w - σ⁻¹ * cH) (hd : d = -w)
    (hw : w = (ϕ + σ⁻¹) * c + ϕ * g) :
    cH = chi ϕ τD lam * c + chi ϕ τD lam * zeta ϕ σ * g - zeta ϕ σ * tH := by
  have hz : (ϕ + σ⁻¹) * zeta ϕ σ = ϕ := by
    unfold zeta; rw [mul_comm]; exact div_mul_cancel₀ ϕ hden
  have key : (ϕ + σ⁻¹) *
      (cH - (chi ϕ τD lam * c + chi ϕ τD lam * zeta ϕ σ * g - zeta ϕ σ * tH)) = 0 := by
    unfold chi at *
    linear_combination ϕ * hb + hls + ϕ * (τD / lam) * hd + (1 + ϕ * (1 - τD / lam)) * hw -
      (1 + ϕ * (1 - τD / lam)) * g * hz + tH * hz
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hden
  · linarith

/-- Bilbiie, Ch 3, p. 15: with `t^H = (α/λ)g` and disposable income `ŷ = y - t = c`, the
hand-to-mouth consume `c^H = χŷ + ζ(χ - α/λ)g`. -/
theorem fm_cH_disposable {χ ζ lam α c g tH yhat cH : ℝ} (hH : cH = χ * c + χ * ζ * g - ζ * tH)
    (htH : tH = α / lam * g) (hyhat : yhat = c) : cH = χ * yhat + ζ * (χ - α / lam) * g := by
  rw [hH, htH, hyhat]; ring

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 3, p. 16: the saver consumption function on disposable income, aggregation and
`c^H_t = χŷ_t + ζ(χ - α/λ)g_t` (today; in expectation tomorrow with `ŷ = c`) give the fiscal PE
curve `c_t = [1-β(1-λχ)]ŷ_t - (1-λ)βσ r_t + β(1-λχ)E_t c_{t+1} +
βλζ(χ - α/λ)(g_t - E_t g_{t+1})`. -/
theorem fm_pe_curve {σ β lam χ ζ α : ℝ} {c cH cS yhat yH yS g r : ℕ → Ω → ℝ} {t : ℕ}
    (hS : cS t = (1 - β) • yS t - (σ * β) • r t + β • 𝔼.E t (cS (t + 1)))
    (hagg : ∀ u, c u = lam • cH u + (1 - lam) • cS u)
    (hy : yhat t = lam • yH t + (1 - lam) • yS t) (hHy : cH t = yH t)
    (hH : cH t = χ • yhat t + (ζ * (χ - α / lam)) • g t)
    (hH1 : 𝔼.E t (cH (t + 1)) =
      χ • 𝔼.E t (c (t + 1)) + (ζ * (χ - α / lam)) • 𝔼.E t (g (t + 1))) :
    c t = (1 - β * (1 - lam * χ)) • yhat t - ((1 - lam) * β * σ) • r t +
      (β * (1 - lam * χ)) • 𝔼.E t (c (t + 1)) +
      (β * lam * ζ * (χ - α / lam)) • (g t - 𝔼.E t (g (t + 1))) := by
  have h := core_pe_curve 𝔼 (s := fun u => (ζ * (χ - α / lam)) • g u) hS hagg hy hHy hH
    (by rw [hH1, map_smul])
  rw [h]
  funext ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_smul]
  ring

/-- Bilbiie, Ch 3, p. 16: with `c^H_t = χc_t + ζ(χ - α/λ)g_t`, the saver Euler equation holds
at every date iff the aggregate Euler-IS
`c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t + λζ/(1-λχ)·(χ - α/λ)(g_t - E_t g_{t+1})` does. -/
theorem fm_euler_is {σ lam χ ζ α : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c cH cS g r : ℕ → Ω → ℝ} (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t)
    (hH : ∀ t, cH t = χ • c t + (ζ * (χ - α / lam)) • g t) :
    (∀ t, cS t = 𝔼.E t (cS (t + 1)) - σ • r t) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t +
        (lam * ζ / (1 - lam * χ) * (χ - α / lam)) • (g t - 𝔼.E t (g (t + 1))) := by
  rw [core_agg_euler_iff 𝔼 hlam hlc hagg (s := fun u => (ζ * (χ - α / lam)) • g u) hH]
  refine forall_congr' fun t => ?_
  have e : (lam / (1 - lam * χ)) • ((ζ * (χ - α / lam)) • g t -
      𝔼.E t ((ζ * (χ - α / lam)) • g (t + 1))) =
      (lam * ζ / (1 - lam * χ) * (χ - α / lam)) • (g t - 𝔼.E t (g (t + 1))) := by
    rw [map_smul, ← smul_sub, smul_smul]
    congr 1
    ring
  rw [e]

/-- Bilbiie, Ch 3, p. 16: `M = 1 + ζ(λχ - α)/(1-λχ)` (for `λ ≠ 0`). -/
theorem fm_multiplier_eq {ζ lam χ α : ℝ} (hlam : lam ≠ 0) :
    multiplier ζ lam χ α = 1 + fiscalTerm ζ lam χ α := by
  have e : lam * (χ - α / lam) = lam * χ - α := by field_simp
  unfold multiplier fiscalTerm
  rw [div_mul_eq_mul_div, mul_comm lam ζ, mul_assoc, e]

/-- Bilbiie, Ch 3, p. 16 and fn 7: with a fixed real rate (`r = 0`), consumption `c = (M-1)g`
solves the aggregate Euler-IS for every spending process `g`, whatever its persistence, and
output `y = c + g` is `M g`. -/
theorem fm_multiplier_solves {ζ lam χ α σ : ℝ} (hlam : lam ≠ 0) (g : ℕ → Ω → ℝ) :
    (∀ t, fiscalTerm ζ lam χ α • g t = 𝔼.E t (fiscalTerm ζ lam χ α • g (t + 1)) -
      eulerCoef σ lam χ • (0 : Ω → ℝ) +
      (lam * ζ / (1 - lam * χ) * (χ - α / lam)) • (g t - 𝔼.E t (g (t + 1)))) ∧
      ∀ t, fiscalTerm ζ lam χ α • g t + g t = multiplier ζ lam χ α • g t := by
  have hF : lam * ζ / (1 - lam * χ) * (χ - α / lam) = fiscalTerm ζ lam χ α := by
    have := fm_multiplier_eq (ζ := ζ) (χ := χ) (α := α) hlam
    unfold multiplier at this
    linarith
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [hF, map_smul, smul_zero, sub_zero, smul_sub]
    abel
  · rw [fm_multiplier_eq hlam, add_smul, one_smul, add_comm]

/-- Bilbiie, Ch 3, p. 16: under the persistence guesses `E_t c_{t+1} = pc_t`,
`E_t g_{t+1} = pg_t` with `p ≠ 1` and a fixed real rate, the Euler-IS forces `c = (M-1)g` and
`y = c + g = Mg`, for every `p`. -/
theorem fm_multiplier_guess {ζ lam χ α p c g : ℝ} (hlam : lam ≠ 0) (hp : p ≠ 1)
    (heu : c = p * c + lam * ζ / (1 - lam * χ) * (χ - α / lam) * (g - p * g)) :
    c = fiscalTerm ζ lam χ α * g ∧ c + g = multiplier ζ lam χ α * g := by
  have hp' : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hF : lam * ζ / (1 - lam * χ) * (χ - α / lam) = fiscalTerm ζ lam χ α := by
    have := fm_multiplier_eq (ζ := ζ) (χ := χ) (α := α) hlam
    unfold multiplier at this
    linarith
  rw [hF] at heu
  have hc : c = fiscalTerm ζ lam χ α * g := by
    have : (1 - p) * (c - fiscalTerm ζ lam χ α * g) = 0 := by linear_combination heu
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hp'
    · linarith
  refine ⟨hc, ?_⟩
  rw [hc, fm_multiplier_eq hlam]
  ring

/-- Bilbiie, Ch 3, p. 16: for `λ > 0`, `ζ > 0` and `λχ < 1`, the consumption multiplier
`M - 1` is positive iff `χ > α/λ`. -/
theorem fm_cons_multiplier_pos_iff {ζ lam χ α : ℝ} (hζ : 0 < ζ) (hlam : 0 < lam)
    (hlc : lam * χ < 1) : 1 < multiplier ζ lam χ α ↔ α / lam < χ := by
  unfold multiplier
  rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left (div_pos (mul_pos hlam hζ) (by linarith)),
    sub_pos]

/-- Bilbiie, Ch 3, p. 16: the decomposition
`M = 1 + λζ/(1-λχ)[(χ-1) + (1-α/λ)] = Ω_Uniform + Ω_Transfer`. -/
theorem fm_decomposition (ζ lam χ α : ℝ) :
    multiplier ζ lam χ α = 1 + lam * ζ / (1 - lam * χ) * ((χ - 1) + (1 - α / lam)) ∧
      multiplier ζ lam χ α = multUniform ζ lam χ + multTransfer ζ lam χ α := by
  unfold multiplier multUniform multTransfer
  constructor <;> ring

/-- Bilbiie, Ch 3, p. 17: with uniform taxation `α = λ` (`λ ≠ 0`) the multiplier is
`Ω_Uniform` and the transfer part vanishes. -/
theorem fm_uniform_eq {ζ lam χ : ℝ} (hlam : lam ≠ 0) :
    multiplier ζ lam χ lam = multUniform ζ lam χ ∧ multTransfer ζ lam χ lam = 0 := by
  unfold multiplier multUniform multTransfer
  rw [div_self hlam]
  constructor <;> ring

/-- Bilbiie, Ch 3, p. 17: with uniform taxation TANK has a larger fiscal multiplier than RANK
(`Ω_Uniform > 1`) iff `χ > 1` (for `λ > 0`, `ζ > 0`, `λχ < 1`). -/
theorem fm_uniform_gt_one_iff {ζ lam χ : ℝ} (hζ : 0 < ζ) (hlam : 0 < lam) (hlc : lam * χ < 1) :
    1 < multUniform ζ lam χ ↔ 1 < χ := by
  unfold multUniform
  rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left (div_pos (mul_pos hlam hζ) (by linarith)),
    sub_pos]

/-- Bilbiie, Ch 3, p. 17: in the Campbell–Mankiw benchmark `χ = 1`, `Ω_Uniform = 1`. -/
theorem fm_uniform_cm (ζ lam : ℝ) : multUniform ζ lam 1 = 1 := by
  simp [multUniform]

/-- Bilbiie, Ch 3, p. 17: the transfer multiplier is positive iff the transfer is progressive,
`α < λ` (for `λ > 0`, `ζ > 0`, `λχ < 1`). -/
theorem fm_transfer_pos_iff {ζ lam χ α : ℝ} (hζ : 0 < ζ) (hlam : 0 < lam) (hlc : lam * χ < 1) :
    0 < multTransfer ζ lam χ α ↔ α < lam := by
  unfold multTransfer
  rw [mul_pos_iff_of_pos_left (div_pos (mul_pos hlam hζ) (by linarith)), sub_pos,
    div_lt_one hlam]

/-- Bilbiie, Ch 3, p. 17: `Ω_Transfer = ζ(λ - α)/(1-λχ)` for `λ ≠ 0`. -/
theorem fm_transfer_eq {ζ lam χ α : ℝ} (hlam : lam ≠ 0) :
    multTransfer ζ lam χ α = ζ * (lam - α) / (1 - lam * χ) := by
  have e : lam * (1 - α / lam) = lam - α := by field_simp
  unfold multTransfer
  rw [div_mul_eq_mul_div, mul_comm lam ζ, mul_assoc, e]

/-- Bilbiie, Ch 3, p. 17: the transfer multiplier survives in the Campbell–Mankiw benchmark:
at `χ = 1` it is `ζ(λ-α)/(1-λ)`, nonzero whenever `ζ ≠ 0`, `α ≠ λ`, `0 ≠ λ ≠ 1`. -/
theorem fm_transfer_cm {ζ lam α : ℝ} (hζ : ζ ≠ 0) (h0 : lam ≠ 0) (h1 : lam ≠ 1) (hα : α ≠ lam) :
    multTransfer ζ lam 1 α = ζ * (lam - α) / (1 - lam) ∧ multTransfer ζ lam 1 α ≠ 0 := by
  rw [fm_transfer_eq h0, mul_one]
  refine ⟨rfl, div_ne_zero (mul_ne_zero hζ (sub_ne_zero.mpr (Ne.symm hα)))
    (sub_ne_zero.mpr (Ne.symm h1))⟩

/-- Bilbiie, Ch 3, p. 17: at fixed `χ` and `α`, `∂Ω_Transfer/∂λ = ζ(1-αχ)/(1-λχ)²` (for
`λ ≠ 0`, `1 - λχ ≠ 0`). -/
theorem fm_transfer_hasDerivAt {ζ χ α l : ℝ} (hl : l ≠ 0) (hD : 1 - l * χ ≠ 0) :
    HasDerivAt (fun l => multTransfer ζ l χ α) (ζ * (1 - α * χ) / (1 - l * χ) ^ 2) l := by
  have hf : HasDerivAt (fun l : ℝ => ζ * (l - α)) ζ l := by
    simpa using ((hasDerivAt_id l).sub_const α).const_mul ζ
  have hg : HasDerivAt (fun l : ℝ => 1 - l * χ) (-χ) l := by
    simpa using ((hasDerivAt_id l).mul_const χ).const_sub 1
  have h : HasDerivAt (fun l => ζ * (l - α) / (1 - l * χ)) (ζ * (1 - α * χ) / (1 - l * χ) ^ 2)
      l := by
    convert hf.div hg hD using 1
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hl] with y hy
  exact fm_transfer_eq hy

/-- Bilbiie, Ch 3, p. 17 (corrected): for `0 < λ₁ < λ₂` with `λᵢχ < 1`, the transfer multiplier
is larger at `λ₂` iff `ζ(1-αχ) > 0` — a condition on `αχ`, not on `α < λ`. -/
theorem fm_transfer_lt_iff {ζ χ α l1 l2 : ℝ} (h0 : 0 < l1) (hl : l1 < l2) (h1 : l1 * χ < 1)
    (h2 : l2 * χ < 1) :
    multTransfer ζ l1 χ α < multTransfer ζ l2 χ α ↔ 0 < ζ * (1 - α * χ) := by
  rw [fm_transfer_eq h0.ne', fm_transfer_eq (by linarith : l2 ≠ 0), ← sub_pos]
  have hD1 : 0 < 1 - l1 * χ := by linarith
  have hD2 : 0 < 1 - l2 * χ := by linarith
  rw [show ζ * (l2 - α) / (1 - l2 * χ) - ζ * (l1 - α) / (1 - l1 * χ) =
      ζ * (1 - α * χ) * (l2 - l1) / ((1 - l1 * χ) * (1 - l2 * χ)) by
    set D1 := 1 - l1 * χ with e1
    set D2 := 1 - l2 * χ with e2
    field_simp
    rw [e1, e2]
    ring]
  rw [div_pos_iff_of_pos_right (mul_pos hD1 hD2), mul_pos_iff_of_pos_right (by linarith)]

/-- Bilbiie, Ch 3, p. 17 (the book's case, made precise): in the dampening case `0 ≤ χ < 1`, with
`ζ > 0` and `α < 1` (e.g. `α < λ < 1`), the transfer multiplier is increasing in `λ` on
`0 < λ₁ < λ₂ < 1`. -/
theorem fm_transfer_increasing_dampening {ζ χ α l1 l2 : ℝ} (hζ : 0 < ζ) (hχ0 : 0 ≤ χ)
    (hχ1 : χ < 1) (hα : α < 1) (h0 : 0 < l1) (hl : l1 < l2) (h2 : l2 < 1) :
    multTransfer ζ l1 χ α < multTransfer ζ l2 χ α := by
  have hl2 : l2 * χ < 1 := by nlinarith
  rw [fm_transfer_lt_iff h0 hl (by nlinarith) hl2]
  refine mul_pos hζ ?_
  rcases le_or_gt α 0 with h | h
  · nlinarith
  · nlinarith

/-- Bilbiie, Ch 3, p. 17 (counterexample to "still increasing in `λ` provided `α < λ`"): with
`ζ = 1/2`, `χ = -1 < 1` (dampening) and `α = -2`, progressive at both `λ = 1/4` and `λ = 1/2`,
the transfer multiplier falls from `9/10` to `5/6`. -/
theorem fm_transfer_counterexample :
    multTransfer (1 / 2) (1 / 4) (-1) (-2) = 9 / 10 ∧
      multTransfer (1 / 2) (1 / 2) (-1) (-2) = 5 / 6 ∧ (-2 : ℝ) < 1 / 4 ∧
      (1 / 2 : ℝ) * (-1) < 1 := by
  unfold multTransfer
  norm_num

/-- Bilbiie, Ch 3, p. 17: `χ` increases the slope `1 - β(1-λχ)` of the PE curve (for `βλ > 0`).
-/
theorem fm_pe_slope_strictMono_chi {β lam : ℝ} (h : 0 < β * lam) :
    StrictMono fun χ : ℝ => 1 - β * (1 - lam * χ) := by
  intro a b hab
  simp only
  nlinarith

/-- Bilbiie, Ch 3, p. 17 (corrected): the shift of the PE curve caused by spending of
persistence `p`, `βλζ(χ - α/λ)(1-p)` per unit of `g`, is strictly increasing in `χ` whenever
`βλζ(1-p) > 0` — for every `χ`, not only "provided that `χ > 1`". -/
theorem fm_pe_shift_strictMono_chi {β lam ζ α p : ℝ} (h : 0 < β * lam * ζ * (1 - p)) :
    StrictMono fun χ : ℝ => β * lam * ζ * (χ - α / lam) * (1 - p) := by
  intro a b hab
  simp only
  nlinarith

/-- Bilbiie, Ch 3, p. 17 (corrected): the shift `βλζ(χ - α/λ)(1-p)` is strictly decreasing in
`α` whenever `βζ(1-p) > 0` and `λ > 0` — for every `α`, not only "provided that `α < λ`". -/
theorem fm_pe_shift_strictAnti_alpha {β lam ζ χ p : ℝ} (h : 0 < β * ζ * (1 - p))
    (hlam : 0 < lam) : StrictAnti fun α : ℝ => β * lam * ζ * (χ - α / lam) * (1 - p) := by
  intro a b hab
  simp only
  have e : ∀ x : ℝ, β * lam * ζ * (χ - x / lam) * (1 - p) =
      β * ζ * (1 - p) * (lam * χ - x) := by
    intro x; field_simp
  rw [e, e]
  nlinarith

end Bilbiie.TANK
