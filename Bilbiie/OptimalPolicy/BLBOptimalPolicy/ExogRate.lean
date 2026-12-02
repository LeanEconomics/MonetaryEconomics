/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBOptimalPolicy.ExogTransfers

/-!
# Optimal fiscal policy with an exogenous interest rate

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, "Optimal Fiscal Policy with Exogenous
Interest Rates", pp. 16–17. The nominal rate `i*` is exogenous and transfers `f` are chosen
under discretion; the aggregate Euler equation
`c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ)(i*_t - E_t π_{t+1}) + λz/(1-λχ)(f_t - E_t f_{t+1})` is now a
constraint. Given expectations, `f` moves `c` one for one (`λz ≠ 0`), and along the Euler line
inequality is `γ = -c/λ + h` with `h` predetermined, so the period problem is the generic one of
`DiscretionLQ` with `g = -1/λ`.

## Main results

* `er_gamma_line`: along the Euler line, `(1-χ)/(1-λ) c - z/(1-λ) f = -c/λ + z e/((1-λ)b)`.
* `er_period_iff`: the period problem is solved iff `κπ + α_y c - (α_γ/λ) γ = 0` (necessary and
  sufficient); `er_iff_foc`: the discretionary equilibrium is the Phillips curve, the Euler
  equation and this first-order condition.
* `er_block_iff`: with AR(1) `i*` and `u` of persistence `p`, the coefficients of a solution
  linear in `(i*, u)` satisfy the three equations iff consumption has the printed coefficients
  `c_i = -σ(1-λ)/(1-p) Ψ`, `c_u = -(λθϕσ - pσ(1-λ)/(1-p))/(1-βp) Ψ` (with inflation from the
  Phillips curve and transfers from the Euler equation): existence and uniqueness among
  minimal-state-variable solutions.
* `er_fiscal_reaction`: for `p = 0` the fiscal reaction function
  `zf = -θϕσ(1-λχ)/D u + ((1+θκ)ϕσ + χ - 1)/D σ(1-λ) i*`, `D = (1+θκ)ϕσλ + 1 - λ`, as printed;
  `er_tax_on_htm`: a positive cost-push shock brings a tax on the hand-to-mouth iff `λχ < 1`, and
  a recession.
* `er_psi_neg_example`: `Ψ` is not positive in general (the book does not assume it).
-/

namespace Bilbiie.OptimalPolicy

open Gali.DiscretionCommitment Gali.DiscretionCommitment.LossAndCostPush Bilbiie.TANK

/-- Bilbiie, Ch 8, p. 15: the transfers loss as a function of `(π, c, f)`:
`π² + A c² + B ((1-χ)/(1-λ) c - z/(1-λ) f)²`. -/
noncomputable def fiscalLoss (A B lam χ z infl c f : ℝ) : ℝ :=
  infl ^ 2 + A * c ^ 2 + B * ((1 - χ) / (1 - lam) * c - z / (1 - lam) * f) ^ 2

/-- Bilbiie, Ch 8, p. 17: on the Euler line `c = e + b f` with `b = λz/(1-λχ)`, inequality is
`(1-χ)/(1-λ) c - z/(1-λ) f = -c/λ + z e/((1-λ) b)` (`λ ≠ 0, 1`, `z ≠ 0`, `λχ ≠ 1`). -/
theorem er_gamma_line {lam χ z e b c f : ℝ} (hl0 : lam ≠ 0) (hl1 : 1 - lam ≠ 0) (hz : z ≠ 0)
    (hlc : 1 - lam * χ ≠ 0) (hb : b = lam * z / (1 - lam * χ)) (hc : c = e + b * f) :
    (1 - χ) / (1 - lam) * c - z / (1 - lam) * f = -(1 / lam) * c + z * e / ((1 - lam) * b) := by
  have hbne : b ≠ 0 := by rw [hb]; exact div_ne_zero (mul_ne_zero hl0 hz) hlc
  have hf : f = (c - e) / b := by field_simp; linarith
  rw [hf, hb]
  field_simp
  ring

/-- Bilbiie, Ch 8, p. 17 (**the period problem with an exogenous rate**, necessary and
sufficient): with `ϑ = A + B/λ² > 0`, a triple `(π, c, f)` minimises the loss over the
Phillips-curve line `π = κc + υ` and the Euler line `c = e + b f` (`b = λz/(1-λχ)`) iff it lies on
both and `κπ + A c - (B/λ) γ = 0`, `γ = (1-χ)/(1-λ) c - z/(1-λ) f`. -/
theorem er_period_iff {A B κ υ lam χ z e b infl c f : ℝ} (hl0 : lam ≠ 0) (hl1 : 1 - lam ≠ 0)
    (hz : z ≠ 0) (hlc : 1 - lam * χ ≠ 0) (hb : b = lam * z / (1 - lam * χ))
    (hϑ : 0 < ineqWeight A B (-(1 / lam))) :
    (infl = κ * c + υ ∧ c = e + b * f ∧ ∀ infl' c' f', infl' = κ * c' + υ → c' = e + b * f' →
        fiscalLoss A B lam χ z infl c f ≤ fiscalLoss A B lam χ z infl' c' f') ↔
      (infl = κ * c + υ ∧ c = e + b * f ∧
        κ * infl + A * c - B / lam * ((1 - χ) / (1 - lam) * c - z / (1 - lam) * f) = 0) := by
  have hbne : b ≠ 0 := by rw [hb]; exact div_ne_zero (mul_ne_zero hl0 hz) hlc
  set h := z * e / ((1 - lam) * b)
  have hL : ∀ p' c' f', c' = e + b * f' →
      fiscalLoss A B lam χ z p' c' f' = ineqLoss A B (-(1 / lam)) p' c' h := by
    intro p' c' f' hc'
    unfold fiscalLoss ineqLoss
    rw [er_gamma_line hl0 hl1 hz hlc hb hc']
  constructor
  · rintro ⟨hp, hc, hmin⟩
    refine ⟨hp, hc, ?_⟩
    have := ((dlq_period_iff (h := h) (υ := υ) (κ := κ) hϑ).mp ⟨hp, fun p' x' hp' => by
      have hc' : x' = e + b * ((x' - e) / b) := by field_simp; ring
      rw [← hL infl c f hc, ← hL p' x' _ hc']
      exact hmin p' x' _ hp' hc'⟩).2
    rw [er_gamma_line hl0 hl1 hz hlc hb hc]
    linear_combination this
  · rintro ⟨hp, hc, hf⟩
    refine ⟨hp, hc, fun p' c' f' hp' hc' => ?_⟩
    have key := ((dlq_period_iff (h := h) (υ := υ) (κ := κ) hϑ).mpr ⟨hp, by
      rw [er_gamma_line hl0 hl1 hz hlc hb hc] at hf
      linear_combination hf⟩).2 p' c' hp'
    rw [hL infl c f hc, hL p' c' f' hc']
    exact key

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 8, pp. 16–17: a **discretionary equilibrium with an exogenous rate** `i*`: the
Phillips curve and the aggregate Euler equation hold and, at each date and state, `(π, c, f)`
minimises the loss over the two constraint lines, taking expectations as given. -/
def FiscalDiscretionEq (β κ A B σ lam χ z : ℝ) (istar u c infl f : ℕ → Ω → ℝ) : Prop :=
  NKPC 𝔼 β κ c u infl ∧
  (∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (istar t - 𝔼.E t (infl (t + 1))) +
    (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) ∧
  ∀ t ω, ∀ infl' c' f' : ℝ, infl' = κ * c' + (β * 𝔼.E t (infl (t + 1)) ω + u t ω) →
    c' = (𝔼.E t (c (t + 1)) ω - eulerCoef σ lam χ * (istar t ω - 𝔼.E t (infl (t + 1)) ω) -
      lam * z / (1 - lam * χ) * 𝔼.E t (f (t + 1)) ω) + lam * z / (1 - lam * χ) * f' →
    fiscalLoss A B lam χ z (infl t ω) (c t ω) (f t ω) ≤ fiscalLoss A B lam χ z infl' c' f'

/-- Bilbiie, Ch 8, p. 17 (**necessary and sufficient**): the discretionary equilibrium with an
exogenous rate is exactly the Phillips curve, the Euler equation and the first-order condition
`κπ_t + A c_t - (B/λ) γ_t = 0` at every date. -/
theorem er_iff_foc {β κ A B σ lam χ z : ℝ} (hl0 : lam ≠ 0) (hl1 : 1 - lam ≠ 0) (hz : z ≠ 0)
    (hlc : 1 - lam * χ ≠ 0) (hϑ : 0 < ineqWeight A B (-(1 / lam)))
    {istar u c infl f : ℕ → Ω → ℝ} :
    FiscalDiscretionEq 𝔼 β κ A B σ lam χ z istar u c infl f ↔
      NKPC 𝔼 β κ c u infl ∧
      (∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (istar t - 𝔼.E t (infl (t + 1))) +
        (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) ∧
      ∀ t, κ • infl t + A • c t -
        (B / lam) • (((1 - χ) / (1 - lam)) • c t - (z / (1 - lam)) • f t) = 0 := by
  have hpt : ∀ (hn : NKPC 𝔼 β κ c u infl) t ω,
      infl t ω = κ * c t ω + (β * 𝔼.E t (infl (t + 1)) ω + u t ω) := fun hn t ω => by
    have := congrFun (hn t) ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hct : ∀ (he : ∀ t, c t = 𝔼.E t (c (t + 1)) -
      eulerCoef σ lam χ • (istar t - 𝔼.E t (infl (t + 1))) +
        (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) t ω,
      c t ω = (𝔼.E t (c (t + 1)) ω - eulerCoef σ lam χ * (istar t ω - 𝔼.E t (infl (t + 1)) ω) -
        lam * z / (1 - lam * χ) * 𝔼.E t (f (t + 1)) ω) + lam * z / (1 - lam * χ) * f t ω :=
    fun he t ω => by
      have := congrFun (he t) ω
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
  constructor
  · rintro ⟨hn, he, hmin⟩
    refine ⟨hn, he, fun t => funext fun ω => ?_⟩
    have := ((er_period_iff hl0 hl1 hz hlc rfl hϑ).mp ⟨hpt hn t ω, hct he t ω, hmin t ω⟩).2.2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact this
  · rintro ⟨hn, he, hf⟩
    refine ⟨hn, he, fun t ω => ((er_period_iff hl0 hl1 hz hlc rfl hϑ).mpr
      ⟨hpt hn t ω, hct he t ω, ?_⟩).2.2⟩
    have := congrFun (hf t) ω
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this

/-- Bilbiie, Ch 8, p. 17: `Ψ = [λϕσ(1 + κθ/(1-βp)) + (1-λ)(1 - pσ/(1-p) · κ/(1-βp))]⁻¹`. -/
noncomputable def psiEr (β p κ θ lam ϕ σ : ℝ) : ℝ :=
  (lam * ϕ * σ * (1 + κ * θ / (1 - β * p)) +
    (1 - lam) * (1 - p * (σ / (1 - p)) * (κ / (1 - β * p))))⁻¹

/-- Bilbiie, Ch 8, p. 17: the coefficient of `i*` in consumption, `c_i = -σ(1-λ)/(1-p) Ψ`. -/
noncomputable def erCi (β p κ θ lam ϕ σ : ℝ) : ℝ :=
  -(σ * (1 - lam) / (1 - p)) * psiEr β p κ θ lam ϕ σ

/-- Bilbiie, Ch 8, p. 17: the coefficient of `u` in consumption,
`c_u = -(λθϕσ - pσ/(1-p)(1-λ))/(1-βp) Ψ`. -/
noncomputable def erCu (β p κ θ lam ϕ σ : ℝ) : ℝ :=
  -((lam * θ * ϕ * σ - p * (σ / (1 - p)) * (1 - lam)) / (1 - β * p)) * psiEr β p κ θ lam ϕ σ

/-- Bilbiie, Ch 8, p. 17 (**the minimal-state-variable solution, existence and uniqueness**):
let `i*`, `u` be AR(1) with persistence `p ≠ 1` and look for coefficients `(c, π, f)` of one shock
(`ι = 1, υ = 0` for `i*`; `ι = 0, υ = 1` for `u`). The Phillips curve
`(1-βp)π = κc + υ`, the Euler equation `(1-p)c = -a(ι - pπ) + b(1-p)f` and the first-order
condition hold iff `c = c_i ι + c_u υ` (the printed coefficients), `π = (κc + υ)/(1-βp)` and
`f = ((1-p)c + a(ι - pπ))/(b(1-p))`, provided `Ψ⁻¹ ≠ 0`. Here `κ = θ(ϕ+σ⁻¹)/ψ`,
`a = σ(1-λ)/(1-λχ)`, `b = λz/(1-λχ)`, `A = α_y`, `B = α_γ`. -/
theorem er_block_iff {β p θ lam χ ϕ σ ψ κ ι υ c infl f : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hϕ : 0 < ϕ) (hσ : 0 < σ) (hψ : 0 < ψ) (hlc : 1 - lam * χ ≠ 0) (hD : 1 - β * p ≠ 0)
    (hp : 1 - p ≠ 0) (hκ : κ = kappaT θ σ ϕ ψ) (hΨ : (psiEr β p κ θ lam ϕ σ)⁻¹ ≠ 0) :
    ((1 - β * p) * infl = κ * c + υ ∧
      (1 - p) * c = -(eulerCoef σ lam χ * (ι - p * infl)) +
        lam * zeta ϕ σ / (1 - lam * χ) * ((1 - p) * f) ∧
      κ * infl + alphaY σ ϕ ψ * c - alphaGamma lam σ ϕ ψ / lam *
        ((1 - χ) / (1 - lam) * c - zeta ϕ σ / (1 - lam) * f) = 0) ↔
      (c = erCi β p κ θ lam ϕ σ * ι + erCu β p κ θ lam ϕ σ * υ ∧
        infl = (κ * c + υ) / (1 - β * p) ∧
        f = ((1 - p) * c + eulerCoef σ lam χ * (ι - p * infl)) /
          (lam * zeta ϕ σ / (1 - lam * χ) * (1 - p))) := by
  have hl1 : 1 - lam ≠ 0 := by linarith
  have hl0 : lam ≠ 0 := h0.ne'
  have hz : zeta ϕ σ ≠ 0 := by unfold zeta; positivity
  have hb : lam * zeta ϕ σ / (1 - lam * χ) * (1 - p) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hl0 hz) hlc) hp
  have hden : ϕ + σ⁻¹ ≠ 0 := by positivity
  have hA : alphaY σ ϕ ψ ≠ 0 := by unfold alphaY; positivity
  set P := (psiEr β p κ θ lam ϕ σ)⁻¹ with hP
  have hPdef : P = lam * ϕ * σ * (1 + κ * θ / (1 - β * p)) +
      (1 - lam) * (1 - p * (σ / (1 - p)) * (κ / (1 - β * p))) := by
    rw [hP, psiEr, inv_inv]
  -- the first-order condition is a nonzero multiple of a linear equation in `c`
  have key : ∀ c infl f, (1 - β * p) * infl = κ * c + υ →
      (1 - p) * c = -(eulerCoef σ lam χ * (ι - p * infl)) +
        lam * zeta ϕ σ / (1 - lam * χ) * ((1 - p) * f) →
      κ * infl + alphaY σ ϕ ψ * c - alphaGamma lam σ ϕ ψ / lam *
          ((1 - χ) / (1 - lam) * c - zeta ϕ σ / (1 - lam) * f) =
        alphaY σ ϕ ψ / (lam * σ * ϕ) * (P * c + (1 - lam) * σ * ι / (1 - p) +
          (lam * σ * ϕ * θ - (1 - lam) * σ * p / (1 - p)) * υ / (1 - β * p)) := by
    intro c infl f hN hE
    have hπ : infl = (κ * c + υ) / (1 - β * p) := by field_simp; linarith
    have hf : f = ((1 - p) * c + eulerCoef σ lam χ * (ι - p * infl)) /
        (lam * zeta ϕ σ / (1 - lam * χ) * (1 - p)) := by
      field_simp
      field_simp at hE
      linarith
    rw [hf, hπ, hPdef, hκ]
    unfold alphaGamma alphaY zeta eulerCoef kappaT
    field_simp
    ring
  have hfac : alphaY σ ϕ ψ / (lam * σ * ϕ) ≠ 0 := div_ne_zero hA (by positivity)
  have hsolve : ∀ c, P * c + (1 - lam) * σ * ι / (1 - p) +
      (lam * σ * ϕ * θ - (1 - lam) * σ * p / (1 - p)) * υ / (1 - β * p) = 0 ↔
      c = erCi β p κ θ lam ϕ σ * ι + erCu β p κ θ lam ϕ σ * υ := by
    intro c
    have hΨ' : psiEr β p κ θ lam ϕ σ = P⁻¹ := by rw [hP, inv_inv]
    unfold erCi erCu
    rw [hΨ']
    constructor
    · intro e
      have hc : c = -((1 - lam) * σ * ι / (1 - p) +
          (lam * σ * ϕ * θ - (1 - lam) * σ * p / (1 - p)) * υ / (1 - β * p)) / P := by
        rw [eq_div_iff hΨ]; linarith
      rw [hc]
      field_simp
      ring
    · intro e
      rw [e]
      field_simp
      ring
  constructor
  · rintro ⟨hN, hE, hF⟩
    have hπ : infl = (κ * c + υ) / (1 - β * p) := by field_simp; linarith
    refine ⟨?_, hπ, ?_⟩
    · rw [key c infl f hN hE] at hF
      exact (hsolve c).mp ((mul_eq_zero.mp hF).resolve_left hfac)
    · field_simp
      field_simp at hE
      linarith
  · rintro ⟨hc, hπ, hf⟩
    have hN : (1 - β * p) * infl = κ * c + υ := by rw [hπ]; field_simp
    have hE : (1 - p) * c = -(eulerCoef σ lam χ * (ι - p * infl)) +
        lam * zeta ϕ σ / (1 - lam * χ) * ((1 - p) * f) := by
      rw [hf]; field_simp; ring
    refine ⟨hN, hE, ?_⟩
    rw [key c infl f hN hE, (hsolve c).mpr hc, mul_zero]

/-- Bilbiie, Ch 8, p. 17 (**the fiscal reaction function**, `p = 0`): with `p = 0` the optimal
transfers satisfy `z f = -θϕσ(1-λχ)/D · u + ((1+θκ)ϕσ + χ - 1)/D · σ(1-λ) i*`,
`D = (1+θκ)ϕσλ + 1 - λ`, i.e. for each shock block `zf = -θϕσ(1-λχ)/D υ + ((1+θκ)ϕσ + χ - 1)/D
σ(1-λ) ι`. -/
theorem er_fiscal_reaction {θ lam χ ϕ σ ψ κ ι υ c infl f : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hϕ : 0 < ϕ) (hσ : 0 < σ) (hψ : 0 < ψ) (hθ : 0 ≤ θ) (hlc : 1 - lam * χ ≠ 0)
    (hκ : κ = kappaT θ σ ϕ ψ)
    (hc : c = erCi 0 0 κ θ lam ϕ σ * ι + erCu 0 0 κ θ lam ϕ σ * υ)
    (hf : f = ((1 - 0) * c + eulerCoef σ lam χ * (ι - 0 * infl)) /
      (lam * zeta ϕ σ / (1 - lam * χ) * (1 - 0))) :
    zeta ϕ σ * f = -(θ * ϕ * σ * (1 - lam * χ) / ((1 + θ * κ) * ϕ * σ * lam + 1 - lam)) * υ +
      ((1 + θ * κ) * ϕ * σ + χ - 1) / ((1 + θ * κ) * ϕ * σ * lam + 1 - lam) *
        (σ * (1 - lam)) * ι := by
  have hl1 : 0 < 1 - lam := by linarith
  have hl0 : lam ≠ 0 := h0.ne'
  have hz : zeta ϕ σ ≠ 0 := by unfold zeta; positivity
  have hκ0 : 0 ≤ κ := by rw [hκ, kappaT]; positivity
  have hDpos : 0 < (1 + θ * κ) * ϕ * σ * lam + 1 - lam := by
    have : 0 ≤ θ * κ := mul_nonneg hθ hκ0
    nlinarith [mul_pos (mul_pos hϕ hσ) h0]
  have hpsi : psiEr 0 0 κ θ lam ϕ σ = ((1 + θ * κ) * ϕ * σ * lam + 1 - lam)⁻¹ := by
    unfold psiEr; congr 1; ring
  have hDne : 1 - lam + lam * θ * ϕ * σ * κ + lam * ϕ * σ ≠ 0 := by nlinarith
  rw [hf, hc]
  unfold erCi erCu eulerCoef
  rw [hpsi]
  have hinv : (1 - lam + lam * θ * ϕ * σ * κ + lam * ϕ * σ) *
      (1 - lam + lam * θ * ϕ * σ * κ + lam * ϕ * σ)⁻¹ = 1 := mul_inv_cancel₀ hDne
  field_simp
  linear_combination (-(1 - lam) * ι) * hinv

/-- Bilbiie, Ch 8, p. 17 ("a positive cost-push shock … the fiscal policymaker optimally
responds by introducing a tax on hand-to-mouth households. This leads to a recession"): at
`p = 0` the response of `zf` to `u` is negative iff `λχ < 1`, and consumption falls,
`c_u = -λθϕσ Ψ < 0` (for `θ > 0`). -/
theorem er_tax_on_htm {θ lam χ ϕ σ ψ κ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hϕ : 0 < ϕ)
    (hσ : 0 < σ) (hψ : 0 < ψ) (hθ : 0 < θ) (hκ : κ = kappaT θ σ ϕ ψ) :
    (-(θ * ϕ * σ * (1 - lam * χ) / ((1 + θ * κ) * ϕ * σ * lam + 1 - lam)) < 0 ↔
      lam * χ < 1) ∧ erCu 0 0 κ θ lam ϕ σ < 0 := by
  have hl1 : 0 < 1 - lam := by linarith
  have hκ0 : 0 < κ := by rw [hκ, kappaT]; positivity
  have hDpos : 0 < (1 + θ * κ) * ϕ * σ * lam + 1 - lam := by
    nlinarith [mul_pos (mul_pos hϕ hσ) h0, mul_pos hθ hκ0]
  have hpsi : psiEr 0 0 κ θ lam ϕ σ = ((1 + θ * κ) * ϕ * σ * lam + 1 - lam)⁻¹ := by
    unfold psiEr; congr 1; ring
  constructor
  · rw [neg_lt_zero]
    constructor
    · intro h
      have h2 := (div_pos_iff.mp h)
      rcases h2 with h2 | h2
      · have := h2.1
        have hpos : 0 < θ * ϕ * σ := by positivity
        by_contra hc
        have hc' : 1 ≤ lam * χ := not_lt.mp hc
        nlinarith
      · linarith [h2.2]
    · intro h
      apply div_pos _ hDpos
      have : 0 < 1 - lam * χ := by linarith
      positivity
  · unfold erCu
    rw [hpsi]
    have : 0 < (lam * θ * ϕ * σ - 0 * (σ / (1 - 0)) * (1 - lam)) / (1 - 0 * 0) := by
      simp only [zero_mul, sub_zero, mul_zero]
      positivity
    have := inv_pos.mpr hDpos
    nlinarith

/-- Bilbiie, Ch 8, p. 17: `Ψ` need not be positive: at `λ = 1/2`, `σ = ϕ = θ = 1`, `κ = 1`,
`β = 1/2`, `p = 9/10`, `Ψ⁻¹ = -69/11`. -/
theorem er_psi_neg_example : (psiEr (1 / 2) (9 / 10) 1 1 (1 / 2) 1 1)⁻¹ = -69 / 11 := by
  unfold psiEr
  rw [inv_inv]
  norm_num

end Bilbiie.OptimalPolicy
