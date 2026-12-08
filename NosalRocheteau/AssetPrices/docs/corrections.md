# Corrections to the source

Places where Chapter 11 of Nosal and Rocheteau (2011), *Money, Payments, and Liquidity*, is false,
imprecise, or relies on an unstated hypothesis, and where the Lean statement departs from the
printed one. Each was found in the chapter survey (`notes-NosalRocheteau/survey_ch11.md`) or
during formalisation, and confirmed by formalisation. Lean names are relative to the namespace
`NosalRocheteau.AssetPrices`.

## Claims that are false as printed

| Where | Book says | Finding |
| --- | --- | --- |
| p. 303, eq. (11.36) | `R_k'/R_k = (1+iν_k)/(1+iν_k') > 0` for `ν_k > ν_k'` | The ratio is `> 1` (iff `i > 0`); "`> 0`" is trivially true and does not give the ordering (at `i = 0`, `R_k' = R_k`). Corrected: `YieldStructure.return_ratio_gt_one`, `YieldStructure.ratio_gt_one_iff`; `YieldStructure.printed_1136_trivial`, counterexample `YieldStructure.printed_1136_insufficient`. |
| p. 316 | "If `p > p*`, the buyer's problem has a unique solution" (`det H > 0`) | Unique for `ν ∈ [0, 1)`; at `ν = 1`, `det H = 0` and every portfolio with `z + (p+κ)a = ω(q₁)` is optimal. `det H > 0` iff `ν ∈ (0,1)`. Corrected: `ProportionalSurplus.buyer_unique`, `ProportionalSurplus.det_hessian_pos_iff`, `ProportionalSurplus.isMaxOn_Psi_nu_one_iff`; counterexample `ProportionalSurplus.buyer_not_unique_nu_one` (`u = 2√q, c = q, θ = 1/2, σ = 1, i = 1/2, r = κ = 1, p = 3`: `(0, 7/18)` and `(7/72, 0)` both optimal). |
| p. 311, first special case | `q₁ᵘ = ω⁻¹[(p*+κ)A]` | `q₁ᵘ = ω⁻¹(z₁) → ω⁻¹[ω(q*) − (p*+κ)A]`. Corrected: `Recognizability.tendsto_qu1`; counterexample `Recognizability.printed_qu1_limit_wrong`. |
| pp. 310–311 | `q₀ᵘ = q*`, `q₀ = q*`, `ψ₀ = 0` | Only in the limit `i → 0`; for every `i > 0`, `q₀ᵘ < q*` and `ψ₀ > 0`. `Recognizability.q0u_lt_qstar`, `Recognizability.psi0_pos`, `Recognizability.tendsto_q0`, `Recognizability.tendsto_psi0`. |
| p. 315 | "`z ∈ [θc(q*) + (1−θ)u(q*) − z, +∞)`" | `z = ω(qᵘ)` and `a ∈ [(ω(q*) − z)/(p*+κ), ∞)`. `ProportionalSurplus.isMaxOn_Psi_pstar_iff`. |

## Gaps, missing hypotheses and precision

| Where | Issue | Lean |
| --- | --- | --- |
| p. 294 | The monetary equilibrium exists "if" `A < (r−i)ℓ(i)/(κ(1+r))`: iff, and then `i < r`; `A < c(q*)/(p*+κ)` is necessary but not sufficient. | `MonetaryPolicy.exists_monetaryEq_iff`, `MonetaryPolicy.sqrt_not_sufficient` |
| p. 290 | `∂p/∂σ > 0` and `∂p/∂r < 0` need `q < q*`; when satiated the price does not depend on `σ`. Stated as strict monotonicity (derivatives would need second derivatives of `u`, `c`). | `LucasTree.pe_strictMonoOn_sigma`, `LucasTree.pe_strictAntiOn_r`, `LucasTree.pe_sigma_eq_of_le` |
| p. 298 | (11.21) is given as sufficient; it is necessary iff `i > 0`. | `RiskLiquidity.necessary_1121`, `RiskLiquidity.not_necessary_1121_at_zero` |
| p. 298 | (11.23) "using (11.18)" needs (11.18) at equality: given (11.19), (11.23) holds iff (11.18) binds. | `RiskLiquidity.price_1123_iff` |
| p. 298 | "Provided that `i` is sufficiently small, fiat money can have a positive value": shown by an explicit instance only (a general proof needs a fixed point in `(p, z)`). | `RiskLiquidity.instance_isOpt` |
| p. 315 | "`Ψ_za < 0`" and `Ψ_aa < 0` need `ν > 0`. | `ProportionalSurplus.hessian_za_neg_iff`, `ProportionalSurplus.hessian_aa_neg_iff` |
| p. 309 | `z₁ → −∞` as `i → r` needs money valued for all `i < r`, i.e. `σθ ≥ r(1−θ)`; `ψ₁ > 0` needs `θ < 1`. | `Recognizability.wedge_pos`, `Recognizability.psi1_pos` |
| p. 316 | The curvature condition `Δ < 0` is not an extra assumption: it follows from `u'' < 0`, `c'' ≥ 0`. | `ProportionalSurplus.curv_neg` |
