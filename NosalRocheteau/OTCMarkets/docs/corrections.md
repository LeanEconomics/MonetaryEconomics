# Corrections to the source

Places where Chapter 12 of Nosal and Rocheteau (2011), *Money, Payments, and Liquidity*, is false,
imprecise, or relies on an unstated hypothesis, and where the Lean statement departs from the
printed one. Each was found in the chapter survey (`notes-NosalRocheteau/survey_ch12.md`) or
during formalisation, and confirmed by formalisation. Lean names are relative to the namespace
`NosalRocheteau.OTCMarkets`.

## Claims that are false as printed

| Where | Book says | Finding |
| --- | --- | --- |
| pp. 332–333 | A free-entry steady state exists whenever `θ > 0`, because the dealers' contact rate grows without bound as `υ → 0` | The stated assumptions on `σ(υ)` do not imply it: `σ(υ) = 2√(1+υ) − 2` satisfies them all, but `σ(υ)/υ → 1`, so profits are bounded near `υ = 0` and for large `κ` no `υ > 0` is an equilibrium, for every `θ ∈ (0,1]`. Existence holds with `σ(υ)/υ → ∞` (e.g. `σ'(0) = ∞`) or `κ` small. Corrected: `FreeEntry.exists_entry`, `FreeEntry.entry_exists_1230`, `FreeEntry.entry_exists_1231`; counterexamples `FreeEntry.no_entry_sigmaC`, `FreeEntry.no_entry_1230_sigmaC`, `FreeEntry.no_entry_1231_sigmaC`. The same counterexample refutes "dealers' profits are strictly positive for small `υ`" (p. 335). |
| p. 330 | "If `σ` tends to zero … the intermediation fee goes to 0" | False with `r > 0` fixed; true as `r + s → 0` (the regime the text has in mind). Corrected: `FeesSpreads.tendsto_feeW_patient`; counterexample `FeesSpreads.not_tendsto_feeW_sigma_zero`. |
| pp. 326–327 | `k_j` increases with `σ` as long as `A_j > Ā` | Needs `θ < 1`: at `θ = 1`, `k_j` does not depend on `σ`. `AssetPrices.demand_cd_lt_iff`; counterexample `AssetPrices.cd_theta_one_counterex`. |
| pp. 322, 326 | `f̄ → f`, `k_i → f'⁻¹(rp)`, fees `→ 0` as `σ → ∞` | Need `θ < 1` (at `θ = 1` the effective contact rate is `0`). `Valuation.tendsto_fbar_sigma`, `SteadyState.tendsto_fee_sigma`; counterexamples `Valuation.not_tendsto_fbar_theta_one`, `SteadyState.not_tendsto_fee_theta_one`. |

## Missing hypotheses

| Where | Issue | Lean |
| --- | --- | --- |
| p. 325 | `∂n_ii/∂σ > 0` needs `π_i < 1` (at least two types). | `SteadyState.deriv_nss_diag_pos_iff`, `SteadyState.nss_diag_const_of_subsingleton` |
| p. 329 | `∂p/∂σ > 0` in (12.25) needs `θ < 1`. | `AssetPrices.linPrice_sigma_deriv_pos_iff` |
| p. 331 | The spread falls with `σ` only for `θ < 1`; at `θ = 1` it is constant in `σ`. | `FeesSpreads.spread_theta_one` |
| p. 325 | The unique steady state needs Inada conditions on `f_i`; they are part of `SmoothTech`. | `SteadyState.steadyState_existsUnique` |
| p. 323 | The state space `{0, …, I}` should be `{1, …, I}` (cosmetic). | `Valuation.Econ` |
