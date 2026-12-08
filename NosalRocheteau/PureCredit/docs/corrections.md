# Corrections to the source

Places where Chapter 2 of Nosal and Rocheteau (2011), *Money, Payments, and Liquidity*, is false,
imprecise, or relies on an unstated hypothesis, and where the Lean statement departs from the
printed one. Each was found in the chapter survey (`notes-NosalRocheteau/survey_ch02.md`) or
during formalisation, and confirmed by formalisation. Lean names are relative to the namespace
`NosalRocheteau.PureCredit`.

## Claims that are false as printed

| Where | Book says | Finding |
| --- | --- | --- |
| p. 41 | (2.41) and (2.42) imply (2.39) and (2.40) | True when `σ < 1` or `V_u ≥ 0`; false at `σ = 1` (`u = 2√q, c = q, β = λ = 1/2, q = 0, y = 1`). Proved: `Reputation.part_of_cont`, `Reputation.part_of_cont_of_nonneg`; counterexample `Reputation.printed_cont_imp_part_false`. |
| p. 42 | (2.41) and (2.42) hold if `u(q) − y ≥ 0` and `−c(y) + y ≥ 0` | The second condition is `−c(q) + y ≥ 0`. With `q = 1, y = 0` the printed condition holds and the seller's (2.41) fails. Proved: `Reputation.cont_iff_surplus_nonneg`; counterexample `Reputation.printed_p42_typo_false`. |
| p. 42 | `A^R` is empty if `λ = 1` and/or `σ = 1` | `A^R = {(0,0)}` (autarky), as the book itself says on p. 44; it is never empty. Proved: `Reputation.AR_eq_singleton`; counterexample `Reputation.printed_AR_empty_false`. |
| p. 31 | a separating menu has `y_L > y_H` and `q_L > q_H` | Strict only when `δ_L > 0`; with `δ_L = 0` the separating menu `{(0,1),(0,0)}` has `q_L = q_H`. The weak inequalities and "never efficient" hold for `δ_L ≥ 0`. Proved: `Default.separating_order`, `Default.separating_strict`, `Default.separating_not_efficient`; counterexample `Default.separating_not_strict_deltaL_zero`. |
| p. 34 | `A^PR` tends to `A^C` as `r → 0` | As sets the union over `r > 0` is `A^C` without its upper boundary `y = u(q)`, plus `(0,0)`; every such point is eventually in `A^PR`. Proved: `PublicRecord.iUnion_APR`, `PublicRecord.eventually_mem_APR`; `PublicRecord.iUnion_APR_ne_AC`. |

## Missing hypotheses and gaps in the proofs

| Where | Issue | Lean |
| --- | --- | --- |
| p. 44 | `σ*` with `c(q*) = β(1−λ)(1−σ*)u(q*)` lies in `[0,1)` only if `c(q*) ≤ β(1−λ)u(q*)`. Otherwise the constraint binds for every `σ` and the conclusion (`q < q*` at the optimum) holds trivially. | `OptimalSigma.binds_everywhere_of_lt`, `OptimalSigma.sigmaStar_nonneg_iff`, `OptimalSigma.optimal_sigma_binds` (both cases); counterexample `OptimalSigma.printed_sigmaStar_not_mem` (`β = λ = 1/2` gives `σ* = −1`) |
| appendix p. 45 | The log first-order conditions cover only `θ ∈ (0,1)` and interior points; p. 26 claims the result for `θ ∈ [0,1]` (true). At `θ = 1` (2.49) fails as written. | `Commitment.nash_existsUnique_AC` (all `θ`), `Commitment.nash_boundary_theta_one`, `Commitment.nash_boundary_theta_zero`; counterexample `Commitment.not_foc_2_49_theta_one` |
| p. 31 | The shutdown of separating menus as `δ_L → 0` needs the bound on `y`. | `Default.separating_shutdown`; counterexample `Default.no_shutdown_without_bound` |
| p. 43 | "If β is close to one" (2.47) holds: only if `c(q*) ≤ (1−λ)(1−σ)u(q*)`. | monotonicity `Reputation.eq_2_47_mono` |
| p. 38 | `q_e` is "the largest solution" of `c = σu/(r+σ)`: the nonnegative roots are exactly `{0, q̂}`. | `PublicRecord.roots_eq` |
| p. 44 | The optimal-σ argument differentiates `W*`; the Lean proof assumes the Chapter 1 mixin `DMPrefs.Smooth`. | `OptimalSigma.optimal_sigma_binds`; instance `OptimalSigma.sqrtLinear_optimal_sigma` |

## Cosmetic

* Fig. 2.6 caption: "take-it-or-leave-if" for "take-it-or-leave-it".
* p. 36: "In chapter 2.1" for "In section 2.1".
