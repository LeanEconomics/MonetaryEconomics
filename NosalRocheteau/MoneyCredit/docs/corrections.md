# Corrections to the source

Places where Chapter 8 of Nosal and Rocheteau (2011), *Money, Payments, and Liquidity*, is false,
imprecise, or relies on an unstated hypothesis, and where the Lean statement departs from the
printed one. Each was found in the chapter survey (`notes-NosalRocheteau/survey_ch08.md`) or
during formalisation, and confirmed by formalisation. Lean names are relative to the namespace
`NosalRocheteau.MoneyCredit`.

## Claims that are false as printed

| Where | Book says | Finding |
| --- | --- | --- |
| p. 207 | "`z = z'` when `i < i'` is inconsistent with (8.19). Hence `z > z'`" | Needs `z' > 0` (and no atom at `ε_c`), which `u'(0) = ∞` does not deliver when `F` has no mass below `ε_c(0)`: with `u = 2√q, c = q, ζ = σ = 1` and `F` a point mass at `ε = 2`, `z = 0` is the unique solution for every `i > 1/3`. Proved: `RecordKeeping.lt_of_lt_818`; counterexample `RecordKeeping.zero_demand_counterexample`. |
| p. 206, eq. (8.19) | the FOC by differentiating under the integral | Valid when `F` has no atom at `ε_c(z)`; with `F` a point mass at `ε_c(1) = 2` (`u = 2√q, c = q, ζ = 1`) the objective has left derivative `0` and right derivative `1` at `z = 1`. Proved: `RecordKeeping.hasDerivAt_ES`; counterexample `RecordKeeping.kink_counterexample`. |

## Missing hypotheses, boundary cases and approximations

| Where | Issue | Lean |
| --- | --- | --- |
| p. 204 | "There exists a threshold `ε_c > ε̄`" is read as a split between money and credit, but `ε_c` can exceed the top of the support `ε_max`, and then no trade uses credit (e.g. `u = 2√q, c = q, ζ ≥ ε_max²`). | `RecordKeeping.money_only_of_le`, `RecordKeeping.sqrtLinear_epsC_gt` |
| p. 207 | `z → c(q*_{ε_max})` as `i → 0` needs `F` to put mass arbitrarily close to `ε_max` (the book's "support `[0, ε_max]`"). | `RecordKeeping.tendsto_zmax` |
| p. 212 | The classification covers `ζ > σ(1−θ)S*` and `ζ < σ(1−θ)S*` only. At equality there are infinitely many equilibria; at `z_0 = z_c` exactly two. | `Complementarities.isEquilibrium_iff_of_eq_bound`, `Complementarities.equilibria_infinite_of_eq_bound`, `Complementarities.isEquilibrium_iff_of_z0_eq` |
| p. 211 | (8.30) "≤ 0" at `z = 0` is undefined there (`u'(0) = ∞`); the numerator is negative for every `q > 0` when `Λ ≥ Λ_c`. | `Complementarities.num830_neg` |
| p. 208 | `θ ∈ [0, 1)`: `Λ_c` is undefined at `θ = 0`; the results take `θ ∈ (0, 1)`. | `Complementarities.lamC` |
| p. 213 | "`ζ ≈ …`" and "`W_0 ≈ σS*`": an exact welfare gap at `z_c` and a genuine limit as `i → 0`. | `Complementarities.welfare_gap_at_zc`, `Complementarities.tendsto_welfare_z0` |
| p. 225 | "From (8.55), `q_S = 0`" at `σ_S = 0`: (8.55) divides by `σ_S`; the result follows from (8.54). | `Partnerships.BuyerSystem.zu_eq_zero_of_sigmaS` |
| p. 219 | "`i_ℓ ≈ (γ−1) + r`": exactly `(γ−1) + r + (γ−1)r`, with a one-for-one derivative `1/β`. "Fischer" is a misspelling of Fisher. | `LoanMarket.fisher_identity`, `LoanMarket.hasDerivAt_fisher` |
