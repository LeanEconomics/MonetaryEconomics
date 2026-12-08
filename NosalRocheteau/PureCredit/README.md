# Pure credit economies (Nosal and Rocheteau) in Lean

This is the `NosalRocheteau/PureCredit/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*
(MIT Press, 2011), Chapter 2, "Pure Credit Economies" (pp. 21–46, with the appendix). The library
contains **214 theorems** and depends on Mathlib and on the two Nosal–Rocheteau core projects,
`NREnvironment` (`../Environment`) and `NRMoneyInEquilibrium` (`../MoneyInEquilibrium`).
Following the book, incentive feasibility is defined by its one-shot-deviation inequalities; there
is no subgame-perfect equilibrium of a random-matching game.

Headline results, in the namespace `NosalRocheteau.PureCredit`:
* **Commitment.** The participation constraints give `A^C = {c(q) ≤ y ≤ u(q)}`; the generalised
  Nash solution is `q*` with payment `(1−θ)u(q*) + θc(q*)` for every `θ ∈ [0, 1]`, and over `θ`
  it traces `{q*} × [c(q*), u(q*)]` (`Commitment.eq_2_5`, `Commitment.nash_existsUnique_AC`,
  `Commitment.nash_set_eq`). The appendix first-order conditions hold for `θ ∈ (0, 1)` and fail
  as written at `θ = 1` (`Commitment.nash_focs`, `Commitment.not_foc_2_49_theta_one`).
* **Default.** Homogeneous default rescales payments and changes nothing unless payments are
  bounded (`Default.default_rescale_bijOn`, `Default.bounded_default_reduces`); with private
  types the pooling set and its efficiency condition (`Default.pooling_iff`,
  `Default.pooling_efficient_iff`); separating menus are ordered, never efficient, and shut down
  as `δ_L → 0` only with bounded payments (`Default.separating_order`,
  `Default.separating_not_efficient`, `Default.separating_shutdown`,
  `Default.no_shutdown_without_bound`); strictness needs `δ_L > 0`
  (`Default.separating_not_strict_deltaL_zero`).
* **Public record keeping.** `A^PR = {c(q) ≤ y ≤ σu(q)/(r+σ)}` (`PublicRecord.mem_APR_iff`),
  strictly inside `A^C`, growing in `σ` and as `r` falls, with the precise `r → 0` limit
  (`PublicRecord.iUnion_APR`); `q*` is incentive-feasible iff `β ≥ β̄(σ)`, `β̄` strictly
  decreasing (`PublicRecord.qstar_IF_iff_betaBar`, `PublicRecord.betaBar_strictAntiOn`); buyer
  take-it-or-leave-it credit equilibria are autarky and one credit equilibrium, efficient iff
  (2.25), otherwise at `q̂(σ/(r+σ))`, increasing in `σ` and decreasing in `r`
  (`PublicRecord.isTioliEq_iff`, `PublicRecord.tioli_efficient_iff`,
  `PublicRecord.isTioliEq_fst_eq_qe`).
* **Reputation in partnerships.** The steady state `ē = σ/(σ+λ(1−σ))` is unique and globally
  stable (`Partnership.steady_state_existsUnique`, `Partnership.tendsto_ePath`); the value
  system has the appendix closed forms (`Partnership.buyer_values_iff`,
  `Partnership.seller_values_iff`); incentive feasibility is the borrowing limit
  `y ≤ β(1−λ)(1−σ)u(q)` (`Reputation.incentiveFeasible_iff`), and `A^R = {(0,0)}`, not empty,
  when `λ = 1` or `σ = 1` (`Reputation.AR_eq_singleton`).
* **The optimal matching rate.** Welfare `W*(σ)` vanishes at `σ = 0, 1`, is positive between
  and not monotone; a maximiser exists, and at every maximiser the borrowing constraint binds and
  `q < q*` (`OptimalSigma.Wstar_not_monotoneOn`, `OptimalSigma.exists_isMaxOn_Wstar`,
  `OptimalSigma.optimal_sigma_binds`), including the case the book omits in which the
  constraint binds for every `σ` (`OptimalSigma.binds_everywhere_of_lt`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Commitment](NRPureCredit/Commitment.lean) | 28 | (2.1)–(2.8), (2.48)–(2.49), pp. 22–26, 45–46: `A^C`, Nash bargaining for every `θ`, the appendix FOCs |
| [PublicRecord](NRPureCredit/PublicRecord.lean) | 60 | (2.19)–(2.28), pp. 31–38: `A^PR`, `β̄(σ)`, take-it-or-leave-it credit equilibria |
| [Default](NRPureCredit/Default.lean) | 35 | (2.9)–(2.18), pp. 26–31: homogeneous default, pooling and separating menus |
| [Partnership](NRPureCredit/Partnership.lean) | 26 | (2.29)–(2.38), (2.50)–(2.53), pp. 38–41, 46: matching dynamics and partnership values |
| [Reputation](NRPureCredit/Reputation.lean) | 35 | (2.39)–(2.47), pp. 41–43: the endogenous borrowing limit and `A^R` |
| [OptimalSigma](NRPureCredit/OptimalSigma.lean) | 30 | pp. 43–44: welfare `W*(σ)` and the binding constraint at the optimum |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
