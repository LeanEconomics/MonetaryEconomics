# The optimum quantity of money (Nosal and Rocheteau) in Lean

This is the `NosalRocheteau/OptimumQuantity/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*
(MIT Press, 2011), Chapter 6, "The Optimum Quantity of Money" (pp. 127–160). The library contains
**247 theorems** and depends on Mathlib and on the two Nosal–Rocheteau core projects,
`NREnvironment` (`../Environment`) and `NRMoneyInEquilibrium` (`../MoneyInEquilibrium`), whose
money demand, bargaining protocols, Walrasian pricing and competitive posting it applies.

Headline results, in the namespace `NosalRocheteau.OptimumQuantity`:
* **The Friedman rule.** With money growth `γ`, `1 + i = (1+r)γ` (not `i = (1+r)γ` as printed);
  the traded quantity `q(i)` is unique, strictly decreasing, `q(0) = q*` and `q(i) → q*`; welfare
  is strictly decreasing in `i`, so the Friedman rule `γ = β` is uniquely optimal, and there is
  no equilibrium for `γ < β` (`FriedmanRule.qEq_strictAntiOn`, `FriedmanRule.tendsto_qEq`,
  `FriedmanRule.friedman_rule_optimal`, `FriedmanRule.printed_nominalRate_false`).
* **Interest on currency.** The first-order condition is
  `u'/c' = 1 + [γ − β(1+i_m)]/[σβ(1+i_m)]`, with `σ` in the denominator, not as printed; `q = q*`
  iff `γ = β(1+i_m)`; with zero transfers `u'/c' = 1 + r/σ`, not `1 + r`
  (`InterestOnCurrency.ratio_617`, `InterestOnCurrency.efficient_iff_618`,
  `InterestOnCurrency.printed_617_false`, `InterestOnCurrency.printed_T_zero_false`).
* **The Friedman rule and the first best.** Under Nash bargaining with `θ < 1` the Friedman rule is
  optimal yet `q < q*`; proportional bargaining, Walrasian pricing and posting attain `q*`
  (`Protocols.nash_argmax_antitone`, `Protocols.nash_fr_inefficient`, `Protocols.prop_fr_traded`,
  `Protocols.walras_fr_iff`, `Protocols.posting_fr_iff`).
* **Necessity.** An individually rational, pairwise Pareto-efficient mechanism implements `q*`
  for every `γ ≤ γ̄` (6.24) (superneutrality), and at price stability iff (6.25)
  (`Necessity.mech_pairwiseEfficient`, `Necessity.exists_monetary_gamma_iff`,
  `Necessity.gammaBar_ge_one_iff_625`).
* **Feasibility.** With voluntary taxes the Friedman rule is feasible iff (6.29), the same
  condition as (6.25); otherwise feasibility holds exactly for `γ` above a threshold in `(β, 1)`
  (`Feasibility.friedmanRule_feasible_iff`, `Feasibility.cond629_iff_gammabar`,
  `Feasibility.exists_gamma_low`).
* **Trading frictions.** The buyer share `n` falls with `i`; the Hosios condition is `n = 1/2`;
  with `q(0) = q*` a small deviation from the Friedman rule raises welfare iff `n > 1/2`; under
  proportional bargaining the Friedman rule is globally optimal for `θ < 1/2` and a deviation is
  optimal for `θ ∈ (1/2, 1)`, with an explicit equilibrium path for `u = 2√q, c = q`
  (`TradingFrictions.hosios_iff_half`, `TradingFrictions.deviation_optimal_iff`,
  `TradingFrictions.prop_fr_optimal`, `TradingFrictions.sqrtLinear_prop_deviation`).
* **Distribution.** With unproductive buyers, inflation slightly above zero raises welfare; the
  book's derivative divides by `c'(0) = 0` and does not exist, but the right difference quotient
  tends to `+∞` (`Distribution.welfare_rises`, `Distribution.not_hasDerivWithinAt_welfare`).
* **The welfare cost of inflation.** The area under the money-demand curve equals the surplus
  lost, for any protocol; under proportional bargaining the private loss is `θ` times the social
  loss (`WelfareCost.area_tioli`, `WelfareCost.area_general`, `WelfareCost.area_prop`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [FriedmanRule](NROptimumQuantity/FriedmanRule.lean) | 46 | (6.1)–(6.8), pp. 129–132: money growth, `q(i)`, optimality of the Friedman rule |
| [InterestOnCurrency](NROptimumQuantity/InterestOnCurrency.lean) | 28 | (6.9)–(6.18), pp. 133–135: interest on currency, the corrected (6.17) |
| [Protocols](NROptimumQuantity/Protocols.lean) | 27 | (6.19)–(6.22), pp. 135–137: Nash, proportional, Walrasian and posting at the Friedman rule |
| [Necessity](NROptimumQuantity/Necessity.lean) | 26 | (6.23)–(6.25), pp. 138–142: the efficient mechanism, `γ̄`, superneutrality |
| [Feasibility](NROptimumQuantity/Feasibility.lean) | 17 | (6.26)–(6.29), pp. 142–144: voluntary taxes and the lower bound on `γ` |
| [TradingFrictions](NROptimumQuantity/TradingFrictions.lean) | 43 | (6.30)–(6.41), pp. 144–150: buyer–seller composition, Hosios, deviations from the Friedman rule |
| [Distribution](NROptimumQuantity/Distribution.lean) | 37 | (6.42)–(6.50), pp. 150–153: unproductive buyers, dispersion, welfare above `γ = 1` |
| [WelfareCost](NROptimumQuantity/WelfareCost.lean) | 23 | pp. 154–158: areas under money demand, private versus social loss |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
