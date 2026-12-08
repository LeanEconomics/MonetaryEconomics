# The properties of money (Nosal and Rocheteau) in Lean

This is the `NosalRocheteau/PropertiesOfMoney/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*
(MIT Press, 2011), Chapter 5, "Properties of Money" (pp. 99–125, with both appendices). The library
contains **344 theorems** and depends on Mathlib and on the two Nosal–Rocheteau core projects,
`NREnvironment` (`../Environment`) and `NRMoneyInEquilibrium` (`../MoneyInEquilibrium`).
Match-specific preference shocks are a general probability measure on `[0, ∞)` with a finite,
positive mean (`Reservation.Shock.ShockDist`); nothing is restricted to finite support or densities.

Headline results, in the namespace `NosalRocheteau.PropertiesOfMoney`:
* **Indivisible money and a currency shortage.** The reservation shock `ε_R(φ) = φ/u∘c⁻¹(φ)` is
  strictly increasing; the reservation equation (5.9), via the layer-cake identity
  `∫_x^∞(ε−x)dF = ∫_x^∞(1−F)`, has a unique root, increasing in `σ` and decreasing in `r`
  (`Reservation.Rule.epsR_strictMonoOn`, `Reservation.Shock.tailInt_eq_layercake`,
  `Reservation.Value.existsUnique_eq58`). **The value of money need not exist**: it does iff
  `c = ε_R u` has a positive root, which can fail under the standing assumptions
  (`Reservation.Value.exists_eq55_iff`, `Reservation.Instances.no_monetary_eq_counterexample`).
  The inefficiencies (no trade, too much, too little) and welfare rising in `M`
  (`Reservation.Planner.no_trade_inefficiency`, `Reservation.Planner.too_much_trade_at_epsR`,
  `Reservation.Welfare.welfare_strictMonoOn`).
* **Lotteries and divisible money.** Lotteries give trade in every match and `q*` iff
  `c(q*) ≤ σu(q*)/(r+σ)` (`Lotteries.Equilibrium.existsUnique_eq512`,
  `Lotteries.Equilibrium.lotQ_eq_qstar_iff`); with divisible money only too little trade remains,
  vanishing as `r → 0` (`DivisibleShocks.FOC.too_little_trade`, `DivisibleShocks.Limit.tendsto_divQ`).
  Holding one unit is optimal when `M < 1` (`IndivisibleHoldings.holdings_optimal`).
* **Portability.** A carrying cost is the Chapter 4 problem at an effective price; for
  `u = q^(1−a)/(1−a)` with `0 < a < 1` (not `a < 1` as printed) there are two, one or no steady
  states as `κM` is below, at or above `κ̄`, with `q_H` decreasing and `q_L` increasing in `κ` and
  `M`, paths from below `q_H` converging to `q_L`; commodity money has a fundamental-value floor
  (`PortabilityExample.two_roots_iff`, `PortabilityExample.roots_of_eq_kbar`,
  `PortabilityExample.highRoot_anti_kappa`, `PortabilityExample.tendsto_lowRoot`,
  `PortabilityExample.printed_at_most_one_root`, `Portability.IsPortPath.fundamental_le`).
* **Recognizability.** With a counterfeiting cost `k`, `q = min(q_r, c⁻¹(k))`, increasing in `k`
  below `k̄`, and a monetary equilibrium exists for every `k > 0` with no counterfeiting
  (`Counterfeiting.cq_eq_min`, `Counterfeiting.cq_strictMonoOn`, `Counterfeiting.exists_monetary`).
* **Shi–Trejos–Wright.** A unique `q > 0` with its comparative statics, and the ODE (5.45): from
  below the steady state the value of money falls to zero, from above it explodes
  (`ShiTrejosWright.existsUnique_542`, `ShiTrejosWright.tendsto_zero`, `ShiTrejosWright.tendsto_atTop`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Reservation](NRPropertiesOfMoney/Reservation.lean) | 72 | (5.1)–(5.9), pp. 102–107: `ε_R`, the shock distribution, the reservation equation, the planner, the inefficiencies |
| [Lotteries](NRPropertiesOfMoney/Lotteries.lean) | 47 | (5.10)–(5.14), pp. 107–109: the lottery offer and its equilibrium |
| [DivisibleShocks](NRPropertiesOfMoney/DivisibleShocks.lean) | 28 | (5.15)–(5.18), pp. 110–111: divisible money with shocks, the FOC, the `r → 0` limit |
| [IndivisibleHoldings](NRPropertiesOfMoney/IndivisibleHoldings.lean) | 26 | Appendix 1, pp. 121–122: why holdings stay in `{0, 1}` |
| [Portability](NRPropertiesOfMoney/Portability.lean) | 27 | (5.19)–(5.25), pp. 111–115: carrying costs, (5.24), commodity money |
| [PortabilityExample](NRPropertiesOfMoney/PortabilityExample.lean) | 78 | (5.26)–(5.27), pp. 113–115: two steady states, comparative statics, dynamics |
| [Counterfeiting](NRPropertiesOfMoney/Counterfeiting.lean) | 29 | (5.28)–(5.38), pp. 115–119: the no-counterfeiting constraint and `k̄` |
| [ShiTrejosWright](NRPropertiesOfMoney/ShiTrejosWright.lean) | 37 | Appendix 2, (5.39)–(5.45), pp. 122–125: the continuous-time model and its ODE |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
