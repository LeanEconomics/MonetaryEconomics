# Liquidity and trading frictions: OTC markets (Nosal and Rocheteau) in Lean

This is the `NosalRocheteau/OTCMarkets/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*
(MIT Press, 2011), Chapter 12, "Liquidity and Trading Frictions" (pp. 317–338): the
Lagos–Rocheteau over-the-counter market. The library contains **202 theorems** and depends on
Mathlib and on the Nosal–Rocheteau core project `NREnvironment` (`../Environment`), of which only
the Nash split of a transferable surplus is used.

Headline results, in the namespace `NosalRocheteau.OTCMarkets`:
* **Valuation.** The Nash solution chooses the competitive holding and a fee equal to `θ` times
  the surplus, so investors face the contact rate `σ(1−θ)`; the value function has the closed form
  (12.11)–(12.12), exists and is unique, and holdings are unique (`Valuation.nash_isMax_iff`,
  `Valuation.bellman121_iff_bellman128`, `Valuation.value_exists`, `Valuation.value_unique`,
  `Valuation.demand_unique`).
* **Steady state.** The distribution (12.17)–(12.18) is the unique solution of the flow balance,
  symmetric with marginals `π`; the price is unique; as `σ → ∞` (with `θ < 1`) the market becomes
  Walrasian and fees vanish (`SteadyState.flowBalance_iff`, `SteadyState.steadyState_existsUnique`,
  `SteadyState.tendsto_price_sigma`, `SteadyState.tendsto_fee_sigma`).
* **Asset prices.** With Cobb–Douglas technologies the price rises with `σ` (a Jensen argument);
  the log case is independent of frictions; the linear case (12.25) with its signs
  (`AssetPrices.priceCD_strictMono`, `AssetPrices.price_log_1224`, `AssetPrices.linear_price_1225`).
* **Fees and spreads.** Fees vanish as `σ → ∞` and in the patient limit, but not as `σ → 0` with
  `r > 0`; the linear economy's fees (12.27) and the bid–ask spread with its signs
  (`FeesSpreads.tendsto_feeW_patient`, `FeesSpreads.not_tendsto_feeW_sigma_zero`,
  `FeesSpreads.linFee_1227`, `FeesSpreads.hasDerivAt_spread_sigma`).
* **Free entry.** Existence of a free-entry equilibrium needs `σ(υ)/υ → ∞` at `0`, which the book's
  assumptions do not give (counterexample `σ(υ) = 2√(1+υ) − 2`); uniqueness and comparative statics
  for `θ = 1` and for linear technologies, where the effect of `δ` has both signs
  (`FreeEntry.exists_entry`, `FreeEntry.no_entry_sigmaC`, `FreeEntry.entry_unique_1231`,
  `FreeEntry.entry_delta_both_signs`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Valuation](NROTCMarkets/Valuation.lean) | 46 | (12.1)–(12.14), pp. 318–325: Nash fees, the closed-form value function, holdings |
| [SteadyState](NROTCMarkets/SteadyState.lean) | 31 | (12.15)–(12.20), pp. 323–326: flow balance, the price, the frictionless limit |
| [AssetPrices](NROTCMarkets/AssetPrices.lean) | 43 | (12.21)–(12.25), pp. 326–329: Cobb–Douglas, log and linear technologies |
| [FeesSpreads](NROTCMarkets/FeesSpreads.lean) | 42 | (12.26)–(12.27), pp. 329–332: fees, their limits, bid–ask spreads |
| [FreeEntry](NROTCMarkets/FreeEntry.lean) | 40 | (12.28)–(12.31), pp. 332–336: trading delays and free entry of dealers |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
