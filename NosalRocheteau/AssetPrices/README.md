# Liquidity, monetary policy and asset prices (Nosal and Rocheteau) in Lean

This is the `NosalRocheteau/AssetPrices/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*
(MIT Press, 2011), Chapter 11, "Liquidity, Monetary Policy, and Asset Prices" (pp. 285–316, with
the appendix). The library contains **343 theorems** and depends on Mathlib and on the two
Nosal–Rocheteau core projects, `NREnvironment` and `NRMoneyInEquilibrium`.

Headline results, in the namespace `NosalRocheteau.AssetPrices`:
* **A Lucas tree as means of payment.** The asset price is unique, equal to the fundamental value
  `κ/r` iff the supply is abundant, otherwise with a liquidity premium increasing in `σ` and
  decreasing in `r` (`LucasTree.existsUnique_marketClears`, `LucasTree.pe_eq_pstar_iff`,
  `LucasTree.liquidityPremium_pos_iff`, `LucasTree.pe_strictMonoOn_sigma`).
* **Monetary policy and asset prices.** A monetary equilibrium exists iff `i < r` and
  `A < (r−i)ℓ(i)/(κ(1+r))` (the book says "if"); then `p = (1+i)κ/(r−i)`, increasing in `i`, and
  the asset return is `γ⁻¹` (`MonetaryPolicy.exists_monetaryEq_iff`, `MonetaryPolicy.hasDerivAt_pm`,
  `MonetaryPolicy.assetReturn_eq_gamma_inv`).
* **Risk and liquidity.** With dividend risk, every monetary equilibrium with `i > 0` has a negative
  covariance between dividends and the marginal value of liquidity and a return above `γ⁻¹`
  (`RiskLiquidity.rho_neg_iff`, `RiskLiquidity.price_1123`, `RiskLiquidity.monetary_eq_return_gt`).
* **The liquidity structure of yields.** Prices and returns by liquidity `ν_k`, the ordering
  `R_K ≥ … ≥ R_1 ≥ γ⁻¹`, the corrected (11.36) (`> 1`, not `> 0`), and the response of the premium to
  `i` with sign iff `1 − i²ν_kν_k' > 0` (`YieldStructure.returns_ordered`,
  `YieldStructure.return_ratio_gt_one`, `YieldStructure.dlogPremium_pos_iff`).
* **Endogenous recognizability.** Under proportional bargaining the surplus is concave (no extra
  curvature assumption needed), the buyer's problem has a unique solution only for `ν < 1`, and
  equilibria with recognisable (`ν = 1`) and unrecognisable (`ν = 0`) assets coexist for
  `ψ ∈ [ψ₀, ψ₁]` (`ProportionalSurplus.S_strictConcaveOn`, `ProportionalSurplus.buyer_not_unique_nu_one`,
  `Recognizability.psi0_lt_psi1`, `Recognizability.multiple_equilibria`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [LucasTree](NRAssetPrices/LucasTree.lean) | 77 | (11.1)–(11.8), pp. 286–291: a Lucas tree as means of payment |
| [MonetaryPolicy](NRAssetPrices/MonetaryPolicy.lean) | 59 | (11.9)–(11.16), pp. 291–295: fiat money and the asset, three cases, `ℓ(i)` |
| [RiskLiquidity](NRAssetPrices/RiskLiquidity.lean) | 54 | (11.17)–(11.25), (11.52)–(11.54), pp. 295–300, 314–315: dividend risk and the covariance |
| [YieldStructure](NRAssetPrices/YieldStructure.lean) | 38 | (11.26)–(11.36), pp. 300–305: several assets with different liquidity |
| [ProportionalSurplus](NRAssetPrices/ProportionalSurplus.lean) | 63 | pp. 306–307, 315–316: concavity under proportional bargaining, the Hessian |
| [Recognizability](NRAssetPrices/Recognizability.lean) | 52 | (11.37)–(11.51), pp. 305–313: endogenous recognizability and multiple equilibria |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
