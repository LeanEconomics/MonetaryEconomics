# Money, negotiable debt and settlement (Nosal and Rocheteau) in Lean

This is the `NosalRocheteau/Settlement/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*
(MIT Press, 2011), Chapter 9, "Money, Negotiable Debt, and Settlement" (pp. 229–250, with the
appendix). The library contains **136 theorems** and depends on Mathlib and on the Nosal–Rocheteau
core project `NREnvironment` (its lakefile also lists `NRMoneyInEquilibrium`, which is not used:
buyers live one period and spend all their money).

Headline results, in the namespace `NosalRocheteau.Settlement`:
* **Frictionless settlement.** The efficient allocation is an equilibrium; it is the unique one for
  `u = 2√q, c = q` (the appendix closed form) and, more generally, for `c = q` with
  `u' = q^(−η)`, `η ≠ 2`; at `η = 2` there is a continuum (`Frictionless.efficient_isEqm`,
  `Frictionless.sqrtLinear_eqm_iff_efficient`, `Frictionless.crra_frictionlessUnique`,
  `Frictionless.crra_two_eqm_infinite`).
* **Settlement frictions.** The resale price of IOUs satisfies `ρ ≤ 1`, and `ρ = 1` iff `α ≥ δ`;
  with `ρ < 1`, `q^b < q* < q^m` in every equilibrium, while hoarding `Δ > 0` needs the uniqueness
  hypothesis the book leaves implicit (`Frictions.rho_eq_one_iff`, `Frictions.qb_lt_qstar_lt_qm`,
  `Frictions.delta_pos_of_rho_lt_one`, `Frictions.delta_pos_needs_uniqueness`). **New:** for
  `u = 2√q, c = q` and `α < δ` there is exactly one equilibrium, with `ρ < 1`
  (`Frictions.sqrtLinear_existsUnique_of_lt`).
* **Default.** The actuarial price `ρ*` by Bayes' rule; the change of variables
  `(ϱb, ρ/ρ*, ϖ/ϱ)` is a bijection between the equilibria with and without default, so the real
  allocation does not depend on `ϱ` and there is no shortage iff `α ≥ δ`
  (`Default.rhoStar_eq_cond`, `Default.invariance_bijOn`, `Default.allocation_indep`,
  `Default.noShortage_iff`).
* **Monetary policy.** Intraday purchases `(δ−α)M ≤ c_b ≤ δ(1−α)M` restore `ρ = 1` and efficiency
  without changing the money stock; below the window the allocation is inefficient and above it
  there is no equilibrium (`Policy.policyEqm_iff_of_window`, `Policy.policy_endStock`,
  `Policy.policy_inefficient_of_lt`, `Policy.policy_no_eqm_above`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Frictionless](NRSettlement/Frictionless.lean) | 46 | (9.1)–(9.12), (9.31)–(9.38), pp. 229–237, 248–249: frictionless settlement and uniqueness |
| [Frictions](NRSettlement/Frictions.lean) | 48 | (9.13)–(9.20), pp. 237–242: the resale market, liquidity shortages, existence of `ρ < 1` |
| [Default](NRSettlement/Default.lean) | 27 | (9.21)–(9.30), pp. 242–246, 249–250: default and the invariance theorem |
| [Policy](NRSettlement/Policy.lean) | 15 | pp. 246–247: the central bank's intraday window |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
