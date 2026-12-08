# Competing media of exchange (Nosal and Rocheteau) in Lean

This is the `NosalRocheteau/CompetingMedia/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*
(MIT Press, 2011), Chapter 10, "Competing Media of Exchange" (pp. 251–284). The library contains
**242 theorems** and depends on Mathlib and on the two Nosal–Rocheteau core projects,
`NREnvironment` and `NRMoneyInEquilibrium`, whose portfolio lemma and corollaries it applies.

Headline results, in the namespace `NosalRocheteau.CompetingMedia`:
* **Money and capital.** With linear storage, money and capital coexist only at `R = 1`, a solution
  exists iff `βR ≤ 1`, and capital-only trade solves (10.7) (`LinearStorage.coexist_R_eq_one`,
  `LinearStorage.exists_isOptimal_iff`, `LinearStorage.capital_only_107`). With concave storage
  the nonmonetary capital stock `k^n ≥ k*` is unique, a monetary equilibrium exists iff
  `k^n > k^m`, capital rises with inflation (Tobin) and the Friedman rule gives `(q*, k*)`
  (`ConcaveStorage.existsUnique_kn`, `ConcaveStorage.iff_1012_kn`, `ConcaveStorage.km_strictMonoOn`,
  `ConcaveStorage.friedman_isMaxOn`).
* **Two currencies.** Under take-it-or-leave-it offers the exchange rate is indeterminate; the
  two-stage mechanism is pairwise Pareto efficient, makes foreign money worthless to buyers and
  pins the exchange rate (10.29)–(10.30), with its signs (`DualCurrency.indeterminate`,
  `DualCurrency.stage2_pareto`, `DualCurrency.foreign_not_held`, `DualCurrency.exchangeRate_1030`).
* **Money and bonds.** Perfectly liquid bonds pay no interest and open-market operations are
  irrelevant; illiquid bonds pay `r(1−g)/(1+gr)` (`Bonds.IsBondEq.bondRate_eq_zero`,
  `Bonds.omo_irrelevant`, `Bonds.isBondEq_iff`).
* **Counterfeitable bonds.** Three regimes, characterised exactly, with `ω/φ` a continuous,
  antitone function of `B/(M+B)` (Fig. 10.5); the claim "`d_b = 0` only if `ω = φ`" fails at
  `κ = 0` (`CounterfeitBonds.existsUnique_isCfEq`, `CounterfeitBonds.relPrice_antitone`,
  `CounterfeitBonds.printed_db_zero_false`).
* **Pairwise trade.** The two-step mechanism reproduces the illiquid-bond economy without trading
  restrictions (`PairwiseTrade.isPairwiseEq_iff_isBondEq`, `PairwiseTrade.IsStep2Opt.pareto`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [LinearStorage](NRCompetingMedia/LinearStorage.lean) | 37 | (10.1)–(10.7), pp. 252–257: money and capital with linear storage |
| [ConcaveStorage](NRCompetingMedia/ConcaveStorage.lean) | 61 | (10.8)–(10.17), pp. 257–262: concave storage, the Tobin effect, the Friedman rule |
| [DualCurrency](NRCompetingMedia/DualCurrency.lean) | 38 | (10.18)–(10.30), pp. 263–270: indeterminacy and the two-stage mechanism |
| [Bonds](NRCompetingMedia/Bonds.lean) | 35 | (10.31)–(10.41), pp. 270–274: liquid and illiquid nominal bonds |
| [CounterfeitBonds](NRCompetingMedia/CounterfeitBonds.lean) | 42 | (10.42)–(10.59), pp. 274–280: counterfeitable bonds, three regimes |
| [PairwiseTrade](NRCompetingMedia/PairwiseTrade.lean) | 29 | (10.60)–(10.71), pp. 280–282: the two-step mechanism |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
