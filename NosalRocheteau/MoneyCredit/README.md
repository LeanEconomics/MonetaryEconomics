# Money and credit (Nosal and Rocheteau) in Lean

This is the `NosalRocheteau/MoneyCredit/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*
(MIT Press, 2011), Chapter 8, "Money and Credit" (pp. 195–228, with the appendix). The library
contains **288 theorems** and depends on Mathlib, on the two Nosal–Rocheteau core projects
`NREnvironment` and `NRMoneyInEquilibrium`, on `NRPureCredit` (Chapter 2, for the reputation
set `A^R`) and on `NRPropertiesOfMoney` (Chapter 5, for the shock distribution and `q*_ε`).

Headline results, in the namespace `NosalRocheteau.MoneyCredit`:
* **The dichotomy.** With record keeping in one subperiod and anonymity in the other, credit
  trades `q₁*` at every inflation rate while the money quantity solves `u'/c' = 1 + i/σ₂`,
  strictly decreasing in `i` and tending to `q₂*` (`Dichotomy.dm1_isMaxOn`, `Dichotomy.q1_indep`,
  `Dichotomy.q2_strictAntiOn`, `Dichotomy.tendsto_q2`).
* **Costly record keeping.** A unique threshold `ε_c(z)`: money for small trades, credit for large
  ones; `ε_c` increases with real balances, so credit use rises with inflation
  (`RecordKeeping.existsUnique_epsC`, `RecordKeeping.deriv_epsC_pos`, `RecordKeeping.credit_rises_with_i`).
  The threshold may lie above the support, and the first-order condition (8.19) needs `F` atomless
  at `ε_c` (`RecordKeeping.money_only_of_le`, `RecordKeeping.kink_counterexample`); **the strict
  decrease of money demand on p. 207 fails when demand can be zero**
  (`RecordKeeping.zero_demand_counterexample`).
* **Strategic complementarities.** Sellers' and buyers' reaction functions give a unique monetary,
  exactly three, or a unique credit equilibrium (a genuine count), with the boundary cases the book
  omits (infinitely many at `ζ = σ(1−θ)S*`); the credit equilibrium can be welfare-inferior as
  `i → 0` (`Complementarities.equilibria_ncard_three`, `Complementarities.equilibria_infinite_of_eq_bound`,
  `Complementarities.eventually_inferior_credit`).
* **Reallocation of liquidity.** A loan market is always active, `i_ℓ = r` and `u'/c' = 1 + r`,
  raising output (`LoanMarket.isLoanEq_iff`, `LoanMarket.qloan_gt_qnoloan`, `LoanMarket.fisher_identity`).
* **Partnerships.** The incentive constraint (8.56) ⇔ (8.57); with no short-term matches it is
  exactly Chapter 2's `(q*, c(q*)) ∈ A^R`; more short-term matches tighten it and inflation relaxes
  it (`Partnerships.BuyerSystem.eq_856_iff_857`, `Partnerships.BuyerSystem.ic_iff_mem_AR`,
  `Partnerships.rhs857_strictAntiOn_sigmaS`, `Partnerships.rhs857_strictMonoOn_i`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Dichotomy](NRMoneyCredit/Dichotomy.lean) | 28 | (8.1)–(8.14), pp. 197–202: money and credit in separate subperiods |
| [RecordKeeping](NRMoneyCredit/RecordKeeping.lean) | 94 | (8.15)–(8.21), pp. 202–208: the threshold `ε_c`, money demand under `F`, the Leibniz FOC |
| [Complementarities](NRMoneyCredit/Complementarities.lean) | 86 | (8.22)–(8.31), pp. 207–214: reaction functions, the equilibrium classification, welfare |
| [LoanMarket](NRMoneyCredit/LoanMarket.lean) | 40 | (8.32)–(8.40), pp. 214–219: the loan market, `i_ℓ = r`, the Fisher effect |
| [Partnerships](NRMoneyCredit/Partnerships.lean) | 40 | (8.41)–(8.60), pp. 219–228: short- and long-term partnerships, (8.57) and `A^R` |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
