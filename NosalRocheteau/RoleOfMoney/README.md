# The role of money (Nosal and Rocheteau) in Lean

This is the `NosalRocheteau/RoleOfMoney/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*
(MIT Press, 2011), Chapter 3, "The Role of Money" (pp. 47–60). The library contains
**99 theorems** and depends on Mathlib, on the two Nosal–Rocheteau core projects `NREnvironment`
(`../Environment`) and `NRMoneyInEquilibrium` (`../MoneyInEquilibrium`), and on `NRPureCredit`
(`../PureCredit`, Chapter 2) for the comparison with public record keeping.

Headline results, in the namespace `NosalRocheteau.RoleOfMoney`:
* **Money is essential.** With one indivisible unit per buyer and transfers in ℤ, the
  incentive-feasible set is `A^M = {c(q) ≤ y ≤ σu(q)/(r+σ)}`, which strictly contains autarky and
  an allocation strictly better for both sides, while without money only `(0,0)` is feasible
  (`Mechanism.mem_AM_iff`, `Mechanism.money_essential`, `Mechanism.noMoneySet_eq`).
* **Money is memory.** `A^M` equals Chapter 2's `A^PR`, and the constraint systems coincide
  (`MoneyIsMemory.AM_eq_APR`, `MoneyIsMemory.constraints_identical`).
* **Decentralisation.** On integer holdings the centralised-market value is linear and the
  choice of holdings independent of wealth (`Decentralised.W_linear_nat`,
  `Decentralised.cmArgmax_indep_nat`); the buyer's take-it-or-leave-it offer reduces to (3.16)–(3.18)
  with `d ≥ 0` when `φ > 0` (`Decentralised.isOffer_iff`, `Decentralised.d_nonneg`); sellers hold
  no money and buyers spend all they bring (`Decentralised.seller_isMaxOn_iff`,
  `Decentralised.spend_all`); the objective is strictly concave and its integer maximisers lie in
  `{⌊m*⌋, ⌊m*⌋+1}` (`Decentralised.G_strictConcaveOn`, `Decentralised.nat_maximiser_mem_floor`).
* **Equilibrium.** A stationary equilibrium (choice over all of ℕ) is equivalent to the book's two
  inequalities (3.27)–(3.28), by concavity (`Equilibrium.isStationaryEq_iff`); `φ = 0` is always one;
  `q*` is an equilibrium iff (3.29) iff `q* ∈ A^M` (`Equilibrium.qstar_eq_iff_mem_AM`); otherwise
  `φ = c(q̂)` decentralises the largest incentive-feasible quantity and no equilibrium trades more
  (`Equilibrium.best_IF_decentralised`, `Equilibrium.eq_quantity_le_qhat`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Mechanism](NRRoleOfMoney/Mechanism.lean) | 25 | (3.1)–(3.8), pp. 48–52: the mechanism with indivisible money, `A^M`, essentiality |
| [Decentralised](NRRoleOfMoney/Decentralised.lean) | 52 | (3.9)–(3.26), pp. 52–57: CM linearity on ℕ, bargaining, DM values, portfolio choices |
| [Equilibrium](NRRoleOfMoney/Equilibrium.lean) | 15 | (3.27)–(3.29), pp. 57–59: stationary monetary equilibria and efficiency |
| [MoneyIsMemory](NRRoleOfMoney/MoneyIsMemory.lean) | 7 | pp. 51–52: `A^M = A^PR` and the equivalence of the constraints |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
