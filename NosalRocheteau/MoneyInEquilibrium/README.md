# Money in equilibrium (Nosal and Rocheteau) in Lean

This is the `NosalRocheteau/MoneyInEquilibrium/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*
(MIT Press, 2011), Chapter 4, "Money in Equilibrium" (pp. 61–97, with the appendix), together
with the shared money core that the later Nosal–Rocheteau projects import: the trading-protocol
interface, money demand, the steady state, the bargaining protocols with a liquidity constraint
and the portfolio lemma of Chapters 6, 10 and 11. The library contains **586 theorems** and
depends on Mathlib and on `NREnvironment`, the Chapter 1 core (`../Environment`: preferences
`DMPrefs`, `q*`, `c⁻¹`, the strict concavity of `u∘c⁻¹`, CM linearity, unconstrained bargaining).

A trading protocol is a structure `TradingProtocol` (`q d : ℝ → ℝ` of the buyer's real balances
`z ≥ 0`, with the liquidity constraint `d(z) ≤ z` (4.7) and both participation constraints
`c(q) ≤ d ≤ u(q)`), with buyer surplus `S_b(z) = u(q(z)) − d(z)`; take-it-or-leave-it,
generalised Nash and proportional bargaining are instances. The money-demand problem
`max_z {−iz + σS(z)}` is solved once for any surplus with the `DemandShape` (`S(0) = 0`, strictly
concave on `[0, z̄]`, constant beyond, Inada) and `DemandSmooth` structures; the portfolio lemma
works with the weaker `SurplusShape` (no Inada condition), which also covers proportional
bargaining. Second derivatives, used only in the appendix and for Nash bargaining, are the
separate mixin `C2Prefs`. The feasibility bound of p. 69 takes the value-function recursions as
hypotheses, and Shi's large household is defined, as in the book, by its first-order conditions.

Headline results, in the namespace `NosalRocheteau.MoneyInEquilibrium`:
* **Take-it-or-leave-it and money demand.** The buyer's offer is `q = min(q*, c⁻¹(φm))`,
  `φd = c(q)`, uniquely (`TakeItOrLeaveIt.offer_unique`); his surplus is strictly concave
  (`TakeItOrLeaveIt.tS_demandShape`). The money-demand problem has no solution if `i < 0`, the
  half-line `z ≥ z̄` if `i = 0`, and a unique solution if `i > 0`, strictly decreasing in `i`
  (`MoneyDemand.existsUnique_isMaxOn`, `MoneyDemand.zD_strictAntiOn`); with take-it-or-leave-it
  offers `u'(q)/c'(q) = 1 + i/σ` (`MoneyDemand.eq_qD_iff`).
* **Equilibrium is the difference equation (4.16).** The money market clears iff
  `φ_t = Γ(φ_{t+1})` (`Equilibrium.marketClears_iff`), and bounded value functions give the
  feasibility bound (`Equilibrium.feasibility_bound`).
* **The steady state.** `q^ss` solving `u'/c' = 1 + r/σ` exists, is unique, lies in `(0, q*)`,
  rises with `σ`, falls with `r`, tends to `q*` as `r → 0`, and money is neutral
  (`SteadyState.existsUnique_qss`, `SteadyState.qss_mem`, `SteadyState.tendsto_qss`,
  `SteadyState.phiss_neutral`); the steady states are exactly `0` and `φ^ss`
  (`SteadyState.isSteady_iff`). The phase line tends to `0` at `0` and crosses the 45° line from
  below (`PhaseLine.tendsto_Gamma_zero`, `PhaseLine.slope_phiss_lt_one`).
* **Nonstationary equilibria.** In example (4.19) there is a continuum of equilibria converging
  to autarky and the steady state is the unique non-vanishing one (`Example419.tendsto_zero`,
  `Example419.existsUnique_nonvanishing`); **the printed `a < 1` must be `0 < a < 1`**
  (`PhaseLine.eq419_lt_self_of_nonpos`). In example (4.20) the phase line bends backward, local
  stability is governed by `|Γ'(φ^ss)|`, a closed-form 2-cycle exists, and **the printed
  `φ_H ≈ 0.95` is `0.94`** (`Example420.slope_neg_iff`, `LocalStability.exists_path_tendsto`,
  `Cycles.eq420_twoCycle`, `Cycles.fig47_phiH_ne`). **Sunspot equilibria persist near a 2-cycle
  under a regularity condition the book omits, and not without it**
  (`Sunspots.sunspot_persistence`, `Sunspots.persistence_fails_without_regularity`).
* **Bargaining with a liquidity constraint.** The Pareto frontier (4.25)
  (`BargainingSet.frontier_eq_425`); the Nash solution `φm = z_θ(q)` with `Θ(q*) = θ`, `Θ' < 0`
  for `θ ∈ (0, 1)` (`NashLiquidity.nash_isMaxOn`, `NashLiquidity.Theta_strictAntiOn`);
  **with `θ < 1`, `q < q*` even as `r → 0`**, and the Nash surplus is nonmonotonic
  (`NashDemand.nash_bounded_away`, `NashDemand.nashSb_not_monotone`). Proportional bargaining
  has a monotone surplus, money is valued iff `θ/(1 − θ) > r/σ`, and `q → q*` as `r → 0`
  (`Proportional.propSb_strictMonoOn`, `Proportional.prop_isMaxOn_demand_zero_iff`,
  `Proportional.tendsto_qProp`).
* **Other mechanisms give the take-it-or-leave-it quantity.** The Walrasian equilibrium is unique
  with `q = q^ss` and `φ^ss ≤ φ_W`, with equality iff `c` is linear on `[0, q^ss]`
  (`Walrasian.isWalrasEq_iff`, `Walrasian.phiW_eq_phiss_iff`); competitive posting gives `q^ss` in
  every case, with `U = 0`, `Ū^b` or an interval as `N > 1`, `< 1`, `= 1`
  (`CompetitivePosting.IsPostingEq.of_one_lt`, `CompetitivePosting.IsPostingEq.of_lt_one`,
  `CompetitivePosting.setOf_U_eq_one`); so does Shi's large household (`LargeHousehold.isShiEq_iff`).
* **The portfolio lemma.** A portfolio is optimal iff it holds only assets with the best
  cost/liquidity ratio and its liquid wealth solves the reduced problem `−ρΩ + σS(Ω)`; an optimum
  exists iff every cost is nonnegative (`PortfolioLemma.isOptimal_iff`,
  `PortfolioLemma.exists_isOptimal_iff`). Corollaries: money and capital coexist only if `R = 1`,
  Kareken–Wallace indeterminacy, the rate-of-return dominance of bonds, asset prices (11.33) and
  the corrected (11.36) (`PortfolioCorollaries.moneyCapital_coexist`,
  `PortfolioCorollaries.exchangeRate_indeterminate`, `PortfolioCorollaries.illiquidBond_rate`,
  `PortfolioCorollaries.assetReturn_ratio_gt_one`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Protocol](NRMoneyInEquilibrium/Protocol.lean) | 14 | (4.5)–(4.7), pp. 63–66: `TradingProtocol`, buyer surplus, satiation, `DemandShape`, `DemandSmooth` |
| [TakeItOrLeaveIt](NRMoneyInEquilibrium/TakeItOrLeaveIt.lean) | 30 | (4.5)–(4.12), pp. 63–67: the buyer's offer, its surplus as a `DemandShape` |
| [MoneyDemand](NRMoneyInEquilibrium/MoneyDemand.lean) | 41 | (4.13)–(4.14), pp. 66–68: the generic money-demand problem, `z(i)`, `q(i)`, comparative statics |
| [Equilibrium](NRMoneyInEquilibrium/Equilibrium.lean) | 24 | (4.1)–(4.16), pp. 63–69: CM choices, aggregate demand, the difference equation, the feasibility bound |
| [SteadyState](NRMoneyInEquilibrium/SteadyState.lean) | 17 | (4.17)–(4.18), pp. 69–71: `q^ss`, `φ^ss`, comparative statics, neutrality |
| [PhaseLine](NRMoneyInEquilibrium/PhaseLine.lean) | 28 | pp. 71–72 and appendix pp. 93–94: the difference-equation toolkit, the `C2Prefs` mixin, the slope at `φ^ss`, the printed (4.19) |
| [Example419](NRMoneyInEquilibrium/Example419.lean) | 24 | (4.19), pp. 71–72: paths to autarky, the unique non-vanishing equilibrium |
| [Example420](NRMoneyInEquilibrium/Example420.lean) | 30 | (4.20)–(4.22), pp. 72–73: the backward-bending phase line, Fig. 4.7 |
| [LocalStability](NRMoneyInEquilibrium/LocalStability.lean) | 14 | p. 73: local stability of a backward map, the linearised solution |
| [Cycles](NRMoneyInEquilibrium/Cycles.lean) | 13 | p. 74: 2-cycles of (4.20), Fig. 4.7 numbers |
| [Sunspots](NRMoneyInEquilibrium/Sunspots.lean) | 15 | (4.23)–(4.24), pp. 74–76: sunspot equilibria and their persistence |
| [BargainingSet](NRMoneyInEquilibrium/BargainingSet.lean) | 17 | (4.25), pp. 77–79: the bargaining set and its Pareto frontier |
| [PortfolioSurplus](NRMoneyInEquilibrium/PortfolioSurplus.lean) | 26 | Ch 4, 6, 10, 11: `SurplusShape` and the reduced liquidity problem |
| [Proportional](NRMoneyInEquilibrium/Proportional.lean) | 67 | (4.34)–(4.43), pp. 82–84: proportional bargaining and its money demand |
| [NashLiquidity](NRMoneyInEquilibrium/NashLiquidity.lean) | 53 | (4.26)–(4.28), (4.33), pp. 79–82: generalised Nash with `d ≤ m`, `z_θ`, `Θ` |
| [NashDemand](NRMoneyInEquilibrium/NashDemand.lean) | 26 | (4.29)–(4.32), pp. 81–82: money demand under Nash, `q < q*` as `r → 0`, nonmonotonicity |
| [Walrasian](NRMoneyInEquilibrium/Walrasian.lean) | 17 | (4.44)–(4.48), pp. 84–86: price taking, `φ_W` versus `φ^ss` |
| [CompetitivePosting](NRMoneyInEquilibrium/CompetitivePosting.lean) | 35 | (4.49)–(4.53), pp. 86–91: competitive posting, `Ū^b`, the four cases, equilibrium |
| [LargeHousehold](NRMoneyInEquilibrium/LargeHousehold.lean) | 9 | appendix (4.54)–(4.60), pp. 94–97: Shi's large household |
| [PortfolioLemma](NRMoneyInEquilibrium/PortfolioLemma.lean) | 30 | Ch 10 (10.4)–(10.7): the portfolio lemma |
| [PortfolioCorollaries](NRMoneyInEquilibrium/PortfolioCorollaries.lean) | 26 | Ch 6 §6.2, Ch 10 §10.1–10.3, Ch 11 §11.4: corollaries of the portfolio lemma |
| [PortfolioExamples](NRMoneyInEquilibrium/PortfolioExamples.lean) | 17 | the take-it-or-leave-it surplus of liquid wealth, instances of every corollary |
| [PortfolioLink](NRMoneyInEquilibrium/PortfolioLink.lean) | 13 | links `DemandShape` and `SurplusShape`, money demand and the reduced problem |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
