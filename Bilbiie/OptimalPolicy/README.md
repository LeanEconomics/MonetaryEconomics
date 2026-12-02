# Optimal monetary and fiscal policy with inequality in Lean

This is the `Bilbiie/OptimalPolicy/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable
New Keynesian Framework* (forthcoming, MIT Press; manuscript), Chapter 8, "Optimal Monetary and
Fiscal Policy with Inequality: Stabilization and Redistribution" (pp. 2–25). The library
contains **103 theorems** and audits **142 declarations**. Rational expectations are the
`ExpectationSystem` of Galí's `DiscretionCommitment` project, so every process-level result holds
under perfect foresight and under uncertainty; it is repackaged (`toCochrane`) to apply the Ch 3
and Ch 4 results. The project depends on the Ch 3 project `BLBTANK` (`chi`, `zeta`, the aggregate
Euler equation, the fiscal Euler-IS), the Ch 4 project `BLBTHANK` (the THANK Euler equation and
`δ`) and Galí's `DiscretionCommitment` (the discretionary period problem, its unique bounded
equilibrium, commitment and price-level targeting). The loss functions are taken as stated: their
derivations are in appendices that are not available.

Headline results, in the namespace `Bilbiie.OptimalPolicy`:
* **One discretionary LQ framework.** Minimising `π² + A x² + B(g x + h)²` under discretion is
  Galí's problem with weight `A + Bg²`, a shifted gap and a composite cost-push shock
  (`dlq_iff_gali`), with a unique bounded equilibrium for AR(1) shocks (`dlq_iff_msv`); it serves
  the THANK, exogenous-transfer and exogenous-spending cases, and its period lemma
  (`dlq_period_iff`) the exogenous-rate case.
* **Ramsey.** Zero steady-state inflation (`rm_ss_zero_inflation`, with an instance
  `rm_ss_example`); the profit formula and the bracket and sign of the fourth Ramsey constraint
  corrected (`rm_profits_printed_false`, `rm_xi4_bracket_false`, `rm_xi4_sign`).
* **THANK.** Divine coincidence (`thank_divine_coincidence`); the output weight rises iff `χ ≠ 1`
  and depends only on `(χ-1)²` (`thank_weight_gt_iff`, `thank_weight_symm`); the targeting rule
  (`thank_targeting_rule`); more inflation, less output volatility than RANK
  (`thank_more_inflation_less_output`); commitment is price-level targeting
  (`thank_commitment_plt`); risk irrelevance (`thank_risk_implementation`).
* **Liquidity.** `Γ = 1 + i/(1-s)` and the liquidity motive vanishing at the Friedman rule
  (`lq_gamma_eq`, `lq_linear_coef_eq_zero_iff`); the units of the Bilbiie–Ragot numbers are
  inconsistent (`lq_units_inconsistent`).
* **Transfers.** `c^H = χc + zf` with the missing labour term restored (`tr_cH`), the AD
  equivalence as an iff (`tr_ad_equivalence`), perfect-insurance inflation (`tr_pi_star_star`);
  the optimal discretionary policy with exogenous transfers in closed form (`ex_solution`), with
  the inequality coefficient corrected (`ex_gamma`, `ex_gamma_printed_false`).
* **Exogenous rate and separation.** The first-order condition `κπ + α_y c - (α_γ/λ)γ = 0`
  (`er_iff_foc`), the closed form and the fiscal reaction function (`er_block_iff`,
  `er_fiscal_reaction`); the separation principle: perfect insurance plus the RANK targeting rule
  and instrument rule (`sep_iff_foc`, `sep_solution`, `sep_rate`).
* **Government spending.** No AD equivalence iff `χ = α/λ` (`gs_no_equivalence`); exogenous
  spending as a cost-pull shock, with the printed inflation formula corrected
  (`gs_exog_solution`, `gs_exog_pi_printed_false`); optimal spending countercyclical for
  `α < λ` and `χ > 1`, not the printed `χ < 1` (`gs_countercyclical`,
  `gs_printed_chi_lt_one_false`).

The sections on optimal forward-guidance duration in a liquidity trap and on quantitative easing,
listed in the table of contents, are not in the manuscript. See
[docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Ramsey](BLBOptimalPolicy/Ramsey.lean) | 9 | pp. 2–4: the Ramsey constraints, profits, the corrected fourth constraint, zero steady-state inflation |
| [Liquidity](BLBOptimalPolicy/Liquidity.lean) | 10 | pp. 6–9: `Γ`, the Friedman rule, the liquidity-insurance coefficient, the H budget, the units of the numbers |
| [DiscretionLQ](BLBOptimalPolicy/DiscretionLQ.lean) | 9 | the generic discretionary problem with an inequality term, reduced to Galí's; existence and uniqueness |
| [THANKPolicy](BLBOptimalPolicy/THANKPolicy.lean) | 16 | pp. 4–6: the welfare criterion, (2), divine coincidence, the targeting rule, volatility, commitment, risk irrelevance |
| [Transfers](BLBOptimalPolicy/Transfers.lean) | 15 | pp. 9–15: `c^H`, `c^S`, `γ`, the aggregate Euler equation, the AD equivalence, flexible prices, perfect insurance, the loss |
| [ExogTransfers](BLBOptimalPolicy/ExogTransfers.lean) | 7 | pp. 15–16: `Φ`, the closed-form discretionary solution, inequality, signs |
| [ExogRate](BLBOptimalPolicy/ExogRate.lean) | 7 | pp. 16–17: the problem with an exogenous rate, `Ψ`, the closed form, the fiscal reaction function |
| [Separation](BLBOptimalPolicy/Separation.lean) | 9 | pp. 17–19: the separation principle, the RANK solution, optimal transfers, the instrument rule |
| [GovSpending](BLBOptimalPolicy/GovSpending.lean) | 21 | pp. 19–23: incidence, `c*`, `c^H`, the Euler equation, equivalence, exogenous and endogenous spending |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
