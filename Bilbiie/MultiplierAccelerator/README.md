# MultiplierAccelerator: illiquid capital and the multiplier of the multiplier in Lean

This is the `Bilbiie/MultiplierAccelerator/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable
New Keynesian Framework* (forthcoming, MIT Press; manuscript), Chapter 6, "Illiquidity, Unequal
Saving, and Physical Capital Investment: Multiplier-Accelerator Redux" (pp. 2–16). The library
contains **64 theorems** and audits **74 declarations**. Rational expectations are the
`ExpectationSystem` of the Cochrane `KeynesianStickyPrices` project, so every process-level
result holds under perfect foresight and under uncertainty. The project depends on the Ch 4
project `BLBTHANK` (the THANK aggregate Euler equation, determinacy, the stationary share, and
through it the Ch 2 forward-guidance iteration) and on the Ch 3 project `BLBTANK` (`eulerCoef`).
The model with capital is the TANK/THANK model with effective cyclicality `χa`,
`a = (1-I_Y)/(1-ηI_Y)`.

Headline results, in the namespace `Bilbiie.MultiplierAccelerator`:
* **The multiplier-accelerator.** `c = (1-ηI_Y)/(1-I_Y) y` (`sm_cons_share`), `c^H = χa c`
  (`sm_htm_eq`), the aggregate Euler equation `c = E c' - (1-λ)/(1-λχa) r` (`sm_agg_euler_iff`,
  `sm_agg_euler_K`); capital inequality amplifies iff `η > 1` (`sm_one_lt_multK_iff`), under the
  positivity conditions `1 - ηI_Y > 0`, `1 - λa > 0` that the book leaves implicit and which
  cannot be dropped (`sm_multK_needs_investment_pos`, `sm_multK_needs_denominator`); the rounds of
  the cross (`sm_cross_series`).
* **The multiplier of the multiplier.** The joint multiplier exceeds the product of the K and Y
  multipliers iff `(χ-1)(a-1) > 0`, iff `(χ-1)(η-1) > 0` (`cp_complementarity_iff`,
  `cp_complementarity_iff_eta`); the book's `η > 1`, `χ > 1` is sufficient (`cp_book_sufficient`).
* **Testable predictions.** Income and consumption inequality in closed form (`iq_income_ineq`,
  `iq_cons_ineq`) and their cyclicality (`iq_income_counter_iff`, `iq_cons_counter_iff`);
  "consumption inequality is more countercyclical if `η > 1`" is false
  (`iq_more_counter_printed_false`), needs `χ ≥ 1` (`iq_more_counter_of`,
  `iq_more_counter_univ_iff`), exact condition `iq_more_counter_iff`.
* **THANK with capital.** `c = ΘE c' - Ωr` (`tk_agg_euler_iff`), compounding iff
  `η > 1 + (1-χ)(1-I_Y)/I_Y` (`tk_compounding_iff`), forward guidance `ΘᵀΩ`
  (`tk_fg_response`) increasing in the horizon iff `Θ > 1`, printed `Ω > 1`
  (`tk_fg_strictMono_iff`, `tk_omega_iff_theta`), determinacy iff
  `φ_π > 1 + (Θ-1)/(κΩ)` (`tk_determinate_iff`, `tk_taylor_principle_K`,
  `tk_determinacy_two_branch`).
* **Redistribution.** Incomes are equal for all profits and capital income iff
  `τ^D = τ^K = λ` (`qt_perfect_redistribution_iff`); the printed transfer budget misses `D_t`
  (`qt_printed_budget_false`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [SimpleModel](BLBMultiplierAccelerator/SimpleModel.lean) | 19 | pp. 4–7: `accel`, `ysShare`, the three multipliers, steady-state shares, goods-market clearing from the budgets, proportional incomes, the aggregate Euler equations, amplification iff `η > 1`, the Keynesian cross |
| [Complementarity](BLBMultiplierAccelerator/Complementarity.lean) | 6 | pp. 6–8: the gap formula, complementarity iff `(χ-1)(η-1) > 0`, the book's sufficient case, the neutral cases |
| [Inequality](BLBMultiplierAccelerator/Inequality.lean) | 11 | p. 8: income and consumption inequality, their cyclicality, the corrected comparison and its counterexample |
| [ThankCapital](BLBMultiplierAccelerator/ThankCapital.lean) | 21 | pp. 9–11: `Θ`, `Ω`, the aggregate Euler equation, compounding, forward guidance, `Ω > 1` versus `Θ > 1`, determinacy and the Taylor threshold |
| [Quantitative](BLBMultiplierAccelerator/Quantitative.lean) | 7 | pp. 11–15: the stationary share, perfect redistribution, the printed budget, the text's arithmetic on the tables |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
