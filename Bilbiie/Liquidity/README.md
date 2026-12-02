# Liquidity: bond demand and intertemporal MPCs in THANK in Lean

This is the `Bilbiie/Liquidity/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable
New Keynesian Framework* (forthcoming, MIT Press; manuscript), Chapter 5, "Introducing
Liquidity – Analytics of Precautionary Savings and iMPCs" (pp. 2–14). The library contains
**86 theorems** and audits **104 declarations**. Rational expectations are the
`ExpectationSystem` of the Cochrane `KeynesianStickyPrices` project; the iMPCs, which are
responses to a unit impulse with everything else fixed, are perfect-foresight statements about
sequences. The project depends on the Ch 4 project `BLBTHANK` (the stationary `λ` and its flow
balance, `δ`, `v₀`, and the price-level determinacy lemmas `pl_roots`, `pl_determinate`), on
the Ch 3 project `BLBTANK` (`eulerCoef`) and on Cochrane's `KeynesianStickyPrices` (the forward
solution `scalarSol` and `scalar_existsUnique`).

Headline results, in the namespace `Bilbiie.Liquidity`:
* **Bond demand.** The steady-state Euler equation with log utility holds iff `B` is the
  printed closed form (`bd_closed_form`); `B(R) → B̄` as `R → β⁻¹` (`bd_tendsto`); with
  inequality `Γ > 1`, `B̄ > 0` iff condition (1) `(1-s)/λ > 1-β` (`eq_5_1`), equivalently
  `∑ βʲ(1-s) > λ` (`bd_cond1_iff_series`); `B` is strictly increasing and convex on intervals of
  nonnegative demand (`bd_strictMonoOn`, `bd_convexOn`, checked for the Figure 1 parameters,
  `bd_fig1_instance`). The middle display of p. 4 has `Y^S` for `Y`
  (`bd_euler_middle_printed_ne`).
* **Debt dynamics.** The second-order liquidity equation (3) (`eq_5_3`), its roots `x_b` and
  `(βx_b)⁻¹`, and the stability condition as an iff: `0 < x_b < 1` iff (1)
  (`dd_xb_stable_iff`); the forward–backward solution (4) is the unique bounded predetermined
  solution (`dd_unique`, `dd_exists`, `eq_5_4`); the consumption function (5) (`eq_5_5`).
* **Oscillating THANK.** The liquidity demand (with the corrected denominator
  `2(1+β⁻¹)`, `os_liquidity_demand`, `os_printed_false`), the three-term consumption function
  and its iMPCs (`os_consumption_fn`, `os_impc`); the p. 9 calibration is impossible
  (`os_calib_values`, `os_calib_impossible`, `os_calib_pair_impossible`); the iMPCs sum to more
  than one iff `χ < 1` (`os_impc_sum_gt_one_iff`).
* **iMPCs (the proposition).** Formula (6) is correct as printed (`eq_5_6`, `eq_5_6_thank`);
  the iMPCs rise with `χ` before the shock and fall after it (`im_chi_before`, `im_chi_after`),
  but not necessarily at the shock date (`im_chi_at_false`); the printed `χ = 1`, `t = 0` value
  is wrong (`im_chi_one`, `im_chi_one_printed_ne`); TANK iMPCs (`im_tank`).
* **Debt quantity rule.** The aggregate Euler equation with debt, derived (`dr_agg_euler`); the
  printed one is for gross-of-interest debt `β⁻¹b` (`dr_printed_rescaled`, `dr_printed_ne`); the
  second-order price equation (`dr_price_eq`) has a saddle iff condition (1)
  (`dr_saddle_iff`), so the price level is determinate (`dr_determinate`), also with
  countercyclical inequality (`dr_instance`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [BondDemand](BLBLiquidity/BondDemand.lean) | 25 | pp. 2–6: bond flows and budgets, the steady-state Euler equation, the closed-form bond demand, its limit `B̄`, condition (1), monotonicity and convexity |
| [DebtDynamics](BLBLiquidity/DebtDynamics.lean) | 20 | pp. 7–10: eq. (2), the substituted Euler equation, eq. (3), the roots and the stability iff, the forward–backward solution (4), the consumption function (5) |
| [Oscillating](BLBLiquidity/Oscillating.lean) | 13 | pp. 8–9, 12: oscillating THANK, liquidity demand, the consumption function, iMPCs, the impossible calibration, the sum of iMPCs |
| [IMPC](BLBLiquidity/IMPC.lean) | 16 | pp. 10–12: the iMPC formula (6), its monotonicity in `χ`, the `χ = 1` case, TANK iMPCs |
| [DebtRule](BLBLiquidity/DebtRule.lean) | 12 | pp. 13–14: the aggregate Euler equation with debt, the price equation, determinacy under the debt quantity rule |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
