# THANK: the tractable heterogeneous-agent New Keynesian model in Lean

This is the `Bilbiie/THANK/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable
New Keynesian Framework* (forthcoming, MIT Press; manuscript), Chapter 4, "Risk and
Precautionary Saving: THANK, A Tractable Heterogeneous-Agent New Keynesian Model" (pp. 2–30).
The library contains **118 theorems** and audits **127 declarations**. Rational expectations are
the `ExpectationSystem` of the Cochrane `KeynesianStickyPrices` project, so every process-level
result holds under perfect foresight and under uncertainty. The project depends on the Ch 3
project `BLBTANK` (its shared core: `saverCoef`, `eulerCoef`, the NK-cross objects), on the Ch 2
project `BLBRANKCross` (forward-guidance iteration and response) and on Cochrane's
`KeynesianStickyPrices` (scalar determinacy, forward uniqueness).

Headline results, in the namespace `Bilbiie.THANK`:
* **Two-state structure.** `λ = (1-s)/(2-s-h)` is the unique stationary distribution
  (`mk_stationary_unique`, `mk_vecMul`); the rescaled saver bond flow is
  `B^S = sZ^S + (1-s)Z^H`, not the printed `… (1-s)λZ^H` (`mk_bond_rescale_S`,
  `mk_bond_printed_false`); i.i.d. risk means `s = 1-λ` (`mk_iid`).
* **Family head.** The Kuhn–Tucker conditions of the S and H saving choices (`fh_kt_saver`,
  `fh_kt_htm`); the printed H slackness with `U'(C^S)` fails (`fh_printed_htm_false`).
* **Inequality and risk.** `var = s(1-s)(ln Γ)²` (`rk_var_log`), its derivative
  (`rk_hasDerivAt`, `rk_bracket`) and the two misprints in the printed formula
  (`rk_printed_ineq_false`, `rk_printed_risk_false`); the log-linear self-insurance Euler
  equation (`rk_euler_loglin_iff`).
* **The aggregate Euler equation.** `c = δE c' - σ(1-λ)/(1-λχ) r` with
  `δ = 1 + (χ-1)(1-s)/(1-λχ)` (`ae_agg_euler_iff`); compounding iff `χ > 1`
  (`ae_one_lt_delta_iff`); oscillating THANK `δ = χ/(2-χ)` (`ae_oscillating_euler`); Table 1 is
  TANK at persistence `δp` (`ae_table1_Omega`, `ae_table1_omega`, `ae_table1_Omega_gt_iff`).
* **Cyclical risk.** `δ̃ = δ + (Γ^{1/σ}-1)(δ-1)s̃` (`cr_deltaTilde_eq`), `sign η = sign s_Y`
  (`cr_eta_pos_iff`), the wedge decompositions (1) and (2) (`eq_4_1`, `eq_4_2`).
* **Determinacy.** Determinate iff `|δ + κa| < |1 + φκa|` (`dt_determinate_iff`), the HANK
  Taylor principle `φ > 1 + (δ-1)/(κa)` (`dt_hank_taylor_iff`), sufficient Taylor principle iff
  `δ ≤ 1` (`dt_taylor_sufficient_iff`), peg determinacy iff `δ + κa < 1` (`dt_peg_iff`).
* **Catch 22.** The forward-guidance puzzle is cured iff `χ < 1 - σκ(1-λ)/(1-s)` with risk — an
  exact iff (`cz_v0_lt_one_iff`); countercyclical inequality never cures it (`cz_catch22`);
  eq. (3) and the resolving interval for `η` (`eq_4_3`, `cz_resolved_iff`, `cz_interval_signs`).
* **Price-level targeting.** Determinate for every `φ_p > 0`, not only `φ_p > 1`
  (`pl_plt_determinate`), indeterminate under a peg (`pl_peg_indeterminate`), with a response to
  announced shocks that decays with the horizon (`pl_fg_response`, `pl_fg_decay`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Markov](BLBTHANK/Markov.lean) | 17 | pp. 2–5: the transition matrix, the stationary `λ`, bond flows and their rescaling, share-market clearing, i.i.d. switching |
| [AggregateEuler](BLBTHANK/AggregateEuler.lean) | 22 | pp. 8–12: `δ`, the aggregate Euler equation, compounding and discounting, oscillating THANK, the PE curve, Table 1, Table 2 arithmetic |
| [Risk](BLBTHANK/Risk.lean) | 18 | pp. 5–7: the conditional variance and its cyclicality, the printed derivative, the log-linear self-insurance Euler equation |
| [FamilyHead](BLBTHANK/FamilyHead.lean) | 4 | pp. 4–5: one-dimensional Kuhn–Tucker conditions, the S and H saving conditions, the printed H condition |
| [CyclicalRisk](BLBTHANK/CyclicalRisk.lean) | 15 | pp. 12–16: `s̃`, `δ̃`, `η`, their identities and signs, eqs. (1) and (2) |
| [Determinacy](BLBTHANK/Determinacy.lean) | 9 | pp. 19–21: the one-equation THANK model, determinacy, the HANK Taylor principle, the peg |
| [CatchTwentyTwo](BLBTHANK/CatchTwentyTwo.lean) | 20 | pp. 22–25: forward guidance, the cure condition, the catch-22, MNS, cyclical-risk cure, eq. (3) |
| [PriceLevel](BLBTHANK/PriceLevel.lean) | 13 | pp. 27–28: the second-order price equation, root location, determinacy for every `φ_p > 0`, the peg, forward guidance, RANK |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
