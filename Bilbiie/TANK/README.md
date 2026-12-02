# TANK: the two-agent New Keynesian model in Lean

This is the `Bilbiie/TANK/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable
New Keynesian Framework* (forthcoming, MIT Press; manuscript), Chapter 3, "A Benchmark Two-Agent
(TANK) Model: Both Keynesian and General-Equilibrium" (pp. 2–23). The library contains
**103 theorems** and audits **119 declarations**. Rational expectations are the
`ExpectationSystem` of the Cochrane `KeynesianStickyPrices` project, so every process-level
result holds under perfect foresight and under uncertainty. The project depends on the Ch 2
project `BLBRANKCross` (consumption function, NK cross, forward guidance) and on Cochrane's
`KeynesianStickyPrices` (scalar determinacy). Its `Core` module is the shared TANK core for the
later chapters.

Headline results, in the namespace `Bilbiie.TANK`:
* **The shared core.** `chi = 1 + ϕ(1 - τ^D/λ)`, `zeta`, `saverCoef`, `ineqCoef`,
  `eulerCoef = σ(1-λ)/(1-λχ)`, `peSlope` (`ω`), `peShift` (`Ω_D`), `totalEffect` (`Ω`); the
  saver Euler equation is equivalent to the aggregate Euler equation with any hand-to-mouth
  forcing (`core_agg_euler_iff`); the saver consumption function aggregates to the TANK PE curve
  (`core_pe_curve`); the TANK cross is the Ch 2 RANK cross at discount factor `β(1-λχ)` and
  elasticity `σ(1-λ)/(1-λχ)` (`core_peSlope_eq_kc`, `core_totalEffect_eq_kc`).
* **Aggregate demand.** `c^H = χy` from Table 1, also for `ϕ = 0` (`ad_cH_eq_chi`), eq. (1)
  `γ^y = (1-χ)/(1-λ) y` (`eq_3_1`), countercyclical inequality iff `χ > 1`, and profits are
  countercyclical (`ad_profits_countercyclical`, correcting the book's "procyclical").
* **The aggregate Euler equation.** Eq. (2) holds whatever determines inequality (`eq_3_2`) and
  is the aggregate Euler equation under eq. (1) (`ae_eq2_iff_euler`); amplification iff
  countercyclical inequality (`ae_amplification_iff`).
* **The NK cross.** `Ω > σ/(1-p)` iff `χ > 1` (`nkc_amplification_iff`); at fixed `τ^D`,
  `sign(∂Ω/∂λ) = sign(1-τ^D)` (`nkc_fixed_tau_sign`); the indirect share `ω` rises with `λ` at
  fixed `χ` iff `χ > 0`, and always at fixed `τ^D` (`nkc_indirect_share_fixed_chi`,
  `nkc_indirect_share_fixed_tau`); `ω|_{p=0} = λχ + (1-β)(1-λχ)` is not `λχ`
  (`nkc_omega_iid_eq_iff`).
* **Fiscal multipliers.** `M = 1 + λζ/(1-λχ)(χ - α/λ)` for every spending persistence
  (`fm_multiplier_solves`), its uniform/transfer decomposition, and the corrected monotonicity
  conditions (`fm_transfer_lt_iff`, `fm_transfer_counterexample`, `fm_pe_shift_strictMono_chi`).
* **Sticky prices and inverted logic.** Determinacy iff `|1 - aκ(φ-1)| < 1`
  (`sp_determinate_iff`): the Taylor principle for `λχ < 1`, the inverted Taylor principle
  `φ < 1` for `λχ > 1` (`sp_inverted_taylor_principle`); the closed-form solution for AR(1)
  shocks is the unique bounded one (`sp_solution_unique`).
* **Forward guidance.** Still a puzzle for `λχ < 1` (`tfg_puzzle`); the effect decays with the
  horizon in the inverted region (`tfg_inverted_decay`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Core](BLBTANK/Core.lean) | 16 | pp. 2–12: the shared definitions (`chi`, `zeta`, `saverCoef`, `ineqCoef`, `eulerCoef`, `peSlope`, `peShift`, `totalEffect`), the saver/hand-to-mouth split, the aggregate Euler equation with general forcing, the PE curve, the reduction to the Ch 2 RANK cross |
| [AggregateDemand](BLBTANK/AggregateDemand.lean) | 13 | pp. 2–8: labour supply, the wage, countercyclical profits, `c^H = χy`, `c^S`, eq. (1), the cyclicality of inequality, the Campbell–Mankiw benchmark |
| [AggregateEuler](BLBTANK/AggregateEuler.lean) | 5 | pp. 8–10: the aggregate Euler equation, eq. (2), its equivalence, amplification, the Keynesian series |
| [KeynesianCross](BLBTANK/KeynesianCross.lean) | 26 | pp. 10–13: the PE curve, `ω`, `Ω_D`, `Ω`, amplification and dampening, comparative statics at fixed `χ` and at fixed `τ^D`, the indirect and direct shares, the `p = 0` case |
| [FiscalMultipliers](BLBTANK/FiscalMultipliers.lean) | 24 | pp. 14–17: taxes, `c^H` with spending, the fiscal PE curve and Euler-IS, `M` and its decomposition, uniform and transfer multipliers, the PE-curve claims |
| [StickyPrices](BLBTANK/StickyPrices.lean) | 13 | pp. 13–14, 18–19: the Euler-IS with a Phillips curve and Taylor rule, determinacy, the (inverted) Taylor principle, the closed-form solution and its uniqueness, the sticky-price multipliers |
| [ForwardGuidance](BLBTANK/ForwardGuidance.lean) | 6 | p. 19: the `T`-step iteration, announced cuts, the peg, the puzzle, the inverted region |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
