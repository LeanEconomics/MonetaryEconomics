# Information, monetary policy and the inflation–output trade-off (Nosal and Rocheteau) in Lean

This is the `NosalRocheteau/InformationInflation/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*
(MIT Press, 2011), Chapter 7, "Information, Monetary Policy, and the Inflation–Output Trade-Off"
(pp. 161–193, with the appendix). The library contains **390 theorems** and depends on Mathlib and
on the two Nosal–Rocheteau core projects, `NREnvironment` and `NRMoneyInEquilibrium`.

Headline results, in the namespace `NosalRocheteau.InformationInflation`:
* **Stochastic money growth.** Uninformed agents face Ch 4's problem at `i = 1/(βR̄) − 1`, so output
  does not covary with inflation, and `q = q*` iff `R̄ = 1/β`; informed agents' first-order
  condition (7.6) has a unique root (`Uninformed.uninformed_q_eq_qstar_iff`, `Uninformed.foc76_unique`).
* **The signalling game.** The bargaining game with buyers privately informed of the value of money
  is formalised with a continuum of offers, perfect Bayesian equilibrium and the intuitive criterion.
  With `m > 0` no pooling equilibrium survives the criterion (false at `m = 0`); the separating
  offers form a PBE that survives it, and it is the unique surviving outcome
  (`NoPooling.no_pooling_of_m_pos`, `SeparatingPBE.separating_isPBE_satisfiesIC`,
  `SeparatingPBE.unique_IC_offers`). In the H offer both constraints bind and `q_H` is the unique
  root of (7.17) below `q_L` (`SeparatingOffer.offerH_binds`, `SeparatingOffer.qH_unique_root`).
* **Equilibrium and the trade-off.** The objective (7.27) is concave and (7.28) has a unique root
  (`SignallingEquilibrium.obj727_strictConcaveOn`, `SignallingEquilibrium.rhs728_existsUnique`);
  output and velocity rise with inflation (`TradeOff.phillips_velocity`); the "≈" claims near
  `α = 0` become right derivatives, with a discontinuity at `α = 0`
  (`TradeOff.hasDerivWithinAt_Y_W`, `TradeOff.discontinuity_at_zero`); the allocation is efficient
  iff `γ̲ = β = γ̄` (`TradeOff.efficient_iff_731`).
* **Informed sellers.** The screening problem has an optimal menu (omitted in the book), reduced to
  a concave one-dimensional problem with three cases, the threshold existing iff
  `φ_L > (1−α)φ_H`; at `ı̂ = 0`, `q_H = q*` and `q_L < q*` iff `γ̲ < γ̄`; output now falls with
  inflation (`ScreeningReduction.exists_isOptimal`, `ScreeningReduction.SHb_concaveOn`,
  `ScreeningReduction.threshold_exists_iff`, `ScreeningEquilibrium.qL_lt_qstar_iff`,
  `ScreeningEquilibrium.tendsto_ihat_zero`, `ScreeningEquilibrium.output_velocity_order`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Uninformed](NRInformationInflation/Uninformed.lean) | 30 | (7.1)–(7.6), pp. 162–166: `R̄`, uninformed and informed agents |
| [SeparatingOffer](NRInformationInflation/SeparatingOffer.lean) | 52 | (7.12)–(7.20), pp. 171–174: the L and H offers, (7.17), the closed form (7.20) |
| [SignallingGame](NRInformationInflation/SignallingGame.lean) | 28 | (7.7)–(7.11), pp. 166–169: the game, PBE, the intuitive criterion |
| [NoPooling](NRInformationInflation/NoPooling.lean) | 18 | pp. 169–171: no pooling equilibrium survives the criterion (`m > 0`) |
| [SeparatingPBE](NRInformationInflation/SeparatingPBE.lean) | 23 | pp. 171–173: the separating PBE and uniqueness of the outcome |
| [SignallingEquilibrium](NRInformationInflation/SignallingEquilibrium.lean) | 64 | (7.21)–(7.29), pp. 174–177: money demand under signalling |
| [TradeOff](NRInformationInflation/TradeOff.lean) | 39 | (7.30)–(7.31), pp. 177–184: Phillips curve, comparative statics in `α`, efficiency |
| [Screening](NRInformationInflation/Screening.lean) | 20 | (7.32)–(7.39), (7.42)–(7.49), pp. 184–190: the menu problem and the binding lemma |
| [ScreeningReduction](NRInformationInflation/ScreeningReduction.lean) | 73 | (7.50)–(7.59), pp. 190–192: `S_H^b`, the FOC and the three cases |
| [ScreeningEquilibrium](NRInformationInflation/ScreeningEquilibrium.lean) | 43 | (7.40)–(7.41), (7.60)–(7.61), pp. 186–193: equilibrium with informed sellers |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
