# Corrections to the source

Places where Chapter 10 of Nosal and Rocheteau (2011), *Money, Payments, and Liquidity*, is false,
imprecise, or relies on an unstated hypothesis, and where the Lean statement departs from the
printed one. Each was found in the chapter survey (`notes-NosalRocheteau/survey_ch10.md`) or
during formalisation, and confirmed by formalisation. Lean names are relative to the namespace
`NosalRocheteau.CompetingMedia`.

## Claims that are false as printed

| Where | Book says | Finding |
| --- | --- | --- |
| p. 276 | "It can be checked that `d_b = 0` only if `ω = φ`" | False at `κ = 0`, which the text allows on p. 278: the unique equilibrium has `d_b = 0` and `ω = βφ < φ` (`u = 2√q, c = q, β = 1/2, M = B = 1`: `φ = 1/4`, `ω = 1/8`). For `κ > 0` and `B > 0` every equilibrium has `d_b > 0`, so the claim is vacuous. Counterexample `CounterfeitBonds.printed_db_zero_false`; `CounterfeitBonds.IsCfEq.phi_kappa_zero`, `CounterfeitBonds.IsCfEq.db_pos`. |

## Implicit hypotheses

The statements make explicit `σ > 0`, `0 < β < 1`, `φ, M, B > 0`, `R > 0`, `γ > β` for the monetary
results of §10.1, `g ∈ [0, 1]` and `κ > 0` (`κ ≥ 0` in regime 2). `phi_strictAntiOn_liquidity`
(`Bonds.phi_strictAntiOn_liquidity`) needs `M > 0`. The `[·]⁺` form of (10.11) equals the liquidity
return (`LinearStorage.liqReturn_eq_max`).

## Cosmetic

* p. 252 "provides the buyer will"; p. 268 "no affect"; p. 269 "worst".
