# Corrections to the source

Places where Chapter 6 of Nosal and Rocheteau (2011), *Money, Payments, and Liquidity*, is false,
imprecise, or relies on an unstated hypothesis, and where the Lean statement departs from the
printed one. Each was found in the chapter survey (`notes-NosalRocheteau/survey_ch06.md`) or
during formalisation, and confirmed by formalisation. Lean names are relative to the namespace
`NosalRocheteau.OptimumQuantity`.

## Claims that are false as printed

| Where | Book says | Finding |
| --- | --- | --- |
| p. 131 | `i = (γ−β)/β = (1+r)γ` | The last expression is `(1+r)γ − 1`. Proved: `FriedmanRule.nominalRate_eq_one_add_rate_mul_sub`; counterexample `FriedmanRule.printed_nominalRate_false` (`β = 9/10, γ = 1`: `1/9 ≠ 10/9`). |
| p. 134, eq. (6.17) | `u'/c' = 1 + σ[γ−β(1+i_m)]/[β(1+i_m)]` | `σ` belongs in the denominator: `1 + [γ−β(1+i_m)]/[σβ(1+i_m)]`, the form `1 + i/σ` of (6.8). Proved: `InterestOnCurrency.ratio_617`; counterexamples `InterestOnCurrency.printed_617_false` (`γ = 21/20, i_m = 0, σ = 1/2, β = 9/10`: `4/3 ≠ 13/12`), `InterestOnCurrency.sqrtLinear_617`. |
| p. 134 | with `T = 0`, `u'/c' = 1 + r` | `u'/c' = 1 + r/σ`, equal to `1 + r` only if `σ = 1`. Proved: `InterestOnCurrency.ratio_T_zero`, `InterestOnCurrency.ratio_T_zero_eq_one_add_r_iff`; counterexample `InterestOnCurrency.printed_T_zero_false`. |
| p. 153 | `dq̃/dγ = ρc(q*)/c'(0)` and `dW/dγ = σ(1−ρ)[u'(0)/c'(0) − 1]ρc(q*)` at `γ = 1⁺` | Both divide by `c'(0) = 0` (the book's own assumption), so neither is a number: no real number is a right derivative of `q̃` or of `W`. The conclusion holds as a one-sided statement: the right difference quotient of `W` tends to `+∞`, so `W(γ) > W(1)` for `γ` slightly above `1`. Proved: `Distribution.tendsto_welfare_quot`, `Distribution.welfare_rises`; counterexamples `Distribution.printed_dqtilde_false`, `Distribution.not_hasDerivWithinAt_qUn`, `Distribution.not_hasDerivWithinAt_welfare`. |
| p. 156 | both area integrals start at `z₀` | The lower limit is `z₁.₁`, as the right-hand sides use. Proved: `WelfareCost.area_tioli`, `WelfareCost.area_prop`; counterexamples `WelfareCost.printed_area_lower_limit_false`, `WelfareCost.sqrtLinear_printed_area_false`. |

## Notes

* p. 148, (6.41): the book writes `u'(q)` where the derivation gives `z'(q)`; the two agree at the
  Friedman rule by the first-order condition, and `TradingFrictions.hasDerivAt_W_641` states the
  book's form.
* p. 157, Fig. 6.8 labels the denominator `z''[q(z)]` for `z'[q(z)]`.
