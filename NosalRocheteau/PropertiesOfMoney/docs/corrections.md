# Corrections to the source

Places where Chapter 5 of Nosal and Rocheteau (2011), *Money, Payments, and Liquidity*, is false,
imprecise, or relies on an unstated hypothesis, and where the Lean statement departs from the
printed one. Each was found in the chapter survey (`notes-NosalRocheteau/survey_ch05.md`) or
during formalisation, and confirmed by formalisation. Lean names are relative to the namespace
`NosalRocheteau.PropertiesOfMoney`.

## Claims that are false as printed

| Where | Book says | Finding |
| --- | --- | --- |
| p. 104 | once `ε_R` solves (5.9), `φ` follows from `ε_R = φ/u∘c⁻¹(φ)` | A `φ > 0` exists iff `c(q) = ε_R u(q)` has a positive root, which holds for every `ε_R` iff `c/u` is unbounded (`Reservation.Value.AllRoots`); this can fail under the standing assumptions: with `u = q + 2√q`, `c = 2q`, `ε ≡ 4`, `r = σ = 1`, `ε_R = 2` but `ε_R(φ) < 2` for every `φ`. Proved: `Reservation.Value.exists_eq55_iff`; counterexample `Reservation.Instances.no_monetary_eq_counterexample`. The lottery and divisible-money results take `AllRoots` as a hypothesis (instance: `Reservation.Instances.sqrtLinear_allRoots`). |
| p. 108 | the right side of (5.13) is strictly increasing and concave in `φ` | It is nondecreasing and concave (enough for uniqueness), and flat beyond `c(q*)` on bounded support, as Fig. 5.4 shows. `Lotteries.Surplus.L_monotoneOn`, `Lotteries.Surplus.L_concaveOn`; counterexample `Lotteries.Equilibrium.L_not_strictMono` (`ε ≡ 1`, `u = 2√q, c = q`: `L(1) = L(2)`). |
| p. 113, eq. (5.26) | "a < 1" | Must be `0 < a < 1`. For `a ≤ 0` the left side of (5.26) is convex, so with `κM > 0` there is at most one positive root; at `a = 0` there is none, and `u` is not strictly concave. `PortabilityExample.net_convexOn_of_nonpos`, `PortabilityExample.printed_at_most_one_root`, `PortabilityExample.printed_a_zero_no_root`, `PortabilityExample.printed_a_zero_not_strictConcave`, `PortabilityExample.printed_a_neg_one_not_concave`. Same slip as (4.19). |
| p. 113 | if `4(1+r)κM ≥ 1` "there is no monetary equilibrium" | At `κM = κ̄` there is exactly one steady state `q_m`: existence holds iff `4(1+r)κM ≤ 1`. `PortabilityExample.roots_of_eq_kbar`, `PortabilityExample.existsSS_iff`. |

## Clarifications and unstated assumptions

| Where | Issue | Lean |
| --- | --- | --- |
| p. 112, eq. (5.24) | The book does not say who pays the carrying cost on money held by sellers. If sellers did not pay it, they would demand unbounded money whenever `φ_t < βφ_{t+1} < φ_t + βκ`, which (5.24) allows; the formalisation charges them too. | `Portability.PortMarketClears`, `Portability.portMarketClears_iff` |
| p. 114, eq. (5.27) | (5.27) is derived on the branch `q_{t+1} < q* = 1`; paths above `q_H` eventually leave it. The dynamics theorems are about the map (5.27), as drawn. | `PortabilityExample.eq_527` |
| p. 125 | "The value of money decreases": weakly. The decline is strict only while `q > 0`; for `u = 2√q` the path from `q(0) = 1/4` reaches `0` at time `log 2` and stays there. | `ShiTrejosWright.strictly_decreasing_while_pos`, `ShiTrejosWright.sqrtPath_not_strictAntiOn` |
| pp. 124–125 | The convergence argument for (5.45) needs `q(t) ≥ 0` (i.e. `V₁ ≥ V₀`), which the book does not state; it is a hypothesis. | `ShiTrejosWright.tendsto_zero` |
| pp. 105–111 | The FOC forms `εu' = c'` and (5.18), the regions split at `ε̃` and the strict monotonicity of `q*_ε` need differentiable `u, c` (the Chapter 1 mixin `DMPrefs.Smooth`). | `Reservation.Planner.qstarEps_strictMonoOn`, `DivisibleShocks.FOC.too_little_trade` |
