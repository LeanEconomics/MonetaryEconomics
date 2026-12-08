# Corrections to the source

Places where Chapter 4 of Nosal and Rocheteau (2011), *Money, Payments, and Liquidity*, or the core
results that Chapters 6, 10 and 11 use, is false, imprecise, or relies on an unstated hypothesis,
and where the Lean statement departs from the printed one. Each was found in the chapter survey
(`notes-NosalRocheteau/survey_ch04.md`) or during formalisation, and confirmed by formalisation.
Lean names are relative to the namespace `NosalRocheteau.MoneyInEquilibrium`.

## Claims that are false as printed

| Where | Book says | Finding |
| --- | --- | --- |
| p. 71, (4.19) | the example holds for `a < 1` | It needs `0 < a < 1` (as the caption of Fig. 4.5 has it). For `a ≤ 0`, `Γ(x)/x = β[(1 − σ) + σ(xM)^(−a)] < 1` on `(0, 1/M)`, so the phase line lies strictly below the 45° line and there is no monetary steady state (`PhaseLine.eq419_lt_self_of_nonpos`). For `0 < a < 1`: `PhaseLine.eq419_fixed`, `Example419.phiss_eq`. |
| p. 73, solution of the linearised equation | `φ_{t+1} = φ^ss + (1/Γ'(φ^ss))^t (φ_0 − φ^ss)` | The exponent is off by one: for `Γ(x) = 2x` the path `φ_t = (1/2)^t` contradicts it (`LocalStability.printed_linear_solution_false`). The solution is `φ_t = φ^ss + (1/Γ')^t (φ_0 − φ^ss)` (`LocalStability.linear_path_eq`). |
| p. 74, Fig. 4.7 | `φ_H ≈ 0.95` | `φ_H = (β^(1/2) − b)(1 + r) = 0.9388… ≈ 0.94` for `a = 4`, `b = r = 0.1`: `0.9387 < φ_H < 0.9389` and `φ_H < 0.945` (`Cycles.fig47_phiH_bounds`, `Cycles.fig47_phiH_ne`). `φ_L ≈ 0.85` and `q_H` are correct (`Cycles.fig47_phiL_bounds`, `Cycles.fig47_twoCycle`). |

## Hypotheses the book leaves implicit

| Where | Missing | Lean |
| --- | --- | --- |
| p. 76, persistence of sunspot equilibria "by continuity" | A regularity condition at the 2-cycle, `Γ'(φ_H) Γ'(φ_L) ≠ 1` (a nonsingular Jacobian of (4.24)). Without it persistence fails: `Γ(x) = 3 − x` has the proper 2-cycle `(1, 2)` with `Γ'(1)Γ'(2) = 1`, and for every `(λ_ℓh, λ_hℓ)` with sum `≠ 2` every sunspot equilibrium is improper (`Sunspots.improper_of_sum_ne`, `Sunspots.persistence_fails_without_regularity`). The condition holds for (4.20) (`Sunspots.eq420_regular`). | `Sunspots.sunspot_persistence`, `Sunspots.eq420_sunspot_persistence`, `Sunspots.fig47_sunspot_persistence` |
| p. 69, the feasibility bound `φ_t M ≤ σ(u(q*) − c(q*))/(1 − β)` (T4.6) | The value-function accounting. The bound does not follow from (4.16) alone: paths of (4.16) above `φ^ss` grow without bound like `β^(−t)` (`Example419.unbounded`, `PhaseLine.tioli_unbounded`). It follows from bounded value functions with `V_t = σS(φ_t M) + φ_t M + W_t`, `W_t = −φ_t M + βV_{t+1}` and `βW_{t+1} ≤ W_t`, which are hypotheses here, shown satisfiable at the steady state (`SteadyState.feasibility_hyps_phiss`). | `Equilibrium.feasibility_bound` |
| p. 82, "`Θ' < 0`" | `θ ∈ (0, 1)`. At `θ = 0` and `θ = 1`, `Θ` is the constant `0` or `1` (`NashLiquidity.Theta_theta_zero`, `NashLiquidity.Theta_theta_one`); only `Θ' ≤ 0` holds on `[0, 1]` (`NashLiquidity.dTheta_nonpos`). | `NashLiquidity.Theta_strictAntiOn`, `NashLiquidity.dTheta_neg` |
| p. 82, "if `θ = 0` … the solution to problem (4.31) is `q = 0`" | `r > 0`. With `θ = 0` and `r = 0` the objective is identically `0` and every `q ∈ [0, q*]` solves (4.31) (`NashDemand.theta_zero_r_zero`). | `NashDemand.theta_zero_isMaxOn_iff` |
| p. 72, example (4.20) | That it is not an instance of the standing assumptions: `u'(0) = b^(−a)` is finite, so the Inada condition fails and `u` is the utility of no `DMPrefs` (`Example420.not_inada`, `Example420.not_dmPrefs`). The results on (4.20) carry their own hypotheses (`a > 1`, `0 < b < β^(1/a)`), and (4.20) is shown to be (4.16) for these preferences with the corrected Ch 1 utility `Environment.Examples.correctedU` (`Example420.eq420_eq_phaseLine`). | `Example420.eq420_phiss`, `Example420.hasStrictDerivAt_phiss` |
| p. 93 (appendix) | Second derivatives of `u` and `c` with `u'' < 0`, used for the slope of the phase line; a separate mixin, satisfied by `u = 2√q`, `c = q` and by example (4.19). | `PhaseLine.C2Prefs`, `PhaseLine.sqrtLinear_C2`, `Example419.prefs_C2` |

## Statements made more precise

| Where | Book says | Finding |
| --- | --- | --- |
| p. 86 | `φ_W > φ^ss` "if `c` is strictly convex" | Sufficient, not necessary. Exactly: `φ_W = φ^ss` iff `c` is linear on `[0, q^ss]`, `c(x) = c'(q^ss)x` there (`Walrasian.phiW_eq_phiss_iff`); otherwise `φ^ss < φ_W` (`Walrasian.phiss_le_phiW`, `Walrasian.phiss_lt_phiW`). Linear costs, as in the book's examples, give equality (`Walrasian.phiW_eq_phiss_of_linear`, `Walrasian.sqrtLinear_phiW`). |
| p. 91, `N = 1` | every seller has `n_j = 1` | With a continuum of sellers (a probability measure), the equilibrium conditions pin `n_j` only up to null sets: when `U < Ū^b` every seller has `n_j = 1` (`CompetitivePosting.IsPostingEq.of_lt_Ubar`), but when `U = Ū^b` only `n_j ≤ 1` with `∫ n dμ = 1`, so `n_j = 1` for almost every seller (`CompetitivePosting.IsPostingEq.of_eq_one`). |
| p. 71, Fig. 4.5 | the phase line of (4.19) is increasing and concave | Strictly increasing on `[0, ∞)` and strictly concave on `[0, 1/M]` (`Example419.eq419_strictMonoOn`, `Example419.eq419_strictConcaveOn`), but not concave on `[0, ∞)`: it becomes linear with a steeper slope after the kink at `1/M` (`Example419.eq419_not_concaveOn`). |
| pp. 81–82 | "if `θ < 1`, then `q < q*` even in the limit when `r → 0`" | Holds for every `r ≥ 0`, and uniformly: some `q̂ < q*` bounds every maximiser for every `r > 0` (`NashDemand.isMaxOn_lt_qstar`, `NashDemand.nash_bounded_away`). |
| p. 84 | `θ/(1 − θ) > r/σ` is necessary for money to be valued | It is necessary and sufficient: if `θ/(1 − θ) ≤ r/σ` the unique solution is `q = 0` (`Proportional.propObj_isMaxOn_zero`, `Proportional.prop_isMaxOn_demand_zero_iff`); otherwise the unique solution solves (4.43) (`Proportional.prop_isMaxOn_demand_iff`). |
| p. 73, Fig. 4.7 | for `b` close to zero the steady state is stable if `a > 2` | The qualification matters for the figure: with `b = 0.1` and `a = 2.2` the steady state is locally unstable, `|Γ'(φ^ss)| < 1` (`Example420.eventually_slope_lt_neg_one`, `Example420.fig47_a22`, `LocalStability.fig47_a22_unstable`). |
| pp. 71–74 | the Fig. 4.7 panel with `a = 0.5`; uniqueness of the converging path | Not formalised. |

## Typos and cross-references

| Where | Book says | Finding |
| --- | --- | --- |
| p. 81 | "the solution to (4.32) coincides with (4.16)" when `θ = 1` | Should be (4.17), the steady-state condition `u'(q)/c'(q) = 1 + r/σ` (`NashDemand.foc_one_iff`, `NashDemand.isMaxOn_one_eq_qss`). |
| p. 75, before (4.23) | "money holdings in state `s`" | Should be state `e`, the sunspot state (`Sunspots.isSunspotEq_iff_marketClears`). |
| p. 93 (appendix) | the slope factor `σβφ^s M` | Should be `φ^ss`, the steady state (`PhaseLine.hasDerivAt_Gamma_phiss`). |
| Ch 11, (11.36), p. 303 (a core corollary here) | `R_{k'}/R_k = (1 + iν_k)/(1 + iν_{k'}) > 0` | Should be `> 1`: `> 0` is true but does not give the stated ordering `R_{k'} > R_k` (`PortfolioCorollaries.assetReturn_ratio_gt_one`). |

## Design notes on the formalisation

| Where | Point | Lean |
| --- | --- | --- |
| §4.2.3, p. 84 | The proportional surplus satisfies the Inada-type `DemandShape` of the generic money-demand problem only at `θ = 1`: for `θ < 1`, `S(z)/z ≤ θ/(1 − θ)` (`Proportional.propSb_le`, `Proportional.not_demandShape`). This is a fact about the formalisation's interface, not a book claim. Proportional money demand is proved directly and through the portfolio interface `SurplusShape` instead (`Proportional.prop_existsUnique_demand`, `Proportional.propSb_surplusShape`). | `Proportional.not_demandShape`, `Proportional.propSb_one_demandShape` |
| §4.2.2, p. 82 | The Nash surplus is nonmonotonic in real balances, so it is neither a `SurplusShape` nor covered by the portfolio lemma; the Nash money-demand results are proved separately. `DemandShape` does not imply `SurplusShape` without monotonicity. | `NashDemand.nashSb_not_surplusShape`, `PortfolioLink.cex_not_surplusShape` |
| Appendix, pp. 96–97 | As in the book, Shi's equilibrium is defined by its first-order conditions (4.54), (4.58)–(4.60); the envelope theorem behind (4.60) is not proved, only the partial derivatives of the Lagrangian. | `LargeHousehold.IsShiEq`, `LargeHousehold.hasDerivAt_householdObj_m` |
| p. 69 (T4.6) | The value-function recursions behind the feasibility bound are hypotheses of the theorem, not derived from the household problem; their non-vacuity is checked at the steady state. | `Equilibrium.feasibility_bound`, `SteadyState.feasibility_hyps_phiss` |
