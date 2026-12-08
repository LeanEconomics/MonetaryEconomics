# Long-term debt dynamics in Lean

This is the `Cochrane/LongTermDebtDynamics/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of John H. Cochrane, *The Fiscal Theory of the Price Level* (Princeton
University Press, 2023), Chapter 7, "Long-term debt dynamics" (pp. 212–236), together with the
two parts of the Online Appendix that the chapter relies on: §A1.2.1, the geometric-maturity and
forward-guidance formulas (pp. 559–561), and §A1.14, the three-period economy with expected
future bond sales (pp. 588–592). The setting is the book's: flexible prices, a constant real rate
`1/β`, risk-neutral bond prices `Q_t^{(t+j)} = β^j E_t(P_t/P_{t+j})` and zero-coupon nominal debt
of every maturity. The structural results (the flow and present-value relations, the buffer,
bond sales, the general formula, Theorem P and maturity-structure irrelevance) hold for an
arbitrary `ExpectationSystem` with the pull-out property, so under perfect foresight and under
genuine uncertainty. Fourteen further modules take the book's deterministic passages (forward
guidance, §7.6.1, §A1.14) to uncertainty and settle existence in §7.4, and five more take the
continuous-time forward-guidance formula of §A1.2.1 to Brownian uncertainty, with the Brownian
motion and the Itô integral copied from the Cochrane Monetarism project (twenty modules); three
more prove it for an announcement at any date, and three more for a continuous-valued random
rate after the news date and for a positive diffusive discount factor, with Itô's formula also
copied from the Monetarism project (seven more modules); five more lift the bound on the
diffusion and give a positive discount factor with a known rate for every noise size (geometric
Brownian motion), with Doob's inequality and the SDE theory copied from the Monetarism project
(twenty more modules, the Doob chain by way of the ZeroBound project). The library contains
**1561 theorems**, including the shared core; 197 of them are in the eight chapter modules, 180
in the fourteen further modules, 65 in the five continuous-time guidance modules, 34 in the three
date-`a` guidance modules, 65 in the three random-rate and positive-`Λ` modules, 91 in the five
unbounded-diffusion and geometric-Brownian modules and 821 in the forty-seven copied modules.

The book has no labelled propositions. The source map is organised by equation number, section
and page, and every Lean name cites the page it formalises. "Theorem W" (the general formula
(7.17)) and "Theorem P" (the policy constraint of §7.5) are the labels of the chapter survey.

Headline results, in the namespace `Cochrane.LongTermDebtDynamics`:
* **Flow and present value.** The nominal flow condition (3.2) is the real flow condition (7.1)
  (`MaturityStructure.nominalFlow_iff_realFlow`). With bounded surpluses, the flow conditions at
  every date plus the transversality conditions are equivalent to the present-value relations
  (7.2) at every date (`MaturityStructure.flow_tvc_iff_presentValue`), and a bounded real value of
  debt makes the transversality condition automatic (`MaturityStructure.presentValue_of_bounded`).
* **Forward guidance.** Guidance has a smaller effect than the same immediate rise, and the
  effect falls with the horizon (`ForwardGuidance.priceLevel_immediate_le`,
  `ForwardGuidance.priceLevel_mono`). Guidance that reaches the longest maturity `k` has no effect
  already for `T ≥ k`, not only for the printed `T > k`, and `T ≥ k` is sharp
  (`ForwardGuidance.priceLevel_fg_of_le`, `ForwardGuidance.priceLevel_fg_lt`). The price level
  does not jump a second time when the rate rises (`ForwardGuidance.fgPath_eq_of_le`,
  `ForwardGuidance.fgPath_jump`). The Online Appendix formulas behind Figure 7.1 are proved in
  discrete time, as genuine convergent series (`ForwardGuidance.fg_jump_geometric`), and in
  continuous time, as genuine improper integrals (`ForwardGuidance.integral_cfg`,
  `ForwardGuidance.cfg_jump`), with their comparative statics.
* **Forward guidance under uncertainty.** With random surpluses and a rate path known at date 0,
  the bond-price display, the valuation equation (7.3), the three comparative statics of §7.1 and
  the discrete jump of p. 560 all hold state by state
  (`TidyR5GuidanceUncertainty.stoch_fgPrice`, `TidyR5GuidanceUncertainty.stoch_fg_no_effect`,
  `TidyR5GuidanceUncertainty.stoch_fg_lowers`, `TidyR5GuidanceUncertainty.stoch_fg_mono`,
  `TidyR5GuidanceUncertainty.stoch_fg_jump`). The book's price path is then the path of
  `E_0(1/P_j)`, and "no second jump" becomes `E_t(P_t/P_{t+1}) = 1` before `T`
  (`TidyR5GuidanceUncertainty.stoch_E0_path`, `TidyR5GuidanceUncertainty.stoch_no_expected_jump`).
  With a state-contingent rate path, bond prices carry a covariance term
  (`TidyR5RandomGuidance.bondPrice_cov_rate`). Guidance with `T ≥ k` still has no effect
  (`TidyR5RandomGuidance.random_fg_no_effect`), but all three comparative statics fail, with
  counterexamples: a higher expected rate path can raise `P_0`
  (`TidyR5RandomGuidance.cg_counterexample`), and the earlier of two announcements can give the
  higher price level, against both monotonicity in the horizon and the immediate-rise comparison
  (`TidyR5RandomHorizon.cg_horizon_counterexample`). Both counterexamples survive with the flow
  conditions (7.1) and present-value relations (7.2) imposed at every date under an explicit
  rollover policy (buy back the long bond, then one-period debt only), which pins `P_0` uniquely
  in every full equilibrium (`TidyR6GuidanceFlows.rollover_valuation`): `P_0 = 7/48` with the
  guidance against `1/8` without it or with the delayed guidance
  (`TidyR6GuidanceFlows.cg_flows_counterexample`,
  `TidyR6GuidanceFlows.cg_horizon_flows_counterexample`).
* **Continuous-time forward guidance under Brownian uncertainty.** On a piece of the rate path
  where the short rate `c` is known at the start, the nominal discount factor follows
  `dΛ = −cΛ dt + H dW` (`TidyR7GuidanceSDF.SDFPiece`), and `E_sΛ_u = e^{−c(u−s)}Λ_s` whatever the
  diffusion `H` (`TidyR7GuidanceSDF.condExp_sdf`), because `E_s∫ = ∫E_s` on test sets
  (`TidyR7GuidanceSDF.setIntegral_eq_sub_integral`). So under a known announced path the bond
  prices are the book's, the interchange `E_0∫_0^∞ = ∫_0^∞E_0` gives the value of the debt
  (`TidyR7GuidanceItoValuation.condExp_debtValue`), and the formula of p. 561,
  `P_0/P − 1 = e^{−(r+ϖ)T}((r+ϖ)/(i+ϖ) − 1)`, holds verbatim, state by state, with Brownian noise
  in `Λ` and random surpluses (`TidyR7GuidanceItoValuation.guidance_jump_ito`), non-vacuously on
  the constructed Brownian motion (`TidyR7GuidanceItoBM.bm_guidance_jump`). If the rate `ι` from
  `T` on is news revealed at `T`, the jump is the book's jump averaged under the `T`-forward
  measure, `P_0/P_0' − 1 = E_0[e^{rT}Λ_T · cfgJump r ι ϖ T]/Λ_0`
  (`TidyR7GuidanceItoValuation.random_jump_ito`), and the book's formula at the expected rate is
  wrong: it understates the jump by a Jensen term (`TidyR7GuidanceItoCex.bm_jensen`), averaging
  it over the states misses a covariance term (`TidyR7GuidanceItoCex.bm_covariance`), and for
  some noise size both gaps are strict at once, `J(Eι) < E[J(ι)] < P_0/P_0' − 1`
  (`TidyR7GuidanceItoCex.bm_random_headline`). With no noise the value of the debt is the
  deterministic integral path by path (`TidyR7GuidanceItoLinks.sigma_zero_value`), and the
  discrete formula of p. 560 tends to the continuous one as the period shrinks
  (`TidyR7GuidanceItoLinks.tendsto_fgJump_cfgJump`). All of this holds for an announcement at
  any date `a ≥ 0` under a general filtration (`TidyR8GuidanceDateT.GuidanceSDFAt`): the debt
  value is `E_a∫_0^∞ϖe^{−ϖj}Λ_{a+j} dj = cfgValue r i ϖ τ · Λ_a`
  (`TidyR8GuidanceDateT.condExp_debtValueAt`), the formula holds verbatim at `a`
  (`TidyR8GuidanceDateT.guidance_jump_at`), and with news the jump is the book's averaged with
  the `(a + τ)`-forward weights (`TidyR8GuidanceDateT.random_jump_at`). The surplus side is
  interchanged too, `E_a∫_0^∞e^{−rj}s_{a+j} dj = ∫_0^∞e^{−rj}E_a[s_{a+j}] dj` a.s. for a jointly
  measurable version of `E_a[s_{a+j}]` (`TidyR8SurplusInterchange.pvSurplusAt_interchange`), so
  the valuation equation holds with both sides interchanged
  (`TidyR8SurplusInterchange.valuation_interchanged_at`). At `a > 0` on the constructed Brownian
  motion date-`a` information matters: the value of the debt and the present value of surpluses
  depend on `W_a` (`TidyR8GuidanceDateTBM.condExp_debtAt_bm_not_const`,
  `TidyR8GuidanceDateTBM.pvSurplusAt_bm_not_const`), and both formulas hold with random date-`a`
  price levels (`TidyR8GuidanceDateTBM.bm_guidance_jump_at`,
  `TidyR8GuidanceDateTBM.bm_random_jump_at`). With a continuous-valued random rate `i` after
  the news date, any bounded jointly measurable one (`TidyR9GuidanceRandomRate.RateSDF`), bond
  prices at the news date are `Q_T^{(T+j)} = E_T[exp(−∫_T^{T+j} i)]`
  (`TidyR9GuidanceRandomRate.condExp_bond_rate`), and the jump is the pathwise jump at the
  realised rate path averaged under the `T`-forward measure,
  `P_0/P_0' − 1 = E_0[e^{rT}Λ_T · rateJump]/Λ_0` (`TidyR9GuidanceRandomRate.random_rate_jump`):
  the book's formula verbatim for a constant rate (`TidyR9GuidanceRandomRate.constant_rate_jump`),
  in general the mean jump plus a covariance term
  (`TidyR9GuidanceRandomRate.random_rate_jump_decomp`), and by Jensen the mean value of the debt
  is at least its value at the mean rate path (`TidyR9GuidanceRandomRate.integral_rateValue_ge`).
  With continuous paths `i` is the short rate, `dΛ = −iΛ dt`, by Itô's formula for the
  exponential (`TidyR9GuidanceRandomRate.itoProcess_rateDisc`). On the constructed motion with
  `i_u = ī + c sin W_u`, `c ≠ 0`, so that `E i_u = ī`, and `Λ > 0` throughout, the book's formula
  at the expected rate strictly understates the jump (`TidyR9GuidanceRandomRateBM.bm_sinRate_jump`).
  A positive diffusive discount factor with a known rate,
  `Λ_t = e^{−rt}(1 + κe^{t/2} sin W_t)` up to `T`, is positive when `|κ|e^{T/2} < 1`
  (`TidyR9GuidancePositiveBM.posSDF_pos`) and not when `|κ|e^{T/2} > 1`
  (`TidyR9GuidancePositiveBM.posSDF_not_pos`), and the formula holds verbatim with `Λ, Λ' > 0`,
  at date 0 and at any date `a` (`TidyR9GuidancePositiveBM.pos_guidance_jump`,
  `TidyR9GuidancePositiveBM.pos_guidance_jump_at`). The bound `|κ|e^{T/2} < 1` is sharp only in
  that family: every result holds when the diffusion of `Λ` is merely mean-square continuous
  (`TidyR10GuidanceDateTMS.guidance_jump_atMS`, `TidyR10GuidanceDateTMS.random_jump_atMS`), and
  the geometric Brownian motion `Λ_t = exp(−R(t) − σ²t/2 + σW_t)`, positive for every `σ` and
  horizon with an unbounded diffusion, gives the book's jump at date 0 and at date `a`
  (`TidyR10GuidanceGBM.gbm_guidance_jump`, `TidyR10GuidanceGBM.gbm_guidance_jump_at`). With it the
  covariance counterexample holds with `Λ, Λ' > 0`: a news rate depending on `W_T` makes the
  formula at the expected rate miss by `(J(i₁) − J(i₂))(q − p) ≠ 0`
  (`TidyR10GuidanceGBMNews.news_covariance`, `TidyR10GuidanceGBMNews.news_headline`). "A positive
  noise of fixed size on an unbounded horizon forces a random rate" is false as stated
  (`TidyR10GuidanceFixedNoise.gbm_fixed_noise`); with a known rate, a noise of fixed mean-square
  size makes the deflated discount factor unbounded
  (`TidyR10GuidanceFixedNoise.not_bounded_of_fixed_noise`). The Brownian motion, the Itô integral,
  Itô's product rule and Itô's formula are the Monetarism project's, copied into this project.
* **The buffer and runs.** With no sales after date 0, `B_{−1}^{(t)}/P_t = s_t` (7.6), so
  unexpected inflation reflects only news about the current surplus while news about later
  surpluses moves bond prices (`MaturingDebt.price_eq_maturing`, `MaturingDebt.noSales_price_news`,
  `MaturingDebt.noSales_bond_news`). With one-period debt, the backward induction of p. 219 is a
  theorem, and fear of low far-future surpluses raises today's price level
  (`MaturingDebt.oneperiod_backward`, `MaturingDebt.oneperiod_fear`).
* **Bond sales.** The dilution formula (7.12) as a convergent series (`BondSales.dilution_formula`).
  With no long-term debt outstanding, `P_0` does not depend on sales
  (`BondSales.no_outstanding_price_indep`); with long-term debt outstanding, more sales lower
  `P_0` (`BondSales.outstanding_sales_lower_price`). A bond-price target is supported by a finite,
  unique quantity with unit elasticity (`BondSales.bondPrice_target_iff`,
  `BondSales.unit_elasticity`). In the three-period economy of §A1.14 the effect of expected
  future sales on `P_0` has the sign of `A₁ − A₂` (`FutureSales.x0_strictMono`,
  `FutureSales.x0_strictAnti`, `FutureSales.x0_const`). The derivative and the sign rule also
  hold with random debt, random surpluses and state-contingent future sales
  (`TidyR5FutureSalesRandom.hasDerivAt_x0R`, `TidyR5FutureSalesRandom.x0R_mono`,
  `TidyR5FutureSalesRandom.x0R_anti`, `TidyR5FutureSalesRandom.x0R_const`). The strict sign
  rule needs no uniform bounds: every `ExpectationSystem` is strictly positive exactly on events
  of positive conditional probability (`TidyR6StrictSignRule.E_pos_iff`), so under the book's sign
  conditions alone the effect is strict at `ω` iff `E_0 1_{G>0} > 0` there
  (`TidyR6StrictSignRule.x0R_strict_iff`, `TidyR6StrictSignRule.x0R_strictMono_pos`), and a
  larger sale only in a state of zero conditional probability leaves `P_0` unchanged
  (`TidyR6StrictSignRule.null_counterexample`). The same holds almost surely on a probability
  space, for equilibrium price levels (`TidyR6StrictSignMeasure.x0M_strict_iff_ae`,
  `TidyR6StrictSignMeasure.x0_ae_eq_x0M66`, `TidyR6StrictSignMeasure.eqm_strict_iff_ae`,
  `TidyR6StrictSignMeasure.x0M_bot_strict_iff`). The innovation form
  of (7.12) holds at every date, corrected (E7.9): there is no unexpected inflation exactly when
  surplus news is offset by news in the dilution terms (`TidyR5InnovationForm.innovation_at`,
  `TidyR5InnovationForm.no_surprise_iff`, `TidyR5InnovationForm.innovation_rowR`).
* **The general formula (Theorem W).** Cochrane's recursively defined weights are sums over
  strictly increasing chains of sale fractions (`GeneralFormula.weight_eq_chainSum`). (7.17) is
  an exact identity in every economy whose debt matures by a finite date
  (`GeneralFormula.theoremW_finite`), and with an infinite horizon under a row condition on the
  sale fractions (`GeneralFormula.theoremW`), also with random bounds
  (`TidyR5SeriesExchange.theoremW_rowR'`). `E_t` passes through every absolutely convergent
  series for every `ExpectationSystem`: this is a theorem of the axioms, not a hypothesis
  (`TidyR5SeriesExchange.seriesExchange`). It reduces to (7.6) and to the standard present
  value in the two special cases of §7.4 (`GeneralFormula.special_noSales`,
  `GeneralFormula.special_onePeriod`).
* **When the present-value system determines the price level (settled).** See the next section.
* **Constraints on policy (Theorem P).** For any positive targets `E_0(1/P_j)` consistent with
  the date-0 present-value relation (7.18), the policy (7.19) satisfies every flow and
  present-value relation and achieves the targets (`PolicyConstraints.polOne_achieves`,
  `PolicyConstraints.polOne_flow`, `PolicyConstraints.polOne_presentValue`). The roll-over policy
  (7.20) achieves the same targets with a different debt path
  (`PolicyConstraints.policies_differ`), and every equilibrium satisfies (7.18)
  (`PolicyConstraints.presentValue_zero_nominal`). With nonnegative positions, debt policy cannot
  raise some price levels without lowering others (`PolicyConstraints.qe_tradeoff_strict`); with
  a negative position it can (`PolicyConstraints.qe_negative_position`).
* **Quantitative easing.** (7.22)–(7.24) (`QuantitativeEasing.steady_state`,
  `QuantitativeEasing.pv_iff_723`, `QuantitativeEasing.pv_iff_724`). Given the price path, the
  reserves supporting given QE purchases are unique and explicit
  (`QuantitativeEasing.reserves_formula`); the QE purchases supporting given reserves are unique
  (`QuantitativeEasing.qe_unique`) and exist if and only if a tail condition holds, which bounded
  paths satisfy and which can fail (`QuantitativeEasing.qe_exists`,
  `QuantitativeEasing.qe_exists_necessary`, `QuantitativeEasing.qe_counterexample`). Only the
  total market value of debt matters (`QuantitativeEasing.Irrelevance.maturity_irrelevance`).
  Under uncertainty both directions of the reverse engineering of p. 230 have exact conditions:
  predetermined reserves exist iff the implied reserves are known one period ahead
  (`TidyR5QEUncertainty.reserves_exist_iff`), and date-0 QE purchases exist iff every implied
  purchase is known at date 0 (`TidyR5QEReverse.qe_exists_iff`). Surplus news defeats both: a
  coin-flip surplus shock admits neither for a deterministic path
  (`TidyR5QEUncertainty.coin_no_reserves`, `TidyR5QEReverse.coin_no_qe`).

## The §7.4 uniqueness question, settled

On p. 225 the book writes the present-value relations as an infinite upper-triangular linear
system `Bp = Rs` (7.16) and its solution as `p = B⁻¹Rs`, and then gives the weighted present value
(7.17) as "a pretty formula" for it. The chapter survey flagged this as its one open question
(E7.4): an infinite triangular system can have a nonzero bounded kernel, so it was not clear when
the flow and present-value relations determine the price level at all. Formalisation settles it.
Write `y_t = B_{t−1}^{(t)}/P_t` and `A_t^{(m)} = (B_t^{(m)} − B_{t−1}^{(m)})/B_{m−1}^{(m)}` for
the fraction of the debt due at `m` that is sold at `t` (`GeneralFormula.fracSold`).

1. **A counterexample: the price level is not determined in general.** Let one unit of debt
   mature at every date and `2/β` units be due the next date, `B_{t−1}^{(t)} = 1`,
   `B_{t−1}^{(t+1)} = 2/β` (`GeneralFormula.cxD`), with a constant surplus `s > 0` and
   `0 < β < 1`. Every path `1/P_t = x* + ε(−1/2)^t` with `x* = s/(3(1 − β))` satisfies every flow
   condition and every present-value relation (`GeneralFormula.cx_flow`,
   `GeneralFormula.cx_presentValue`). For `|ε| < x*` the price levels are positive and bounded
   (`GeneralFormula.cx_pos`, `GeneralFormula.cx_bounded`), and different `ε` give different paths
   (`GeneralFormula.cx_ne`). Debt is nonnegative and the transversality condition holds, so
   positivity, boundedness and the present-value relations together do not pin down `P`. The
   weights are `W^{(k)} = (β + 2(−2/β)^k)/(β + 2)`, so `β^kW^{(k)}` does not tend to zero and
   (7.17) diverges (`GeneralFormula.cx_weight`, `GeneralFormula.cx_formula_diverges`).
2. **Sufficient condition (a): no buy-backs.** Suppose the government never buys back debt
   (`B_t^{(m)} ≥ B_{t−1}^{(m)}` for `t < m`), inherited positions are nonnegative and the debt
   coming due is positive (`GeneralFormula.NoBuyback`), surpluses are bounded and `0 < β < 1`.
   Then two positive price-level paths that both satisfy every flow condition and every
   present-value relation coincide, under uncertainty (`GeneralFormula.price_unique_noBuyback`).
   No summability hypothesis on the debt policy is needed: the present-value relations bound the
   real value of maturing debt (`GeneralFormula.bounded_of_presentValue`), and the homogeneous
   system has no nonzero bounded solution because each column of sale fractions sums to at most
   one (`GeneralFormula.NoBuyback.col_le_one`, `GeneralFormula.col_lemma`,
   `GeneralFormula.unique_of_noBuyback`).
   Existence has an exact condition, given predetermined debt and that quotients of known
   variables are known (`PolicyConstraints.DivClosed`). Without buy-backs (7.17) converges and solves the flow system
   with no row condition, because every weight lies in `[0, 1]`
   (`TidyR5NoBuybackExistence.weight_mem_unit`, `TidyR5NoBuybackExistence.formulaW_solves_noBuyback`).
   A positive equilibrium exists if and only if (7.17) is strictly positive at every date and
   state, and it is then `1/P_t = E_t∑_m β^mW_t^{(m)}s_{t+m}/B_{t−1}^{(t)}`
   (`TidyR5NoBuybackExistence.exists_equilibrium_iff`,
   `TidyR5NoBuybackExistence.maturing_eq_formulaW`). Positive bounded surpluses suffice
   (`TidyR5NoBuybackExistence.existsUnique_of_pos_surplus`). No buy-backs alone do not: with one
   unit due at every date, no trading, `s_0 = −1` and `s_t = 1` afterwards, no positive `P_0`
   exists although the date-0 present value of surpluses is positive for `β > 1/2`
   (`TidyR5NoBuybackExistence.cb_no_positive_price`, `TidyR5NoBuybackExistence.cb_pv_pos`).
3. **Sufficient condition (b): the row condition.** Suppose the sale fractions are bounded by a
   deterministic sequence, `|A_t^{(t+j+1)}| ≤ a_j`, with `∑_j β^{j+1}a_j ≤ ρ < 1`
   (`GeneralFormula.RowBound`). Then bounded solutions are unique
   (`GeneralFormula.unique_of_row`, `GeneralFormula.price_unique_row`), (7.17) converges
   absolutely, and it is the price level (`GeneralFormula.theoremW`,
   `GeneralFormula.price_formula`). The bounds may be random and date-dependent, and need not be
   adapted: it suffices that `∑_j β^{j+1}|A_t^{(t+j+1)}(ω)| ≤ ρ < 1` at every date and state
   (`TidyR5RandomRow.RowBoundR`), which is strictly weaker even under perfect foresight
   (`TidyR5RandomRow.sx_not_rowBound`). Then (7.14) has exactly one bounded solution for every
   `ExpectationSystem` (`TidyR5RandomRow.existsUnique_bounded_solution`), and it is (7.17), with
   no interchange hypothesis (`TidyR5SeriesExchange.theoremW_rowR'`,
   `TidyR5SeriesExchange.price_formula_rowR'`).
4. **The criterion.** Given one bounded solution, bounded solutions are unique if and only if the
   homogeneous system `d_t = ∑_j β^{j+1}E_t(A_t^{(t+j+1)}d_{t+j+1})` has no nonzero bounded
   solution (`GeneralFormula.unique_iff_homogeneous`, `GeneralFormula.homogeneous_of_two`).

The counterexample violates both sufficient conditions: it buys back debt every period
(`GeneralFormula.cx_buyback`), and no bound satisfies the row condition, since the row sum is at
least `2 + β` (`GeneralFormula.cx_not_row`). The difference `ε(−1/2)^t` of two of its price paths
is exactly the nonzero bounded homogeneous solution that the criterion rules out. The survey's
candidate condition, nonnegative sale fractions plus absolute summability, is replaced by two
proved conditions that each ask for less: no buy-backs without any summability hypothesis, or
the row condition without any sign restriction on sales. Neither condition is shown to be
necessary.

See the [source map](docs/source-map.md) for the correspondence with the book and
[corrections](docs/corrections.md) for the claims found false and where the Lean statements make
the printed text precise. The main corrections are the confirmed errors of the chapter survey and
those found during formalisation:
* "`p = B⁻¹Rs`" (7.16), p. 225, does not determine the price level in general, and (7.17) can
  diverge; the counterexample and the two sufficient conditions above (E7.4);
* the present-value relation (7.15), p. 225, omits the discount factors `β^j` (E7.2), and the
  matrix display (7.16) starts each row one index too late and also omits `β^{m−t}` (E7.3);
* forward guidance beyond the longest maturity has no effect already for `T ≥ k`, not only for
  `T > k`, p. 214 (E7.6);
* Theorem P, pp. 227–228, needs positive targets known at date 0, positive surpluses and the fact
  that quotients of known variables are known (E7.7); "QE … not possible", p. 228, needs
  nonnegative positions in every maturity (E7.8);
* "a one percent decrease in bond supply gives … a one percentage point decrease in bond price",
  p. 233, has the wrong sign: the bond price rises by about 1% (found during formalisation);
* the reverse engineering of p. 230, "given `M`, solve for `B̃`", can fail: the QE purchases are
  unique when they exist, but exist only under a tail condition (found during formalisation).
  Both directions of p. 230 rely on perfect foresight, the book's own assumption ("I drop `E_0`"):
  under uncertainty reserves exist iff the implied reserves are known one period ahead, and QE
  purchases fixed at date 0 exist iff every implied purchase is known at date 0, so surplus news
  defeats both (a precision, not an error);
* the comparative statics of §7.1, pp. 213–214, hold for a rate path known at date 0 but fail for
  a state-contingent one: a higher expected rate path can raise `P_0`, and an earlier
  announcement can give the higher price level (a precision: the book's §7.1 is deterministic),
  also with the flow conditions imposed at every date under the rollover policy;
* the continuous-time formula of p. 561 holds verbatim under uncertainty for a known rate path,
  announced at any date, but for a future rate revealed as news, finitely or continuously
  valued, it is not the formula at the expected rate (an extension: the book derives p. 561 for
  a known path).

In addition, the labels (7.14) and (7.15) are swapped in the text (E7.1), the innovation display
of p. 224 mixes the dates `0` and `t` and is corrected at a general date (E7.9), the "25%" drop of
p. 560 is about 24.3% in discrete time (E7.11), and the reference to (1.67) on p. 592 should be to
(1.66) (E7.10). An earlier version of this README listed existence of an equilibrium under no
buy-backs alone as open; it is false, and the exact condition replaces it (see the §7.4 section
above and the last section of the corrections). It also said that the strict sign rule of
§A1.14 with random debt needs uniform positive lower bounds because an abstract
`ExpectationSystem` need not be strictly positive; that premise is false
(`TidyR6StrictSignRule.E_pos_iff`), and the exact condition is positive conditional probability
of a larger sale. It also listed the state-contingent guidance counterexamples as resting on the
date-0 valuation alone; they survive with the flow conditions at every date. It also said
that by the project's conventions continuous time is deterministic, with no stochastic calculus;
the continuous-time formula is now proved under Brownian uncertainty. It also said that the
interchange `E∫ = ∫E` was stated at date 0 only, with trivial date-0 information in the
examples, and that none was proved for the surplus side; both interchanges are now proved at any
date `a`, and the examples at `a > 0` have nontrivial date-`a` information. It also listed a
continuous-valued rate after the news date and positivity of `Λ` for `κ ≠ 0` as not
formalised; the first is proved at date 0 and the second for known-rate instances.

Not formalised:
* §7.7, the U.S. maturity structure (pp. 234–236), and Figures 7.6–7.7, which are data. The other
  figures are illustrations; the formulas behind them are formalised, and the Figure 7.1
  calibration numbers are checked (`ForwardGuidance.fgJump_calibration`);
* the discursive passages: the run, rollover-crisis and default narrative of §7.2.2 (pp. 219–220,
  only the backward recursion and its monotonicity are theorems), the remarks after Theorem W on
  focusing on interest-rate targets (p. 226), the precommitment and empirical-QE discussion of
  §7.6.2 (pp. 232–234) and the summary §7.6.3;
* Theorem W with an infinite horizon under neither the row condition nor no buy-backs: it is false
  in general (the counterexample above);
* for the continuous-time formula of §A1.2.1 (p. 561) under uncertainty: a continuous-valued
  random rate after the news date is covered at the announcement date 0 only (any bounded
  jointly measurable rate, `TidyR9GuidanceRandomRate.RateSDF`, an Itô process via
  `TidyR9ItoFormulaVariants.itoProcess_exp`), with no date-`a` version; after the news date `Λ`
  has no diffusion there (with one, bond prices need a change of measure); the Jensen
  comparison is unconditional (the instance has trivial `𝓕_0`), with no conditional Jensen at
  `a > 0`, and is strict at some maturity `j₀ > T` only (existential); in the instance
  `ī + c sin W` the covariance term is zero, and no continuous-rate instance with a nonzero
  covariance term is constructed; adaptedness of `∫_T^u i`
  (`TidyR9GuidanceRandomRate.stronglyMeasurable_integral_adapted`) needs continuous paths for
  every `ω`. Otherwise the rates are known piecewise and take finitely many values; the diffusion of `Λ`
  need not be bounded (`TidyR10GuidanceSDFMS.SDFPieceMS`), but such a piece cannot yet be
  restricted to a sub-interval (adaptedness of `Λ_{s'}` only a.s.), and the deflated form used by
  `TidyR10GuidanceFixedNoise.not_bounded_of_fixed_noise` is assumed rather than derived from
  `dΛ = −rΛdt + HdW` (it needs an a.s. product rule for Itô processes with unbounded
  coefficients); after the news date the news economy has no diffusion.
  The general results do not use positivity: they hold where `Λ_a ≠ 0`.
  The Jensen and covariance counterexamples are at date 0, where information is trivial
  (`TidyR7GuidanceItoCex.bmF_zero`); at `a > 0` the news-corrected jump is proved
  (`TidyR8GuidanceDateTBM.bm_random_jump_at`) but not shown to depend on the state, which needs
  the conditional law of `W_{a+τ}` given `𝓕_a`, so the state dependence at `a > 0` is shown
  through the price level only. The surplus interchange assumes a jointly measurable version of
  `E_a[s_{a+j}]` (`TidyR8SurplusInterchange.pvSurplusAt_interchange`; without one the right-hand
  side is not defined, and its test-set form `TidyR8SurplusInterchange.setIntegral_pvSurplusAt`
  needs none); the existence of such a version in general is not proved;
* for state-contingent guidance, the counterexamples with the flow conditions at every date are
  proved under one fully specified debt policy, the rollover policy `TidyR6GuidanceFlows.rollD`;
  that is enough to refute the book's claims, but the full equilibria under other debt policies
  are not characterised.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Determinacy](LongTermDebtDynamics/Determinacy.lean) | 23 | The Schur–Cohn condition for `2 × 2` matrices (shared core, restated from the earlier projects) |
| [Expectations](LongTermDebtDynamics/Expectations.lean) | 20 | Rational expectations as an `ExpectationSystem`; bounded adapted processes; forward series; the pull-out property (shared core) |
| [ExpectationsFiniteTree](LongTermDebtDynamics/ExpectationsFiniteTree.lean) | 21 | A finite event tree satisfies the expectation axioms and pull-out; coin-flip examples (shared core) |
| [ForwardSolution](LongTermDebtDynamics/ForwardSolution.lean) | 44 | The forward solution of `z_t = a E_t z_{t+1} + u_t` (shared core, restated from the Woodford Chapter 2 and 3 projects) |
| [MaturityStructure](LongTermDebtDynamics/MaturityStructure.lean) | 15 | Pp. 212–213, 216: debt arrays, predetermined debt, bond prices, (3.2)/(3.3) recalled, the flow condition (7.1)/(7.4), the present-value relation (7.2)/(7.5), and flow plus transversality iff present value |
| [ForwardGuidance](LongTermDebtDynamics/ForwardGuidance.lean) | 37 | §7.1, (7.3), and §A1.2.1: forward-guidance bond prices and the price path, `T ≥ k` sharp, monotonicity in the horizon, the discrete and continuous closed forms with comparative statics, the Figure 7.1 calibration, the perpetuity ratio, steady-state sales |
| [MaturingDebt](LongTermDebtDynamics/MaturingDebt.lean) | 14 | §§7.2.1–7.2.2, (7.6)–(7.7): no sales and the buffer, one-period debt, the backward-induction recursion and fear of future surpluses |
| [BondSales](LongTermDebtDynamics/BondSales.lean) | 15 | §§7.3–7.3.2, (7.8)–(7.13): sales at date 0 only, the dilution formula, no outstanding debt, bond-price targets and unit elasticity, sales with outstanding debt, offsetting a surplus shock |
| [FutureSales](LongTermDebtDynamics/FutureSales.lean) | 18 | §7.3.3 and §A1.14, (1.63)–(1.68): the three-period economy, symmetry and interaction effects, the sign of the effect of expected sales on `P_0` |
| [GeneralFormula](LongTermDebtDynamics/GeneralFormula.lean) | 52 | §7.4, (7.14)–(7.17): the weights and their chain-sum form, Theorem W (finite and infinite horizon), uniqueness without buy-backs and under the row condition, the homogeneous-system criterion, the special cases, (7.15) and (7.16) corrected, the non-uniqueness counterexample |
| [PolicyConstraints](LongTermDebtDynamics/PolicyConstraints.lean) | 29 | §7.5, (7.18)–(7.21): Theorem P with the policies (7.19) and (7.20), one-period debt, the QE trade-off and its sign hypothesis, offsetting a fiscal shock, the end-of-period value of debt |
| [QuantitativeEasing](LongTermDebtDynamics/QuantitativeEasing.lean) | 17 | §7.6, (7.22)–(7.24): the geometric steady state, reverse engineering of reserves and of QE purchases (uniqueness, existence and its failure), maturity-structure irrelevance, strong QE |
| [TidyR5Pathwise](LongTermDebtDynamics/TidyR5Pathwise.lean) | 7 | §7.4, (7.14)/(7.17): the pathwise weighted present value solves the flow system state by state; (7.17) solves it given the interchanges |
| [TidyR5NoBuybackExistence](LongTermDebtDynamics/TidyR5NoBuybackExistence.lean) | 17 | §7.4: without buy-backs the weights lie in `[0, 1]` and (7.17) solves the flow system; a positive equilibrium exists iff (7.17) > 0 everywhere; positive surpluses suffice; no buy-backs alone do not (counterexample) |
| [TidyR5RandomRow](LongTermDebtDynamics/TidyR5RandomRow.lean) | 23 | §7.4: the row condition with random bounds; existence and uniqueness of the bounded solution for every expectation system; Theorem W given `SeriesExchange`; strictly weaker than deterministic bounds |
| [TidyR5FutureSalesRandom](LongTermDebtDynamics/TidyR5FutureSalesRandom.lean) | 17 | §A1.14, (1.63)–(1.68): random debt and state-contingent future sales; the derivative of `1/P_0`, the sign rule, (1.64) |
| [TidyR5GuidanceUncertainty](LongTermDebtDynamics/TidyR5GuidanceUncertainty.lean) | 14 | §7.1, (7.3), and §A1.2.1 (discrete) under uncertainty with a rate path known at date 0: bond prices, the expected path, the comparative statics and the jump, state by state |
| [TidyR5QEUncertainty](LongTermDebtDynamics/TidyR5QEUncertainty.lean) | 8 | §7.6.1 under uncertainty, "given `B̃`, find `M`": reserves exist iff known one period ahead; the innovation form; surplus news defeats a deterministic path |
| [TidyR5SeriesExchange](LongTermDebtDynamics/TidyR5SeriesExchange.lean) | 10 | §7.4: `E_t` passes through absolutely convergent series for every expectation system; Theorem W with random bounds and no interchange hypothesis |
| [TidyR5InnovationForm](LongTermDebtDynamics/TidyR5InnovationForm.lean) | 7 | §7.3.2, (7.12), p. 224: the dilution formula and its innovation form at every date (E7.9 corrected); the general-policy innovation form |
| [TidyR5QEReverse](LongTermDebtDynamics/TidyR5QEReverse.lean) | 7 | §7.6.1 under uncertainty, "given `M`, find `B̃`": uniqueness, the exact existence condition, the coin-flip counterexample |
| [TidyR5RandomGuidance](LongTermDebtDynamics/TidyR5RandomGuidance.lean) | 18 | §7.1 with a state-contingent rate path: the covariance decomposition of bond prices, what survives, and the counterexample to "a rate rise lowers `P_0`" |
| [TidyR5RandomHorizon](LongTermDebtDynamics/TidyR5RandomHorizon.lean) | 5 | §7.1, p. 213: the counterexample to monotonicity in the horizon and to the immediate-rise comparison for state-contingent guidance |
| [TidyR6StrictSignRule](LongTermDebtDynamics/TidyR6StrictSignRule.lean) | 18 | §A1.14.2, p. 592, (1.65)–(1.66): every expectation system is strictly positive on events of positive conditional probability; the exact strict sign rule with random debt and no uniform bounds; the zero-probability counterexample |
| [TidyR6StrictSignMeasure](LongTermDebtDynamics/TidyR6StrictSignMeasure.lean) | 12 | §A1.14.2, p. 592, on a probability space with `condExp`: strict positivity of conditional expectations, (1.66) printed and pulled out, the strict sign rule almost surely, equilibrium prices from the flow conditions |
| [TidyR6GuidanceFlows](LongTermDebtDynamics/TidyR6GuidanceFlows.lean) | 17 | §7.1, (7.1)–(7.3): full equilibria under the rollover debt policy, `P_0` unique; both state-contingent guidance counterexamples survive with the flow conditions at every date |
| [TidyR7BrownianSchauder](LongTermDebtDynamics/TidyR7BrownianSchauder.lean) | 53 | Copied from Monetarism (tool for §A1.2.1; originally from the Meyn–Tweedie project): the Lévy–Ciesielski construction on `[0,1]`, Schauder functions, the covariance identity `Σ_m S_m(s)S_m(t) = min s t`, uniform convergence almost surely to a path continuous for every `ω` |
| [TidyR7BrownianUnit](LongTermDebtDynamics/TidyR7BrownianUnit.lean) | 13 | Copied from Monetarism (tool; originally from the Meyn–Tweedie project): Brownian motion on `[0,1]`, its finite-dimensional laws, `B(t) ~ N(0, t)`, `Cov(B s, B t) = min s t` |
| [TidyR7BrownianExist](LongTermDebtDynamics/TidyR7BrownianExist.lean) | 17 | Copied from Monetarism (tool): a Brownian motion on `[0, ∞)` exists, with every path continuous (`TidyR7BrownianExist.bmPath`) |
| [TidyR7BrownianTools](LongTermDebtDynamics/TidyR7BrownianTools.lean) | 25 | Copied from Monetarism (tool): moments of increments of a pre-Brownian motion, the natural filtration, increments independent of the past, martingales; the bridge to the index `ℝ` |
| [TidyR7StieltjesIntegral](LongTermDebtDynamics/TidyR7StieltjesIntegral.lean) | 44 | Copied from Monetarism (tool): the Riemann–Stieltjes integral `∫_a^b f dg` from Mathlib's Lebesgue–Stieltjes vector measure, its atoms, linearity, bound and additivity |
| [TidyR7StieltjesSums](LongTermDebtDynamics/TidyR7StieltjesSums.lean) | 34 | Copied from Monetarism (tool): partitions, convergence of left-point Riemann–Stieltjes sums, the vanishing cross sum, dyadic partitions |
| [TidyR7BrownianQV](LongTermDebtDynamics/TidyR7BrownianQV.lean) | 48 | Copied from Monetarism (tool): the quadratic variation of a pre-Brownian motion along partitions, in `L²`, in probability and a.s. along dyadic partitions; admissible filtrations |
| [TidyR7StieltjesVariation](LongTermDebtDynamics/TidyR7StieltjesVariation.lean) | 21 | Copied from Monetarism (tool): the variation of a right-continuous path over a countable set; measurability of the variation in `ω` |
| [TidyR7CondDominated](LongTermDebtDynamics/TidyR7CondDominated.lean) | 14 | Copied from Monetarism (tool): conditional dominated convergence almost surely; the measurable path supremum; partition sequences with mesh → 0 |
| [TidyR7ItoL2](LongTermDebtDynamics/TidyR7ItoL2.lean) | 20 | Copied from Monetarism (tool): mean-square convergence, completeness of `L²` with adapted limits, `L²` and a.s. limits agree |
| [TidyR7ItoSums](LongTermDebtDynamics/TidyR7ItoSums.lean) | 44 | Copied from Monetarism (tool): elementary integrals, left-point sums, the discrete Itô isometry and the Cauchy estimate |
| [TidyR7ItoIntegral](LongTermDebtDynamics/TidyR7ItoIntegral.lean) | 32 | Copied from Monetarism (tool): the Itô integral `∫ H dW` as an adapted mean-square limit, the Itô isometry, linearity, additivity, the martingale property |
| [TidyR7StieltjesCalculus](LongTermDebtDynamics/TidyR7StieltjesCalculus.lean) | 11 | Copied from Monetarism (tool): the partition identity for products, integration by parts, measurability of pathwise integrals |
| [TidyR7ItoBridge](LongTermDebtDynamics/TidyR7ItoBridge.lean) | 16 | Copied from Monetarism (tool): for bounded-variation integrands the Itô integral is the pathwise integral by parts; Wiener integrals and their isometry; `∫ W dW` |
| [TidyR7ItoUnbounded](LongTermDebtDynamics/TidyR7ItoUnbounded.lean) | 23 | Copied from Monetarism (tool): mean-square continuous integrands without a bound, existence of `∫ G dW` along any partitions, `E_r ∫_r^t G dW = 0` |
| [TidyR7ItoProducts](LongTermDebtDynamics/TidyR7ItoProducts.lean) | 19 | Copied from Monetarism (tool): products `X·K` with bounded admissible `K`, `∫ ZK dW = Z∫ K dW` for `Z` known at the start, the time integral in mean square |
| [TidyR7ItoProcess](LongTermDebtDynamics/TidyR7ItoProcess.lean) | 18 | Copied from Monetarism (tool): Itô processes `X_s + ∫ a dr + ∫ H dW`, their increments and mean-square modulus, Itô processes as integrands |
| [TidyR7ProductStep](LongTermDebtDynamics/TidyR7ProductStep.lean) | 35 | Copied from Monetarism (tool): the pathwise and discrete product identities and the product step in expectation form for bounded-variation `B` and `Λ/P` = bounded-variation part + martingale |
| [TidyR7ItoCovariation](LongTermDebtDynamics/TidyR7ItoCovariation.lean) | 14 | Copied from Monetarism (tool): `Σ X_iΔY_i → ∫ X b du + ∫ X K dW` in `L²`, the bracket `Σ ΔX_iΔY_i → ∫ HK du` in `L¹` |
| [TidyR7ItoProductRule](LongTermDebtDynamics/TidyR7ItoProductRule.lean) | 22 | Copied from Monetarism (tool): Itô's product rule with covariation (a.s., conditional, expected-increment form), Itô's formula for `x²`, `W` and the clock as Itô processes |
| [TidyR7GuidanceSDF](LongTermDebtDynamics/TidyR7GuidanceSDF.lean) | 6 | §A1.2.1, pp. 559–561, under uncertainty: the nominal discount factor `dΛ = −cΛ dt + H dW` on a piece with a rate known at its start; `E_s∫ = ∫E_s` on test sets; `E_sΛ_u = e^{−c(u−s)}Λ_s` whatever the diffusion |
| [TidyR7GuidanceItoValuation](LongTermDebtDynamics/TidyR7GuidanceItoValuation.lean) | 11 | §A1.2.1, p. 561, under uncertainty: bond prices under the announcement, the interchange `E_0∫_0^∞ = ∫_0^∞E_0`, the continuous formula verbatim state by state; with the future rate revealed at `T`, the corrected formula under the `T`-forward measure |
| [TidyR7GuidanceItoBM](LongTermDebtDynamics/TidyR7GuidanceItoBM.lean) | 21 | §A1.2.1, p. 561: the model economy `Λ_t = e^{−rt}(1 + κW_t)` on the constructed Brownian motion, its SDE by the product rule, the hypotheses verified, genuine randomness, non-vacuity of the verbatim formula |
| [TidyR7GuidanceItoCex](LongTermDebtDynamics/TidyR7GuidanceItoCex.lean) | 23 | §A1.2.1, p. 561, a future rate revealed as news at `T`: the jump in closed form, strict convexity of the jump in the rate, the Jensen and covariance corrections, the headline counterexample to the expected-rate reading |
| [TidyR7GuidanceItoLinks](LongTermDebtDynamics/TidyR7GuidanceItoLinks.lean) | 4 | §A1.2.1, pp. 560–561: with no noise the deterministic formula path by path; the discrete formula of p. 560 converges to the continuous one |
| [TidyR8GuidanceDateT](LongTermDebtDynamics/TidyR8GuidanceDateT.lean) | 13 | §A1.2.1, pp. 559–561, under uncertainty, announced at any date `a ≥ 0` under a general filtration: the valuation at `a` in the book's form `∫_a^∞`, bond prices, the interchange `E_a∫ = ∫E_a` for the debt, the formula of p. 561 verbatim at `a` and its news correction; `a = 0` is the date-0 setting |
| [TidyR8SurplusInterchange](LongTermDebtDynamics/TidyR8SurplusInterchange.lean) | 6 | §A1.2.1, p. 559, under uncertainty: the surplus side `E_a∫_0^∞e^{−rj}s_{a+j} dj = ∫_0^∞e^{−rj}E_a[s_{a+j}] dj`, on test sets and a.s. for a jointly measurable version; the valuation equation and the price level at `a` with both sides interchanged |
| [TidyR8GuidanceDateTBM](LongTermDebtDynamics/TidyR8GuidanceDateTBM.lean) | 15 | §A1.2.1, pp. 559–561, at a date `a > 0` on the constructed Brownian motion: the model economy from `a`, random surpluses `s̄ + σW_j`, the date-`a` debt value and present value of surpluses depending on `W_a`, non-vacuity of the date-`a` formula and of its news correction |
| [TidyR7ItoBondStep](LongTermDebtDynamics/TidyR7ItoBondStep.lean) | 15 | Copied from Monetarism (tool for Itô's formula): the product step for Itô bonds and Itô `Λ/P` with the bracket, the bracket-free step iff `E_s∫σ_Bσ_X du = 0`, linearity of the mean-square time integral |
| [TidyR9ExpMartingale](LongTermDebtDynamics/TidyR9ExpMartingale.lean) | 3 | Copied from Monetarism: the lognormal discount factor `exp(σW − σ²t/2)` has mean one and is a martingale, `E_s[Λ_t/Λ_s] = 1`; on the constructed motion |
| [TidyR9ItoTaylor](LongTermDebtDynamics/TidyR9ItoTaylor.lean) | 4 | Copied from Monetarism (tool for Itô's formula): Taylor bounds with second-order remainder in space and first-order in time, Lipschitz from a bounded derivative, the uniform estimate along a continuous path |
| [TidyR9ItoPathSums](LongTermDebtDynamics/TidyR9ItoPathSums.lean) | 6 | Copied from Monetarism (tool for Itô's formula): the exact partition identity for `f(t, x_t)`, the time sum and its limit `∫ f_t du`, the Taylor remainder `o(Σ(Δx)²)` |
| [TidyR9ItoWeightedBracket](LongTermDebtDynamics/TidyR9ItoWeightedBracket.lean) | 5 | Copied from Monetarism (tool for Itô's formula): the weighted bracket `Σ G_iΔX_iΔY_i → ∫ GHK du` in `L¹` for a bounded adapted weight with a.s. continuous paths |
| [TidyR9ItoFormula](LongTermDebtDynamics/TidyR9ItoFormula.lean) | 16 | Copied from Monetarism (tool): Itô's formula with time dependence and for `f ∈ C²` with `f''` bounded, `f(X)` as an Itô process, the conditional form, `x²` recovered, `sin W` on the constructed motion |
| [TidyR9ItoFormulaVariants](LongTermDebtDynamics/TidyR9ItoFormulaVariants.lean) | 17 | Copied from Monetarism (tool): localisation to `[s, t]`, `f(X)` with `f'` bounded on the range, `f(u, X_u)` and discounting `e^{−ru}g(X)` as Itô processes, `1/X` for `X ≥ c > 0` and `exp X` for `\|X\| ≤ M` |
| [TidyR9GuidancePositiveBM](LongTermDebtDynamics/TidyR9GuidancePositiveBM.lean) | 18 | §A1.2.1, p. 561: a positive diffusive discount factor with a known rate, `Λ_t = e^{−rt}(1 + κe^{t/2} sin W_t)`, its SDE by Itô's formula, positivity for `\|κ\|e^{T/2} < 1` and its sharpness; the date-0 and date-`a` formulas with `Λ, Λ' > 0` |
| [TidyR9GuidanceRandomRate](LongTermDebtDynamics/TidyR9GuidanceRandomRate.lean) | 32 | §A1.2.1, pp. 559–561, under uncertainty with a continuous-valued random rate after the news date: bond prices `E_T[exp(−∫ i)]`, the debt value and the corrected jump under the `T`-forward measure, the book's formula for a constant rate, the covariance decomposition, Jensen, `i` as the short rate |
| [TidyR9GuidanceRandomRateBM](LongTermDebtDynamics/TidyR9GuidanceRandomRateBM.lean) | 15 | §A1.2.1, p. 561: the rate `ī + c sin W_u` on the constructed Brownian motion, an Itô process with mean `ī`; the hypotheses verified, genuine randomness, bond prices, and the headline: the formula at the expected rate strictly understates the jump with `Λ > 0` |
| [TidyR10GuidanceSDFMS](LongTermDebtDynamics/TidyR10GuidanceSDFMS.lean) | 8 | §A1.2.1, pp. 559–561: discount-factor pieces with a known rate and a mean-square continuous (unbounded) diffusion; `E_sΛ_u = e^{−c(u−s)}Λ_s`; Itô processes with unbounded coefficients are pieces |
| [TidyR10GuidanceDateTMS](LongTermDebtDynamics/TidyR10GuidanceDateTMS.lean) | 12 | §A1.2.1, p. 561: the formula at date 0 and at date `a`, and the random-rate correction, for unbounded diffusions |
| [TidyR10GuidanceGBM](LongTermDebtDynamics/TidyR10GuidanceGBM.lean) | 23 | §A1.2.1, p. 561: the geometric Brownian discount factor, positive for every `σ`, outside the bounded class; the book's jump at date 0 and date `a`; state-dependent debt value at `a > 0` |
| [TidyR10GuidanceGBMNews](LongTermDebtDynamics/TidyR10GuidanceGBMNews.lean) | 33 | §A1.2.1, p. 561: the `κ ≠ 0` covariance counterexample with `Λ, Λ' > 0`; Jensen |
| [TidyR10GuidanceFixedNoise](LongTermDebtDynamics/TidyR10GuidanceFixedNoise.lean) | 15 | §A1.2.1, p. 561: "fixed-size noise forces a random rate" false as stated (geometric Brownian motion); the correct form with a bounded deflated factor; `c + sin W` has a deterministic rate on no interval |
| [TidyR10DoobDiscrete](LongTermDebtDynamics/TidyR10DoobDiscrete.lean) | 18 | Copied from the Monetarism project (tool): the running maximum and Doob's `L²` maximal inequality in discrete time |
| [TidyR10DoobContinuous](LongTermDebtDynamics/TidyR10DoobContinuous.lean) | 11 | Copied from the Monetarism project (tool): Doob's `L²` inequality for the path supremum of a right-continuous martingale |
| [TidyR7ItoContinuity](LongTermDebtDynamics/TidyR7ItoContinuity.lean) | 16 | Copied from the Monetarism project (tool): Kolmogorov's maximal inequality; continuity of the Itô integral in its upper limit |
| [TidyR8MonetarismItoDom](LongTermDebtDynamics/TidyR8MonetarismItoDom.lean) | 4 | Copied from the Monetarism project (tool): Itô-integral tools for mean-square integrands (additivity over intervals) |
| [TidyR10DoobIto](LongTermDebtDynamics/TidyR10DoobIto.lean) | 9 | Copied from the Monetarism project (tool): Doob's inequality for Itô integrals and Brownian motion |
| [TidyR10DoobVersion](LongTermDebtDynamics/TidyR10DoobVersion.lean) | 7 | Copied from the Monetarism project (tool): an a.s.-continuous version of the Itô integral process |
| [TidyR10DoobAugment](LongTermDebtDynamics/TidyR10DoobAugment.lean) | 9 | Copied from the Monetarism project (tool): the augmented filtration and adaptedness of versions |
| [TidyR7BrownianVariation](LongTermDebtDynamics/TidyR7BrownianVariation.lean) | 17 | Copied from the Monetarism project (tool): bounded-variation paths have zero quadratic variation; Brownian paths have infinite variation |
| [TidyR10DoobProductStep](LongTermDebtDynamics/TidyR10DoobProductStep.lean) | 12 | Copied from the Monetarism project (tool): the product step with `M = W` and `∫K dW` |
| [TidyR10DoobFubini](LongTermDebtDynamics/TidyR10DoobFubini.lean) | 6 | Copied from the Monetarism project (tool): the Fubini form of the Itô isometry |
| [TidyR10DoobMSVersion](LongTermDebtDynamics/TidyR10DoobMSVersion.lean) | 7 | Copied from the Monetarism project (tool): adapted continuous versions for mean-square integrands |
| [TidyR12SDETools](LongTermDebtDynamics/TidyR12SDETools.lean) | 13 | Copied from the Monetarism project (tool): tools for SDEs: additivity and linearity of the time integral and of Riemann sums |
| [TidyR12SDEProcess](LongTermDebtDynamics/TidyR12SDEProcess.lean) | 6 | Copied from the Monetarism project (tool): Itô processes with mean-square (unbounded) coefficients, `ItoProcessMS` |
| [TidyR12SDEPicard](LongTermDebtDynamics/TidyR12SDEPicard.lean) | 16 | Copied from the Monetarism project (tool): Picard iteration for Lipschitz SDEs |
| [TidyR12SDEExist](LongTermDebtDynamics/TidyR12SDEExist.lean) | 13 | Copied from the Monetarism project (tool): existence and uniqueness for Lipschitz SDEs |
| [TidyR12SDEGauss](LongTermDebtDynamics/TidyR12SDEGauss.lean) | 19 | Copied from the Monetarism project (tool): moments of Brownian increments: the moment generating function, conditional moments |
| [TidyR12SDEGBM](LongTermDebtDynamics/TidyR12SDEGBM.lean) | 24 | Copied from the Monetarism project (tool): geometric Brownian motion as the SDE solution and an `ItoProcessMS` |
| [TidyR12SDEBracket](LongTermDebtDynamics/TidyR12SDEBracket.lean) | 8 | Copied from the Monetarism project (tool): Itô integrals of constant `𝓕_a`-measurable integrands and the bracket of `ItoProcessMS` with an Itô process |
| [TidyR12SDEProductRule](LongTermDebtDynamics/TidyR12SDEProductRule.lean) | 6 | Copied from the Monetarism project (tool): the conditional product rule for `ItoProcessMS` times a bounded Itô process |
| [TidyR12SDEVersion](LongTermDebtDynamics/TidyR12SDEVersion.lean) | 11 | Copied from the Monetarism project (tool): adapted continuous versions of `ItoProcessMS` |

## Modelling conventions

* **Debt arrays and dates.** Dates are natural numbers. `D t m` is the face value of debt due at
  date `m` that is outstanding at the start of date `t`, the book's `B_{t−1}^{(m)}`. So the
  inherited structure `B_{−1}^{(m)}` is `D 0 m`, the end-of-period stock `B_t^{(m)}` is
  `D (t + 1) m`, and sales are `D (t + 1) m − D t m` (`MaturityStructure.sales`). Debt is
  predetermined: `D 0 m` is known at date 0 and `D (t + 1) m` at date `t`
  (`MaturityStructure.Predetermined`).
* **The price variable.** As Cochrane recommends, the primitive variable is `x_t = 1/P_t`, so
  every system is linear. Where `P` itself appears, `P_t x_t = 1` is a hypothesis. Bond prices
  are risk-neutral, `Q_t^{(t+j)} = β^j E_t(P_t/P_{t+j})` (`MaturityStructure.bondPrice`).
* **Expectations.** Random variables are `Ω → ℝ` under an arbitrary `ExpectationSystem`; results
  that move known quantities through `E_t` assume `ExpectationSystem.PullOut`. A variable is known
  at `t` when `E_t x = x`, and a process is adapted when it is known at every date
  (`ExpectationSystem.Adapted`). The policy (7.19) divides known variables, so Theorem P also
  assumes `PolicyConstraints.DivClosed`, proved for perfect foresight and for every finite event
  tree (`PolicyConstraints.perfectForesight_divClosed`, `PolicyConstraints.finiteTree_divClosed`).
  In the chapter modules forward guidance (§7.1, §A1.2.1), §7.6.1 and strong QE are
  deterministic, as in the book; the counterexample and the printed (7.15) are under perfect
  foresight (`perfectForesight`). The fourteen further modules redo forward guidance (except the
  continuous-time formula), §7.6.1 and §A1.14 with random surpluses, price levels and debt, and
  their counterexamples live on a finite coin-flip tree. The five continuous-time guidance
  modules, the three date-`a` modules (`TidyR8SurplusInterchange` needs only a filtration) and
  the three random-rate and positive-`Λ` modules work on a probability space with a Brownian
  motion and a filtration for which it is a Brownian motion, with `E_t` Mathlib's conditional expectation and statements almost surely;
  their examples live on the constructed motion `TidyR7BrownianExist.bmPath` with its natural
  filtration. `TidyR6StrictSignMeasure` restates the
  §A1.14 sign rule on a probability space, with `E_0` Mathlib's conditional expectation and
  statements almost surely.
  `E_t` passes through every absolutely convergent series, for every `ExpectationSystem`
  (`TidyR5SeriesExchange.seriesExchange`), because `E_t` is linear and monotone on unbounded
  random variables too; no countable-additivity hypothesis is needed.
* **Infinite sums.** Every infinite sum is a genuine `HasSum` or `tsum` with an explicit
  summability or domination hypothesis (`MaturityStructure.DebtDominated`), never a junk value.
  The continuous-time formula of §A1.2.1 is an improper integral on `(0, ∞)`.
* **Equilibrium and uniqueness.** There is no single equilibrium structure. A price path is
  checked against the flow condition at every date (`MaturityStructure.RealFlow`) and, where
  stated, the present-value relation at every date (`MaturityStructure.PresentValue`). In §7.4
  the flow conditions are the maturing-debt system for `y_t = B_{t−1}^{(t)}/P_t`
  (`GeneralFormula.MaturingSystem`, `GeneralFormula.realFlow_iff_maturingSystem`). "The price
  level is determined" means that two adapted paths satisfying these conditions coincide, among
  positive paths (no buy-backs) or among paths with bounded real maturing debt (row condition).
  For state-contingent guidance, a full equilibrium (`TidyR6GuidanceFlows.FullEqm`) imposes the
  Fisher relations, (7.1) and (7.2) at every date under a given debt policy.
* **Explicit hypotheses.** Hypotheses the book leaves implicit are stated in each theorem:
  `0 ≤ β < 1` (`0 < β < 1` for uniqueness without buy-backs), bounded surpluses, nonzero debt
  coming due wherever the book divides by it, `B_0^{(j)} ≠ 0` in (7.12), each sale fraction
  `A_t^{(t+j+1)}` known at `t + j` in Theorem W, `−1 < r < i` and `0 ≤ ω < 1 + r` for forward
  guidance, and the positivity conditions of Theorem P (`PolicyConstraints.Targets`).

## Relation to the Woodford and Galí projects

The shared core (`Determinacy`, `Expectations`, `ExpectationsFiniteTree`, `ForwardSolution`) is
restated from the Woodford projects (the first three from `Woodford/ReturnOfMonetaryRules`,
`ForwardSolution` from the Woodford Chapter 2 and 3 projects), so the project builds on its own.
Nothing is imported from those projects. The chapter modules use only part of the core:
`ExpectationSystem`, `ExpectationSystem.PullOut`, `ExpectationSystem.Adapted`,
`ExpectationSystem.E_E_self`, `ForwardSolution.E_of_known` and `ForwardSolution.E_tsum_dom`
throughout, `perfectForesight` for the counterexample, and the finite event tree
(`ExpectationsFiniteTree.FiniteTree.toExpectationSystem_E`) for
`PolicyConstraints.finiteTree_divClosed`; the further modules also use the finite event tree for
their coin-flip counterexamples. `Determinacy` and the forward-series theory are carried
for the later Cochrane projects.

No Woodford or Galí result is restated in a chapter module, and there is no link module. Three
correspondences are recorded here without a link theorem:
* `MaturityStructure.flow_tvc_iff_presentValue` is the long-debt analogue of Woodford's
  equivalence of the intertemporal budget constraint with the flow constraints plus
  transversality (Chapter 2, `PriceLevelDetermination`, `ibc_eq_iff_flow_eq_and_tvc`). It is
  proved directly for the maturity structure, not restated;
* the uniqueness argument under the row condition (`GeneralFormula.unique_of_row`) is the
  infinite-system version of the contraction argument behind `ForwardSolution.existsUnique_bounded`
  (`|a| < 1`), and the counterexample's kernel `(−1/2)^t` is a bounded homogeneous solution of the
  same kind as `ForwardSolution.sunspotFamily` for `|a| > 1`;
* within the Cochrane projects, one-period debt connects the chapter to the earlier valuation
  equations: the last two steps of the backward induction (`MaturingDebt.oneperiod_two_period`)
  are the two-period valuation of Chapter 1 (`TwoPeriodModel`), and pure roll-over
  (`GeneralFormula.special_onePeriod`) gives the standard present value of Chapter 2
  (`IntertemporalModel`). Both are proved here for the maturity structure, not imported.

## Build and verify

```sh
lake exe cache get
lake build
python3 scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
