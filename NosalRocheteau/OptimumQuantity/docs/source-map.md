# Source map: Nosal and Rocheteau (2011), Chapter 6, The Optimum Quantity of Money

Every numbered equation and precise claim of Chapter 6 (pp. 127–160), with the Lean statement. Book
pages; Lean names relative to the namespace `NosalRocheteau.OptimumQuantity`. Results from the two
core projects (`NREnvironment`, `NRMoneyInEquilibrium`: money demand `q(i)`, `z(i)`, the
bargaining protocols, Walrasian pricing and competitive posting) are reused, not restated.
Departures from the printed text are in [corrections.md](corrections.md).

## §6.1 The Friedman rule, (6.1)–(6.8), pp. 129–132 (FriedmanRule)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 130 | `T = (γ−1)φM`; `φ_t = γφ_{t+1}` in a steady state | `FriedmanRule.transfer`, `FriedmanRule.transfer_eq`, `FriedmanRule.phi_eq_of_steady`, `FriedmanRule.return_eq_of_steady` |
| p. 130, eqs. (6.1)–(6.5) | the CM objective (6.4); DM value | `FriedmanRule.cm_objective_eq`, `FriedmanRule.dm_value_eq` |
| p. 131, eq. (6.6) | reduces to `max −iz + σS`, `1 + i = (1+r)γ` | `FriedmanRule.nominalRate`, `FriedmanRule.inner_eq_demandObj`, `FriedmanRule.isMaxOn_affine_iff`, `FriedmanRule.isMaxOn_inner_iff`, `FriedmanRule.one_add_nominalRate`, `FriedmanRule.nominalRate_eq_one_add_rate_mul_sub`, `FriedmanRule.printed_nominalRate_false` |
| p. 131 | `ω = β/γ`, `i = 1/ω − 1 = (γ−β)/β` | `FriedmanRule.bondPrice`, `FriedmanRule.bondPrice_spec`, `FriedmanRule.eq_bondPrice`, `FriedmanRule.nominalRate_eq_bondPrice`, `FriedmanRule.nominalRate_eq_div`, `FriedmanRule.nominalRate_nonneg_iff`, `FriedmanRule.nominalRate_pos_iff`, `FriedmanRule.nominalRate_strictMono` |
| p. 131, eq. (6.7) | the problem in `q`; unique solution | `FriedmanRule.obj67`, `FriedmanRule.demandObj_c_eq`, `FriedmanRule.obj67_isMaxOn_iff`, `FriedmanRule.existsUnique_obj67` |
| p. 131, eq. (6.8) | `u'/c' = 1 + i/σ`, unique root in `(0, q*)`; in terms of `γ` | `FriedmanRule.qEq`, `FriedmanRule.ratio_qD_68`, `FriedmanRule.existsUnique_68`, `FriedmanRule.eq_qEq_iff`, `FriedmanRule.ratio_gamma`, `FriedmanRule.qEq_of_pos`, `FriedmanRule.qEq_mem_of_pos`, `FriedmanRule.qEq_mem` |
| p. 132 | `γ = 1` gives `i = r`; `q(0) = q*` | `FriedmanRule.nominalRate_one`, `FriedmanRule.zD_zero_spec`, `FriedmanRule.tq_of_isMaxOn_zero`, `FriedmanRule.qEq_zero` |
| p. 132 | `q(i)` strictly decreasing, `→ q*` as `i → 0` and as `γ → β` | `FriedmanRule.qEq_strictAntiOn`, `FriedmanRule.tendsto_qEq_nhdsGT`, `FriedmanRule.tendsto_qEq`, `FriedmanRule.tendsto_qEq_gamma` |
| p. 132 | welfare strictly decreasing in `i`; the Friedman rule uniquely optimal | `FriedmanRule.welfare`, `FriedmanRule.welfareGamma`, `FriedmanRule.welfare_zero`, `FriedmanRule.welfare_strictAntiOn`, `FriedmanRule.friedman_rule_optimal`, `FriedmanRule.friedman_rule_gamma`, `FriedmanRule.welfareGamma_strictAntiOn`, `FriedmanRule.efficient_iff_gamma` |
| p. 132 | no equilibrium for `γ < β` | `FriedmanRule.not_exists_of_gamma_lt`, `FriedmanRule.not_exists_inner_of_gamma_lt` |
| instances | `u = 2√q, c = q`: `q(i) = (σ/(σ+i))²` and welfare | `FriedmanRule.sqrtLinear_qEq`, `FriedmanRule.sqrtLinear_welfare` |

## §6.2 Interest on currency, (6.9)–(6.18), pp. 133–135 (InterestOnCurrency)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 133, eq. (6.9) | `T = (γ−1−i_m)φM`; `T = 0` iff `i_m = γ − 1` | `InterestOnCurrency.transfer_ioc`, `InterestOnCurrency.transfer_zero_iff` |
| p. 133, eqs. (6.10)–(6.14) | CM objective; DM value | `InterestOnCurrency.cm_objective_ioc`, `InterestOnCurrency.dm_value_ioc` |
| p. 134, eqs. (6.15)–(6.16) | (6.15) = β·(6.16); the problem (6.6) at rate `ι` | `InterestOnCurrency.obj615`, `InterestOnCurrency.obj616`, `InterestOnCurrency.iEff`, `InterestOnCurrency.obj615_eq`, `InterestOnCurrency.isMaxOn_obj615_iff`, `InterestOnCurrency.obj616_eq_demandObj`, `InterestOnCurrency.isMaxOn_comp_mul_iff`, `InterestOnCurrency.isMaxOn_obj616_iff`, `InterestOnCurrency.iEff_nonneg_iff`, `InterestOnCurrency.iEff_pos_iff`, `InterestOnCurrency.iEff_eq_zero_iff` |
| p. 134 | `γ ≥ β(1+i_m)` is needed | `InterestOnCurrency.not_exists_of_lt` |
| p. 134, eq. (6.17) | unique solution, `u'/c' = 1 + [γ−β(1+i_m)]/[σβ(1+i_m)]` (corrected) | `InterestOnCurrency.isMaxOn_obj616_iff_of_lt`, `InterestOnCurrency.ratio_617`, `InterestOnCurrency.eq_617_iff`, `InterestOnCurrency.printedRatio617`, `InterestOnCurrency.printed_617_false`, `InterestOnCurrency.sqrtLinear_617` |
| p. 134, eq. (6.18) | `q = q*` iff `γ = β(1+i_m)`; `i_m = 0` gives `γ = β`; `γ = 1` gives `i_m = r` | `InterestOnCurrency.efficient_iff_618`, `InterestOnCurrency.traded_eq_qstar_iff`, `InterestOnCurrency.im_zero_618`, `InterestOnCurrency.gamma_one_618`, `InterestOnCurrency.returnOnCurrency`, `InterestOnCurrency.returnOnCurrency_618` |
| pp. 134–135 | `T = 0`: `u'/c' = 1 + r/σ` (corrected), `q` independent of `i_m` | `InterestOnCurrency.iEff_T_zero`, `InterestOnCurrency.ratio_T_zero`, `InterestOnCurrency.traded_T_zero`, `InterestOnCurrency.ratio_T_zero_eq_one_add_r_iff`, `InterestOnCurrency.printed_T_zero_false` |

## §6.3 The Friedman rule and the first best, (6.19)–(6.22), pp. 135–137 (Protocols)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 135, eqs. (6.19)–(6.20) | Nash solution, `z_θ`, binding constraint | `Protocols.zN_eq_620`, `Protocols.nash_619` |
| p. 136, eq. (6.21) | objective; existence | `Protocols.demandObj_eq_621`, `Protocols.nash_exists` |
| pp. 136–137 | argmax antitone in `i`; at the FR `q ∈ (0, q*)`; lower `q` and welfare for `i > 0`; FR optimal but inefficient; `θ = 1` gives `q*` | `Protocols.nash_argmax_antitone`, `Protocols.nash_fr_pos`, `Protocols.nash_fr_lt_qstar`, `Protocols.nash_lt_fr`, `Protocols.nash_welfare_lt_fr`, `Protocols.nash_welfare_antitone`, `Protocols.nash_fr_inefficient`, `Protocols.nash_one_fr_iff`, `Protocols.sqrtLinear_nash_fr` |
| p. 137, eq. (6.22) | proportional: FR gives `q*`; `q` decreasing in `i`, `→ q*`; welfare below FR | `Protocols.prop_buyer_surplus`, `Protocols.prop_obj_622`, `Protocols.prop_fr_isMaxOn_iff`, `Protocols.prop_fr_demand_iff`, `Protocols.prop_fr_traded`, `Protocols.qProp_strictAntiOn_i`, `Protocols.prop_tendsto`, `Protocols.prop_welfare_lt_fr` |
| p. 137 | Walrasian and posting: (6.8) for `i > 0`, `q*` at the FR | `Protocols.walras_68`, `Protocols.walras_ratio_68`, `Protocols.walras_fr_iff`, `Protocols.posting_68`, `Protocols.posting_eq_68`, `Protocols.posting_fr_iff` |

## §6.4 Is the Friedman rule necessary?, (6.23)–(6.25), pp. 138–142 (Necessity)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 138 | the mechanism: `q*` and `c(q*)` above `c(q*)`, else `q = u⁻¹(z)`, `d = z`; IR | `Necessity.uinv`, `Necessity.uinv_mem`, `Necessity.u_uinv`, `Necessity.c_qstar_lt_u`, `Necessity.mq`, `Necessity.md`, `Necessity.mech`, `Necessity.MechFeasible`, `Necessity.mech_of_le`, `Necessity.mech_of_lt`, `Necessity.mech_ir` |
| pp. 138–140, Fig. 6.4 | pairwise Pareto efficient; payoffs | `Necessity.PairwiseEfficient`, `Necessity.mech_pairwiseEfficient`, `Necessity.mech_Sb`, `Necessity.mech_seller` |
| p. 140, eq. (6.23) | objective and its solutions | `Necessity.obj623`, `Necessity.demandObj_mech`, `Necessity.obj623_of_lt`, `Necessity.obj623_of_le`, `Necessity.isMaxOn_623_iff`, `Necessity.isMaxOn_623_zero_iff` |
| p. 140 | money valued iff `Δ ≥ 0`; superneutrality | `Necessity.delta`, `Necessity.exists_monetary_iff`, `Necessity.superneutral`, `Necessity.delta_nonneg_iff` |
| p. 140, eq. (6.24) | `γ̄`; monetary equilibrium with `q*` iff `γ ≤ γ̄` | `Necessity.gammaBar`, `Necessity.gammaBar_eq`, `Necessity.delta_nonneg_iff_624`, `Necessity.exists_monetary_gamma_iff`, `Necessity.superneutral_gamma` |
| p. 140, eq. (6.25) | `γ̄ ≥ 1` iff (6.25); price stability implements `q*`; under TIOLI `γ = 1` gives `q < q*` | `Necessity.gammaBar_ge_one_iff_625`, `Necessity.price_stability_625`, `Necessity.tioli_price_stability_lt` |
| instances | `γ̄ = β(1+σ)`; (6.25) iff `r ≤ σ` | `Necessity.sqrtLinear_gammaBar`, `Necessity.sqrtLinear_625` |

## §6.5 Is the Friedman rule feasible?, (6.26)–(6.29), pp. 142–144 (Feasibility)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 142, eq. (6.26) | the buyer pays the tax | `Feasibility.PaysTax`, `Feasibility.paysTax_iff`, `Feasibility.netSurplus` |
| p. 143, eqs. (6.26)–(6.27) | equivalent via (6.4)–(6.5) | `Feasibility.contValue`, `Feasibility.contValue_eq`, `Feasibility.isMaxOn_contValue_iff`, `Feasibility.paysTax_iff_627` |
| p. 143, eq. (6.28) | in the take-it-or-leave-it equilibrium (6.27) ⇔ (6.28); `γ` cancels | `Feasibility.eqmSlack`, `Feasibility.eqmSlack_eq`, `Feasibility.eqmSlack_indep`, `Feasibility.eqm_627_iff_628` |
| p. 143, eq. (6.29) | the Friedman rule is feasible iff (6.29); true for small `r`; (6.29) is (6.25) | `Feasibility.qOf`, `Feasibility.IncentiveFeasible`, `Feasibility.friedmanRule_feasible_iff`, `Feasibility.cond629_iff_r_le`, `Feasibility.cond629_iff_gammabar` |
| p. 144 | if (6.29) fails, a threshold `γ_ ∈ (β,1)` with feasibility iff `γ ≥ γ_` | `Feasibility.demandValue_pos`, `Feasibility.demandValue_pos_q`, `Feasibility.feasible_one_strict`, `Feasibility.exists_gamma_low` |
| instances | `u = 2√q, c = q`: feasible iff `r ≤ σ`; `γ_ = β(1+(r−σ)/2)` | `Feasibility.sqrtLinear_friedmanRule_feasible_iff`, `Feasibility.sqrtLinear_feasible_iff`, `Feasibility.sqrtLinear_cond629_fails` |

## §6.6 Trading frictions, (6.30)–(6.41), pp. 144–150 (TradingFrictions)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 145–146, eqs. (6.30)–(6.34) | `W^b = W^s` ⇔ (6.34) | `TradingFrictions.wb_eq_ws_iff_634` |
| p. 146, eq. (6.35) | the composition `n`; decreasing in `i` at fixed `q` | `TradingFrictions.nOf`, `TradingFrictions.indiff_iff_635`, `TradingFrictions.nOf_strictAnti`, `TradingFrictions.nOf_zero` |
| p. 146, eq. (6.36) | equilibrium; unique at the Friedman rule; FOC | `TradingFrictions.IsEqm`, `TradingFrictions.isMaxOn_fr_iff`, `TradingFrictions.isEqm_unique_fr`, `TradingFrictions.foc_fr`, `TradingFrictions.focFn` |
| p. 147, eqs. (6.37)–(6.38) | `dq/di`, `dn/di` at `0` along a differentiable equilibrium path | `TradingFrictions.hasDerivAt_n_path`, `TradingFrictions.deriv_eq_of_foc_zero`, `TradingFrictions.hasDerivAt_q_637`, `TradingFrictions.hasDerivAt_n_638` |
| p. 147 | with `q(0) = q*`: `dn/di = −z/(u−c) < 0` | `TradingFrictions.hasDerivAt_n_eff`, `TradingFrictions.dn_di_neg` |
| p. 147 | `W = n(1−n)S`; trades maximal only at `n = 1/2` | `TradingFrictions.welfare`, `TradingFrictions.matches_le`, `TradingFrictions.matches_eq_iff`, `TradingFrictions.matches_strictMonoOn` |
| pp. 147–148, eqs. (6.39)–(6.40) | matching elasticity `s/(b+s) = 1−n`; Hosios ⇔ `n = 1/2` | `TradingFrictions.hasDerivAt_matching`, `TradingFrictions.matching_elasticity`, `TradingFrictions.matching_elasticity_n`, `TradingFrictions.hosios_iff_half`, `TradingFrictions.cond639_iff_half` |
| p. 148, eq. (6.41) | `dW/di` at `0`; with `q(0) = q*` it is `(2n−1)z`, positive iff `n > 1/2`; then `W(i) > W(0)` for small `i > 0` | `TradingFrictions.hasDerivAt_W_641`, `TradingFrictions.hasDerivAt_W_eff`, `TradingFrictions.deviation_optimal_iff`, `TradingFrictions.eventually_gt_of_hasDerivAt_pos`, `TradingFrictions.eventually_W_gt_of_half_lt` |
| p. 149 | proportional: `n = θ − iz/(u−c) < θ` | `TradingFrictions.nOf_prop`, `TradingFrictions.nOf_prop_lt` |
| p. 149 | `θ < 1/2`: the Friedman rule is globally optimal; `θ ∈ (1/2,1)`: a deviation is optimal | `TradingFrictions.prop_fr_isEqm`, `TradingFrictions.prop_fr_optimal`, `TradingFrictions.prop_deviation_optimal` |
| instance | the path hypotheses are satisfiable | `TradingFrictions.toy_deriv_u`, `TradingFrictions.toy_deriv_z`, `TradingFrictions.toy_prop_deviation` |
| pp. 146–148, instance | `u = 2√q, c = q`, proportional: an explicit equilibrium path satisfying (6.36) near `0`; for `θ ∈ (1/2,1)` a deviation from the Friedman rule is optimal | `TradingFrictions.pathA`, `TradingFrictions.pathB`, `TradingFrictions.pathC`, `TradingFrictions.pathS`, `TradingFrictions.qPath`, `TradingFrictions.pathS_zero`, `TradingFrictions.pathS_differentiableAt`, `TradingFrictions.pathS_quad`, `TradingFrictions.sqrtLinear_hasDerivAt_u`, `TradingFrictions.sqrtLinear_hasDerivAt_z`, `TradingFrictions.sqrtLinear_hasDerivAt_du`, `TradingFrictions.sqrtLinear_hasDerivAt_dz`, `TradingFrictions.sqrtLinear_prop_path`, `TradingFrictions.sqrtLinear_prop_deviation` |

## §6.7 Distributional effects, (6.42)–(6.50), pp. 150–153 (Distribution)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 151, eqs. (6.42)–(6.43) | the productive buyers' problem | `Distribution.obj_642_eq_643` |
| p. 152, eq. (6.44) | FOC; `γ = 1` gives `q*`; `q` falls as `γ` rises | `Distribution.qPr`, `Distribution.qPr_one`, `Distribution.qPr_of_gt`, `Distribution.foc_644`, `Distribution.isMaxOn_643_iff`, `Distribution.isMaxOn_643_one`, `Distribution.qPr_mem`, `Distribution.qPr_mem_Icc`, `Distribution.qPr_strictAntiOn` |
| p. 152, eqs. (6.45)–(6.48) | transfers; `τ < m` | `Distribution.kappa`, `Distribution.transfer_645`, `Distribution.m_647`, `Distribution.tau_648`, `Distribution.kappa_mem`, `Distribution.tau_lt_m` |
| p. 153, eq. (6.49) | `c(q̃) = κc(q)`; unproductive buyers spend all; `q̃ < q` | `Distribution.qUn`, `Distribution.c_qUn_eq_of_prices`, `Distribution.c_qUn_649`, `Distribution.tq_unproductive`, `Distribution.qUn_lt_qPr`, `Distribution.qUn_one` |
| p. 153 | dispersion `1/(1+ρ(γ−1))`, strictly decreasing | `Distribution.dispersion_eq`, `Distribution.dispersion_strictAntiOn` |
| p. 153, eq. (6.50) | `W(γ) > W(1)` for `γ` slightly above `1`: the right difference quotient tends to `+∞` (the printed derivative does not exist) | `Distribution.welfare`, `Distribution.welfare_one`, `Distribution.productive_loss`, `Distribution.tendsto_sub_one`, `Distribution.tendsto_c_qPr`, `Distribution.tendsto_y_quot`, `Distribution.tendsto_y`, `Distribution.tendsto_unproductive_quot`, `Distribution.tendsto_welfare_quot`, `Distribution.welfare_rises`, `Distribution.not_hasDerivWithinAt_of_quot`, `Distribution.not_hasDerivWithinAt_welfare`, `Distribution.tendsto_qUn_quot`, `Distribution.not_hasDerivWithinAt_qUn`, `Distribution.powerPrefs_deriv_c_zero`, `Distribution.printed_dqtilde_false`, `Distribution.sqrtLinear_welfare_rises` |

## §6.8 The welfare cost of inflation, pp. 154–158 (WelfareCost)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 154–155 | `∫_{z₁.₁}^{z₁} i(z) dz = σ[S(q(z₁)) − S(q(z₁.₁))]` | `WelfareCost.area_eq_of_concave`, `WelfareCost.iInv`, `WelfareCost.iInv_zD`, `WelfareCost.tioli_value_concaveOn`, `WelfareCost.hasDerivAt_tioli_value`, `WelfareCost.area_tioli_le`, `WelfareCost.area_tioli`, `WelfareCost.area_tioli_qD` |
| p. 155 | in `q`-space | `WelfareCost.area_q`, `WelfareCost.area_tioli_eq_q`, `WelfareCost.surplus_cinv_strictMonoOn` |
| p. 156 | general protocol: `i(z) = σ(u'/z' − 1)`, area = difference of `σ(u − z)` | `WelfareCost.hasDerivAt_value_general`, `WelfareCost.area_general` |
| p. 156 | proportional: private loss = `θ` × social loss | `WelfareCost.hasDerivAt_zP`, `WelfareCost.deriv_zP_pos`, `WelfareCost.qP_pos`, `WelfareCost.hasDerivAt_value_prop`, `WelfareCost.value_prop_concaveOn`, `WelfareCost.area_prop_general`, `WelfareCost.area_prop` |
| p. 157 | marginal social return `σ(u'−c')/z'`; private = `θ` × social | `WelfareCost.hasDerivAt_social_prop`, `WelfareCost.private_eq_theta_social` |
| p. 156 | lower limits of the integrals | `WelfareCost.printed_area_lower_limit_false`, `WelfareCost.sqrtLinear_printed_area_false` |

## Not formalised

Figures 6.1–6.9 (their content is in the theorems), Table 6.1 and the 1–1.5% and 3–4% welfare-cost
numbers with their calibration, the Woodford epigraph and the hot-potato and taxing-roles
narrative, §6.9 Further readings. Also: the remark that an alternative mechanism works for
`γ > γ̄` (p. 142, no precise claim); the cross-reference "(6.25) is (3.29)" (p. 140, stated in
words: Chapter 3 is a separate project); competitive posting at `i = 0` beyond its objective; the
claim that `dn/di` is ambiguous in general (p. 147, argued informally); the competitive-search
Hosios remark ("it can be shown"); the Nash numerical examples of p. 149. (6.1)–(6.4) are
formalised as the substitution identity and the equivalence of the maximisers, with CM linearity
from the Chapter 1 core; (6.37), (6.38) and (6.41) are stated along a differentiable equilibrium
path satisfying (6.36), as in the book's derivation, and that path is constructed explicitly for
`u = 2√q, c = q` with proportional bargaining.
