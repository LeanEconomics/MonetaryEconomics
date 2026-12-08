# Source map: Nosal and Rocheteau (2011), Chapter 10, Competing Media of Exchange

Every numbered equation and precise claim of Chapter 10 (pp. 251–284), with the Lean statement.
Book pages; Lean names relative to the namespace `NosalRocheteau.CompetingMedia`. Results from the
two core projects are reused, not restated: in particular the portfolio lemma and its corollaries
(money–capital coexistence, exchange-rate indeterminacy, illiquid bonds) in
`NRMoneyInEquilibrium`. Departures from the printed text are in [corrections.md](corrections.md).

## §10.1.1 Money and capital with linear storage, (10.1)–(10.7), pp. 252–257 (LinearStorage)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 254, eq. (10.3) | the take-it-or-leave-it offer `q = min(q*, c⁻¹(φm + k))` | `LinearStorage.Feasible103`, `LinearStorage.payoff103`, `LinearStorage.payoff103_le`, `LinearStorage.exists_offer103` |
| p. 255, eqs. (10.1)–(10.2), (10.4) | the CM objective is `β` × the portfolio problem (10.4) | `LinearStorage.cost104`, `LinearStorage.cost104_zero`, `LinearStorage.cost104_one`, `LinearStorage.obj104`, `LinearStorage.cm_objective_eq`, `LinearStorage.obj104_eq_objective`, `LinearStorage.isMaxOn_obj104_iff` |
| p. 255 | `∂q/∂m = φ/c'(q)`, `∂q/∂k = 1/c'(q)`; the liquidity return `u'/c' − 1`, zero at `q*` (the `[·]⁺` form) | `LinearStorage.hasDerivAt_q_m`, `LinearStorage.hasDerivAt_q_k`, `LinearStorage.liqReturn`, `LinearStorage.tq_pos`, `LinearStorage.hasDerivAt_tioliSurplus`, `LinearStorage.liqReturn_eq_max`, `LinearStorage.liqReturn_nonneg`, `LinearStorage.liqReturn_pos_iff`, `LinearStorage.liqReturn_antitoneOn` |
| p. 255, eqs. (10.5)–(10.6) | Kuhn–Tucker conditions, necessary and sufficient | `LinearStorage.isMaxOn_reduced_tioli_iff`, `LinearStorage.tq_c_qD`, `LinearStorage.aggregate_pos`, `LinearStorage.isOptimal_iff_kkt`, `LinearStorage.isOptimal_iff_105_106` |
| p. 256 | sellers hold no money and capital only if `βR = 1` | `LinearStorage.seller_isMaxOn_iff` |
| p. 256 | coexistence only if `R = 1`; `R > 1` ⇒ `φ = 0`; `R < 1` ⇒ `k = 0`; a solution exists iff `βR ≤ 1` | `LinearStorage.coexist_R_eq_one`, `LinearStorage.phi_eq_zero_of_one_lt`, `LinearStorage.capital_zero_of_lt_one`, `LinearStorage.exists_isOptimal_iff`, `LinearStorage.not_isOptimal_of_one_lt` |
| p. 256, eq. (10.7) | `u'/c' = 1 + (1−βR)/(σβR)`; `q` increasing in `R`, `→ q*` as `βR → 1` | `LinearStorage.qK`, `LinearStorage.returnCost_pos`, `LinearStorage.ratio_qK`, `LinearStorage.eq_qK_iff`, `LinearStorage.capital_only_107`, `LinearStorage.isOptimal_capital_only`, `LinearStorage.qK_strictMonoOn`, `LinearStorage.tendsto_qK` |
| p. 256 | `R = 1`: every `φ ∈ [0, c(q)/M]` | `LinearStorage.coexist_isOptimal`, `LinearStorage.coexist_phi_mem` |
| instances | `u = 2√q, c = q` | `LinearStorage.sqrtLinear_qK`, `LinearStorage.sqrtLinear_qK_value` |

## §10.1.2–10.1.3 Concave storage, capital and inflation, (10.8)–(10.17), pp. 257–262 (ConcaveStorage)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 257 | the technology `f` (strictly increasing, strictly concave, Inada) | `ConcaveStorage.StorageTech`, `ConcaveStorage.StorageTech.strictMonoOn`, `ConcaveStorage.StorageTech.nonneg`, `ConcaveStorage.StorageTech.pos`, `ConcaveStorage.StorageTech.deriv_strictAntiOn`, `ConcaveStorage.StorageTech.hasDerivAt`, `ConcaveStorage.StorageTech.exists_lt_mul`, `ConcaveStorage.StorageTech.exists_bound`, `ConcaveStorage.concave_le_tangent` |
| pp. 257–258 | the generic capital problem: existence, positivity, uniqueness, FOC | `ConcaveStorage.capObj`, `ConcaveStorage.exists_isMaxOn_capObj`, `ConcaveStorage.pos_of_isMaxOn_capObj`, `ConcaveStorage.isMaxOn_capObj_unique`, `ConcaveStorage.isMaxOn_capObj_iff` |
| p. 259 | `k*` (`βf'(k*) = 1`), `k^m` (`f'(k^m) = 1/γ`); sellers hold `k*` | `ConcaveStorage.kOpt`, `ConcaveStorage.kObj_eq_capObj`, `ConcaveStorage.kOpt_spec`, `ConcaveStorage.isMaxOn_kObj_iff_deriv`, `ConcaveStorage.deriv_kOpt`, `ConcaveStorage.eq_kOpt_iff`, `ConcaveStorage.seller_isMaxOn_iff`, `ConcaveStorage.kOpt_strictMonoOn`, `ConcaveStorage.kOpt_continuousAt` |
| p. 257, eqs. (10.8), (10.14) | the objectives | `ConcaveStorage.obj1014`, `ConcaveStorage.tioliSurplus_eq_surplus`, `ConcaveStorage.cm_objective_1014`, `ConcaveStorage.capObj_eq_obj1014` |
| p. 258, eq. (10.11) | a unique `k^n ≥ k*`; `k^n = k*` iff `f(k*) ≥ c(q*)` | `ConcaveStorage.kn`, `ConcaveStorage.kn_spec`, `ConcaveStorage.isMaxOn_kn_iff`, `ConcaveStorage.existsUnique_kn`, `ConcaveStorage.foc_iff_1011`, `ConcaveStorage.eq_kn_iff`, `ConcaveStorage.kn_1011`, `ConcaveStorage.lhs_kstar`, `ConcaveStorage.kstar_le_kn`, `ConcaveStorage.kn_eq_kstar_iff`, `ConcaveStorage.kstar_lt_kn_iff` |
| p. 258, Fig. 10.2 | the two sides of (10.11) | `ConcaveStorage.lhs1011`, `ConcaveStorage.rhs1011`, `ConcaveStorage.lhs1011_strictMonoOn`, `ConcaveStorage.tendsto_lhs1011_zero`, `ConcaveStorage.tendsto_lhs1011_top`, `ConcaveStorage.lhs1011_kstar`, `ConcaveStorage.rhs1011_antitoneOn`, `ConcaveStorage.rhs1011_eq_zero_iff`, `ConcaveStorage.tendsto_rhs1011_zero` |
| pp. 259, 261, eqs. (10.9)–(10.10), (10.15)–(10.17) | Kuhn–Tucker; monetary equilibrium iff `k = k^m` and `φM = c(q) − f(k^m)` | `ConcaveStorage.foc_of_isMaxOn_1014`, `ConcaveStorage.isMaxOn_1014_of_foc`, `ConcaveStorage.lhs_km`, `ConcaveStorage.isMaxOn_monetary_iff` |
| pp. 259, 262, eqs. (10.12)–(10.13) | existence iff (10.12) iff (10.13) iff `k^n > k^m`; `k* < k^n` | `ConcaveStorage.Cond1012`, `ConcaveStorage.exists_monetary_iff_1012`, `ConcaveStorage.iff_1012_1013`, `ConcaveStorage.iff_1012_kn`, `ConcaveStorage.deriv_kn_lt`, `ConcaveStorage.kstar_lt_kn_of_1012`, `ConcaveStorage.tendsto_kstar_one` |
| pp. 261–262 | Tobin effect: `k^m` increasing and `q^m` decreasing in `γ`; the Friedman rule gives `(q*, k*)` and maximises welfare | `ConcaveStorage.km_strictMonoOn`, `ConcaveStorage.qm_strictAntiOn`, `ConcaveStorage.tendsto_km`, `ConcaveStorage.tendsto_qm`, `ConcaveStorage.friedman_isMaxOn`, `ConcaveStorage.friedman_foc`, `ConcaveStorage.planner_isMaxOn` |
| instances | `f = 2√k` | `ConcaveStorage.hasDerivAt_sqrtTech`, `ConcaveStorage.sqrtTech`, `ConcaveStorage.sqrt_kOpt`, `ConcaveStorage.sqrt_monetary_instance` |

## §10.2 Dual currencies, (10.18)–(10.30), pp. 263–270 (DualCurrency)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 264, eqs. (10.18)–(10.22) | `q` unique; every exchange rate, and `φ₂ = 0`, is an equilibrium (Kareken–Wallace) | `DualCurrency.cm_objective_1020`, `DualCurrency.obj1020_eq_objective`, `DualCurrency.q_unique_1021`, `DualCurrency.indeterminate`, `DualCurrency.indeterminate_both_valued`, `DualCurrency.indeterminate_phi2_zero` |
| p. 266, eq. (10.23) | stage 1: the take-it-or-leave-it surplus with domestic money only | `DualCurrency.Stage1Feasible`, `DualCurrency.U1b`, `DualCurrency.stage1_le`, `DualCurrency.stage1_attained`, `DualCurrency.U1b_nonneg` |
| pp. 266–267, eqs. (10.24)–(10.26) | stage 2: payment with both monies; (10.25) binds; pairwise Pareto efficient; seller's payoff `≥ 0` | `DualCurrency.Stage2Feasible`, `DualCurrency.stage2_payment_iff`, `DualCurrency.exists_stage2_isMaxOn`, `DualCurrency.stage2_binding`, `DualCurrency.stage2_pareto`, `DualCurrency.stage2_seller_nonneg`, `DualCurrency.exists_mechanism` |
| pp. 268–269 | the buyer's payoff is independent of `m₂`; foreign money has zero marginal value | `DualCurrency.buyer_payoff_eq_U1b`, `DualCurrency.foreign_marginal_lt_domestic` |
| p. 268, eqs. (10.27)–(10.28) | `m₂ = 0`, `c₁(q₁) = φ₁M₁` | `DualCurrency.cm_objective_twoCountry`, `DualCurrency.objective_twoCountry_eq`, `DualCurrency.foreign_not_held`, `DualCurrency.domestic_1027`, `DualCurrency.isOptimal_domestic` |
| p. 269, eq. (10.29) | `ε = c₁(q₁)M₂/(c₂(q₂)M₁)` | `DualCurrency.exchangeRate_1029`, `DualCurrency.twoCountry_equilibrium` |
| p. 269, eq. (10.30) | the closed form (CRRA, linear cost); `ε` falls in `A₁`, `M₁` and rises in `σ₁` | `DualCurrency.hasDerivAt_crra_u`, `DualCurrency.crra_ratio`, `DualCurrency.qCRRA`, `DualCurrency.crra_foc_iff`, `DualCurrency.qCRRA_pos`, `DualCurrency.eps1030`, `DualCurrency.exchangeRate_1030`, `DualCurrency.exchangeRate_1030_prefs`, `DualCurrency.eps1030_strictAntiOn_A1`, `DualCurrency.eps1030_strictMonoOn_sigma1`, `DualCurrency.eps1030_strictAntiOn_M1` |
| p. 270 | `i_j > 0` iff `γ_j > β`; `ε_{t+1}/ε_t = γ₂/γ₁` | `DualCurrency.nominalRate_pos_iff`, `DualCurrency.exchangeRate_growth`, `DualCurrency.eps1030_growth` |
| instances | the power family of the Chapter 1 core | `DualCurrency.powerPrefs_qss`, `DualCurrency.eps1030_half` |

## §10.3 Money and nominal bonds, (10.31)–(10.41), pp. 270–274 (Bonds)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 271 | `r_b = φ/ω − 1`; `r_b > 0` iff `ω < φ`; the tax `(φ−ω)B = r_b ωB` | `Bonds.bondRate`, `Bonds.bondRate_pos_iff`, `Bonds.bondRate_eq_zero_iff`, `Bonds.bondRate_gt`, `Bonds.tax_eq` |
| p. 271, eq. (10.31) | DM surplus at `q = min(q*, c⁻¹(φ(m+b)))` | `Bonds.dmSurplus_eq` |
| pp. 271–272, eqs. (10.32)–(10.33) | the CM problem is `β` × the portfolio objective; `(ω−βφ)/(βφ) = (r−r_b)/(1+r_b)` | `Bonds.bondCost`, `Bonds.cmObj`, `Bonds.IsBondEq`, `Bonds.cmObj_eq`, `Bonds.bondCost_rate`, `Bonds.bondCost_lt_iff`, `Bonds.bondCost_le_iff`, `Bonds.isBondEq_iff_isOptimal` |
| p. 272, eqs. (10.34)–(10.36) | Kuhn–Tucker; `u'/c' = 1 + r/σ` | `Bonds.hasDerivAt_tioliSurplus`, `Bonds.kkt_tioli`, `Bonds.IsBondEq.foc` |
| p. 272 | `r_b > 0` ⇒ money not held; so `r_b = 0`, `ω = φ` | `Bonds.money_zero_of_discount`, `Bonds.IsBondEq.bondRate_eq_zero` |
| p. 272, eq. (10.37) | `φ = c(q)/(M+B)`: a pure monetary economy with stock `M+B`; open-market operations irrelevant | `Bonds.isBondEq_liquid_iff`, `Bonds.pureMoney_isOptimal_iff`, `Bonds.isBondEq_liquid_iff_pureMoney`, `Bonds.omo_irrelevant` |
| p. 273, eqs. (10.38)–(10.41) | illiquid bonds: `r_b = r(1−g)/(1+gr)`, `φ = c(q)/(M+gB)`, `ω = φ(1+gr)/(1+r)`; existence and uniqueness | `Bonds.illiquidRate`, `Bonds.one_add_illiquidRate`, `Bonds.bondCost_illiquidRate`, `Bonds.isBondEq_iff`, `Bonds.omega_eq`, `Bonds.existsUnique_isBondEq` |
| p. 273 | `r_b = 0` at `g = 1`, `r` at `g = 0`, strictly decreasing in `g`; composition matters when `g < 1` | `Bonds.illiquidRate_one`, `Bonds.illiquidRate_zero`, `Bonds.illiquidRate_pos_iff`, `Bonds.illiquidRate_strictAntiOn`, `Bonds.illiquidRate_mem`, `Bonds.phi_strictMonoOn_bonds`, `Bonds.phi_strictAntiOn_liquidity` |
| instances | `u = 2√q, c = q, β = 1/2, σ = 1` | `Bonds.sqrt_isMaxOn_rate`, `Bonds.liquid_instance`, `Bonds.illiquid_instance`, `Bonds.illiquid_instance_foc` |

## §10.4 Recognizability, (10.42)–(10.59), pp. 274–280 (CounterfeitBonds)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 274–275, eqs. (10.42)–(10.43) | no counterfeiting ⇔ `ωd_b ≤ κ` | `CounterfeitBonds.noCounterfeit_iff` |
| p. 275, eqs. (10.44)–(10.46) | the buyer's problem; `d_b = b` when `ω > βφ` | `CounterfeitBonds.Plan`, `CounterfeitBonds.Feasible`, `CounterfeitBonds.obj`, `CounterfeitBonds.IsCfEq`, `CounterfeitBonds.obj_eq`, `CounterfeitBonds.u_le_u_cinv`, `CounterfeitBonds.obj_le_bound`, `CounterfeitBonds.obj_eq_of_pay`, `CounterfeitBonds.netValue`, `CounterfeitBonds.netValue_concaveOn`, `CounterfeitBonds.netValue_le_reduced`, `CounterfeitBonds.netValue_eq_reduced`, `CounterfeitBonds.netValue_le_of_isMaxOn`, `CounterfeitBonds.eq_of_netValue_le`, `CounterfeitBonds.IsCfEq.beta_mul_le`, `CounterfeitBonds.IsCfEq.pay_eq`, `CounterfeitBonds.IsCfEq.db_eq_of_lt`, `CounterfeitBonds.IsCfEq.netValue_le`, `CounterfeitBonds.IsCfEq.le_of_lt`, `CounterfeitBonds.IsCfEq.cf_binds` |
| p. 276, eqs. (10.47)–(10.51) | `u'/c' = 1 + r`; `λ + μ = r`; `λ = μ = 0` impossible | `CounterfeitBonds.lam`, `CounterfeitBonds.mu`, `CounterfeitBonds.ratio_eq_of_isMaxOn`, `CounterfeitBonds.IsCfEq.kkt`, `CounterfeitBonds.lam_add_mu`, `CounterfeitBonds.not_lam_mu_zero` |
| pp. 277–279 | the three regimes, necessary and sufficient; existence and uniqueness | `CounterfeitBonds.IsCfEq.cases`, `CounterfeitBonds.isCfEq_of_cases`, `CounterfeitBonds.IsCfEq.db_pos`, `CounterfeitBonds.existsUnique_isCfEq` |
| p. 277, eq. (10.54) | regime 1: `ω = φ = c(q)/(M+B)` | `CounterfeitBonds.isCfEq_iff_regime1` |
| pp. 277–278, eqs. (10.55)–(10.56) | regime 2: `φ = (c(q)−κ/β)/M`, `ω = βφ`, `r_b = r`; `φ` decreasing in `κ` | `CounterfeitBonds.isCfEq_iff_regime2`, `CounterfeitBonds.bondRate_eq_rate`, `CounterfeitBonds.IsCfEq.phi_lt_of_kappa_lt`, `CounterfeitBonds.IsCfEq.phi_kappa_zero` |
| p. 279, eqs. (10.57)–(10.59) | regime 3: `ω = κ/B`, `ω/φ = κ(M+B)/(c(q)B)` | `CounterfeitBonds.isCfEq_iff_regime3`, `CounterfeitBonds.relPrice_regime3` |
| p. 278, Fig. 10.5 | `ω/φ` as a function of `B/(M+B)`: continuous, antitone; `r_b > 0` iff `B/(M+B) > κ/c(q)` | `CounterfeitBonds.relPrice`, `CounterfeitBonds.IsCfEq.relPrice_eq`, `CounterfeitBonds.relPrice_eq_max`, `CounterfeitBonds.relPrice_continuous`, `CounterfeitBonds.relPrice_antitone`, `CounterfeitBonds.relPrice_strictAntiOn`, `CounterfeitBonds.relPrice_lt_one_iff`, `CounterfeitBonds.IsCfEq.bondRate_pos_iff` |
| p. 276 | "`d_b = 0` only if `ω = φ`" | `CounterfeitBonds.printed_db_zero_false` |
| instances | the three regimes | `CounterfeitBonds.regime1_instance`, `CounterfeitBonds.regime2_instance`, `CounterfeitBonds.regime3_instance` |

## §10.5 Pairwise trade, (10.60)–(10.71), pp. 280–282 (PairwiseTrade)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 280, eqs. (10.60)–(10.63) | step 1: `U^b` attained, `= S(φ(m+gb))` (the printed piecewise form); unique offer | `PairwiseTrade.Terms`, `PairwiseTrade.Feasible1`, `PairwiseTrade.values1`, `PairwiseTrade.Ub`, `PairwiseTrade.exists_split`, `PairwiseTrade.tioliSurplus_nonneg`, `PairwiseTrade.tioliSurplus_le`, `PairwiseTrade.isGreatest_values1`, `PairwiseTrade.Ub_eq`, `PairwiseTrade.Ub_eq_piecewise`, `PairwiseTrade.step1_unique` |
| p. 281, eqs. (10.64)–(10.68) | step 2, case 1: `q = q*`, a continuum of payment compositions | `PairwiseTrade.Feasible2`, `PairwiseTrade.values2`, `PairwiseTrade.Us`, `PairwiseTrade.IsStep2Opt`, `PairwiseTrade.seller_le_case1`, `PairwiseTrade.isStep2Opt_iff_case1`, `PairwiseTrade.step2_composition_not_unique` |
| p. 281, eqs. (10.69)–(10.70) | case 2: `u(q) = φ(m+b) + U^b`, `(d_m, d_b) = (m, b)` | `PairwiseTrade.exists_u_eq`, `PairwiseTrade.u_injOn`, `PairwiseTrade.seller_le_case2`, `PairwiseTrade.isStep2Opt_iff_case2` |
| p. 281 | `U^s ≥ 0`; the buyer gets exactly `U^b`; pairwise Pareto efficient | `PairwiseTrade.Us_nonneg`, `PairwiseTrade.IsStep2Opt.buyer_eq`, `PairwiseTrade.IsStep2Opt.buyer_eq_and_unique`, `PairwiseTrade.IsStep2Opt.pareto` |
| p. 282, eq. (10.71) | the portfolio problem is (10.38); the rate (10.41); existence and uniqueness | `PairwiseTrade.pairwiseObj`, `PairwiseTrade.IsPairwiseEq`, `PairwiseTrade.pairwiseObj_eq`, `PairwiseTrade.pairwiseObj_eq_objective`, `PairwiseTrade.isPairwiseEq_iff_isBondEq`, `PairwiseTrade.isPairwiseEq_iff`, `PairwiseTrade.existsUnique_isPairwiseEq` |
| p. 282 | marginal values `φ(u'/c' − 1)` for money and `φg(u'/c' − 1)` for bonds | `PairwiseTrade.hasDerivAt_Ub_money`, `PairwiseTrade.hasDerivAt_Ub_bonds` |
| instances | `u = 2√q, c = q` | `PairwiseTrade.Ub_sqrt_instance`, `PairwiseTrade.step2_case2_instance`, `PairwiseTrade.step2_case1_instance`, `PairwiseTrade.pairwise_instance` |

## Supporting definitions and lemmas

Auxiliary declarations used in the proofs above (positivity, continuity, measurability,
structure fields, intermediate identities); each carries a docstring with its book reference.

| Module | Lean |
| --- | --- |
| ConcaveStorage | `ConcaveStorage.StorageTech.mk`, `ConcaveStorage.StorageTech.map_zero`, `ConcaveStorage.StorageTech.continuousOn`, `ConcaveStorage.StorageTech.strictConcaveOn`, `ConcaveStorage.StorageTech.differentiableAt`, `ConcaveStorage.StorageTech.deriv_pos`, `ConcaveStorage.StorageTech.inada_zero`, `ConcaveStorage.StorageTech.inada_top` |
| CounterfeitBonds | `CounterfeitBonds.Plan.mk`, `CounterfeitBonds.Plan.q`, `CounterfeitBonds.Plan.dm`, `CounterfeitBonds.Plan.db`, `CounterfeitBonds.Plan.b` |
| PairwiseTrade | `PairwiseTrade.Terms.mk`, `PairwiseTrade.Terms.q`, `PairwiseTrade.Terms.dm`, `PairwiseTrade.Terms.db` |

## Not formalised

Figures 10.1–10.5 as pictures (Fig. 10.2 and Fig. 10.5 through the theorems above), the Hicks
quotations, Further readings, the nonstationary coexistence path for `R < 1` (p. 256, a sketch),
the one-time welfare gain from consuming capital (pp. 256–257, informal), and "buyers will not hold
more money than they intend to spend" in §10.4 (built into (10.44) as printed; the bond half is
proved). The (10.30) signs are stated as strict monotonicity, not derivative formulas; the general
`A_j` economy of (10.30) takes the `u'/c'` form as a hypothesis on any `DMPrefs`, with
`A = 1` as the proved instance.
