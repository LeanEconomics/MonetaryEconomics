# Source map: Nosal and Rocheteau (2011), Chapter 5, The Properties of Money

Every numbered equation and precise claim of Chapter 5 (pp. 99–125, with both appendices), with the
Lean statement. Book pages; Lean names relative to the namespace `NosalRocheteau.PropertiesOfMoney`.
Results from the two core projects (`NREnvironment`, `NRMoneyInEquilibrium`) are reused, not
restated. Departures from the printed text are in [corrections.md](corrections.md).

## §5.1.1 Indivisible money and match-specific shocks, (5.1)–(5.9), pp. 102–107 (Reservation)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 102 | the buyer's offer `q = c⁻¹(φ)` | `Reservation.Rule.ucinv`, `Reservation.Rule.isGreatest_offer`, `Reservation.Rule.epsR_c` |
| p. 103 | `ε_R(φ) = φ/u∘c⁻¹(φ)` strictly increasing; trade iff `ε ≥ ε_R` | `Reservation.Rule.epsR`, `Reservation.Rule.epsR_strictMonoOn`, `Reservation.Rule.epsR_continuousOn`, `Reservation.Rule.tendsto_epsR_zero`, `Reservation.Rule.surplus_nonneg_iff`, `Reservation.Rule.epsR_eq_iff` |
| p. 103, eqs. (5.6)–(5.7) | no shocks: equivalent forms, unique `φ > 0`, increasing in `σ`, decreasing in `r` | `Reservation.Degenerate.Eq56`, `Reservation.Degenerate.Eq57`, `Reservation.Degenerate.phi57`, `Reservation.Degenerate.eq56_iff_eq57`, `Reservation.Degenerate.eq57_iff`, `Reservation.Degenerate.existsUnique_eq57`, `Reservation.Degenerate.phi57_strictMonoOn_sigma`, `Reservation.Degenerate.phi57_strictAntiOn_r` |
| p. 104 | the shock distribution `F` (a probability measure on `ℝ≥0` with finite positive mean) and the tail integral | `Reservation.Shock.ShockDist`, `Reservation.Shock.tailInt`, `Reservation.Shock.tailInt_eq_setIntegral`, `Reservation.Shock.tailInt_antitone`, `Reservation.Shock.tailInt_le_mean`, `Reservation.Shock.tailInt_continuous`, `Reservation.Shock.diracOne`, `Reservation.Shock.tailInt_dirac` |
| p. 104, eqs. (5.5), (5.8), (5.9) | equivalences; `∫_x^∞(ε−x)dF = ∫_x^∞(1−F)`; the right side runs from `σε^e` to `0` | `Reservation.Value.Eq55`, `Reservation.Value.Eq58`, `Reservation.Value.Eq59`, `Reservation.Value.resUtil`, `Reservation.Value.eq55_iff_eq58`, `Reservation.Value.eq58_iff_eq59`, `Reservation.Shock.tailInt_eq_layercake`, `Reservation.Shock.tailInt_zero`, `Reservation.Shock.tendsto_tailInt_atTop` |
| p. 104 | unique `ε_R > 0`, increasing in `σ`, decreasing in `r` | `Reservation.Value.existsUnique_eq58`, `Reservation.Value.resUtil_strictMonoOn_sigma`, `Reservation.Value.resUtil_strictAntiOn_r` |
| p. 104 | `φ` exists iff `c = ε_R u` has a positive root (`Reservation.Value.AllRoots`); then unique, with the same signs | `Reservation.Value.AllRoots`, `Reservation.Value.phi55`, `Reservation.Value.eq55_iff_epsR_eq`, `Reservation.Value.eq55_unique`, `Reservation.Value.exists_eq55_iff`, `Reservation.Value.existsUnique_eq55`, `Reservation.Value.phi55_strictMonoOn_sigma`, `Reservation.Value.phi55_strictAntiOn_r`, `Reservation.Instances.no_monetary_eq_counterexample` |
| p. 104 | `ε ≡ 1` gives (5.6); `φ` independent of `M` | `Reservation.Value.resUtil_diracOne`, `Reservation.Value.phi55_diracOne`, `Reservation.Value.eq55_diracOne_iff`, `Reservation.Value.IsSS`, `Reservation.Value.isSS_indep_M` |
| p. 104 | welfare increasing in `M` | `Reservation.Welfare.welfare`, `Reservation.Welfare.welfare_eq`, `Reservation.Welfare.welfare_strictMonoOn` |
| p. 105 | planner: `ε_R* = 0`; `q*_ε` with `εu'(q*_ε) = c'(q*_ε)`, increasing in `ε` | `Reservation.Planner.HasRoot`, `Reservation.Planner.epsPrefs`, `Reservation.Planner.qstarEps`, `Reservation.Planner.qstarEps_isMaxOn`, `Reservation.Planner.eq_qstarEps`, `Reservation.Planner.planner_surplus_pos`, `Reservation.Planner.planner_trades_iff`, `Reservation.Planner.qstarEps_mono`, `Reservation.Planner.epsPrefs_smooth`, `Reservation.Planner.qstarEps_foc`, `Reservation.Planner.qstarEps_strictMonoOn` |
| pp. 105–107 | the inefficiencies: no trade below `ε_R`, too much trade on `[ε_R, ε̃)`, too little above `ε̃` | `Reservation.Planner.epsTilde`, `Reservation.Planner.foc_neg_iff`, `Reservation.Planner.foc_pos_iff`, `Reservation.Planner.no_trade_inefficiency`, `Reservation.Planner.too_much_trade_at_epsR`, `Reservation.Planner.qstarEps_lt_iff`, `Reservation.Planner.lt_qstarEps_iff`, `Reservation.Planner.epsR_lt_epsTilde` |
| instances | `u = 2√q, c = q` satisfies `Reservation.Value.AllRoots`, `q*_ε = ε²`; `u = q + 2√q, c = 2q` | `Reservation.Instances.sqrtLinear_allRoots`, `Reservation.Instances.sqrtLinear_qstarEps`, `Reservation.Instances.boundedPrefs`, `Reservation.Instances.boundedPrefs_epsR_lt_two` |

## §5.1.2 Lotteries, (5.10)–(5.14), pp. 107–109 (Lotteries)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 107, eq. (5.10) | the lottery offer and its two cases; trade in every match, `q_ε ≤ q*_ε` | `Lotteries.Offer.lotQ`, `Lotteries.Offer.lotProb`, `Lotteries.Offer.LotFeasible`, `Lotteries.Offer.lotObj`, `Lotteries.Offer.lotQ_eq_tq`, `Lotteries.Offer.lottery_isMaxOn`, `Lotteries.Offer.lottery_unique`, `Lotteries.Offer.lotQ_of_le`, `Lotteries.Offer.lotQ_of_lt`, `Lotteries.Offer.lotQ_pos`, `Lotteries.Offer.lotQ_le_qstarEps` |
| p. 108, eqs. (5.11)–(5.12) | equivalence; the buyer's surplus | `Lotteries.Equilibrium.Eq511`, `Lotteries.Equilibrium.Eq512`, `Lotteries.Equilibrium.eq511_iff_eq512`, `Lotteries.Surplus.lotS`, `Lotteries.Surplus.lotS_eq_tS`, `Lotteries.Surplus.lotS_mono_eps`, `Lotteries.Surplus.lotS_monotoneOn`, `Lotteries.Surplus.lotS_concaveOn`, `Lotteries.Surplus.integrable_lotS`, `Lotteries.Equilibrium.lotS_eq_ite` |
| p. 108, eq. (5.13) | the split at `ε̃`; the right side nondecreasing, concave, infinite slope at `0`, bounded; unique `φ` | `Lotteries.Surplus.L`, `Lotteries.Equilibrium.satSet`, `Lotteries.Equilibrium.qstarEps_monotone`, `Lotteries.Equilibrium.isLowerSet_satiated`, `Lotteries.Equilibrium.L_eq_split`, `Lotteries.Surplus.L_le`, `Lotteries.Surplus.L_ge`, `Lotteries.Surplus.L_monotoneOn`, `Lotteries.Surplus.L_concaveOn`, `Lotteries.Surplus.L_continuousOn`, `Lotteries.Surplus.tendsto_L_div`, `Lotteries.Surplus.exists_gt_mul_ucinv`, `Lotteries.Equilibrium.existsUnique_eq512`, `Lotteries.Equilibrium.L_not_strictMono` |
| p. 109, eq. (5.14) | `q = q*` iff `c(q*) ≤ σu(q*)/(r+σ)` | `Lotteries.Equilibrium.qstarEps_one`, `Lotteries.Equilibrium.eq514_iff`, `Lotteries.Equilibrium.lotQ_eq_qstar_iff` |

## §5.1.3 Divisible money, (5.15)–(5.18), pp. 110–111 (DivisibleShocks)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 110, eq. (5.15) | the offer and its cases | `DivisibleShocks.DivOffer.DivFeasible`, `DivisibleShocks.DivOffer.divObj`, `DivisibleShocks.DivOffer.divD`, `DivisibleShocks.DivOffer.divOffer_isMaxOn`, `DivisibleShocks.DivOffer.divOffer_unique`, `DivisibleShocks.DivOffer.divOffer_cases`, `DivisibleShocks.DivOffer.divQ_pos_le` |
| pp. 110–111, eqs. (5.16)–(5.17) | reduction; concave objective; unique `φ > 0` | `DivisibleShocks.Demand.demandObj`, `DivisibleShocks.Demand.eq516_bracket`, `DivisibleShocks.Demand.demandObj_concave`, `DivisibleShocks.Demand.exists_isMaxOn_demand`, `DivisibleShocks.Demand.lotS_mid_gt`, `DivisibleShocks.Demand.isMaxOn_demand_unique`, `DivisibleShocks.Demand.zstar`, `DivisibleShocks.Demand.isMaxOn_m_iff`, `DivisibleShocks.Demand.existsUnique_phi` |
| p. 111, eq. (5.18) | the FOC (differentiation under the integral, with the kink at `c(q*_ε)`); right side decreasing | `DivisibleShocks.FOC.gd`, `DivisibleShocks.FOC.lotD`, `DivisibleShocks.FOC.intD`, `DivisibleShocks.FOC.Eq518`, `DivisibleShocks.FOC.intD_eq`, `DivisibleShocks.FOC.hasDerivAt_lotS`, `DivisibleShocks.FOC.gd_antitoneOn`, `DivisibleShocks.FOC.lotD_antitone`, `DivisibleShocks.FOC.hasDerivAt_L`, `DivisibleShocks.FOC.eq518_of_isMaxOn`, `DivisibleShocks.FOC.isMaxOn_of_eq518`, `DivisibleShocks.FOC.intD_antitoneOn` |
| p. 111 | for `r > 0`, `q_ε < q*_ε` for some `ε` | `DivisibleShocks.FOC.too_little_trade` |
| p. 111 | as `r → 0`, `q_ε → q*_ε`, uniformly on bounded support | `DivisibleShocks.Limit.lotQ_eq_cinv_min`, `DivisibleShocks.Limit.L_gap`, `DivisibleShocks.Limit.tendsto_divQ`, `DivisibleShocks.Limit.eventually_uniform_divQ` |

## Appendix 1: holdings in {0, 1}, pp. 121–122 (IndivisibleHoldings)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 121 | thresholds `ε_{R,d}`, increasing in `d` | `IndivisibleHoldings.gstep`, `IndivisibleHoldings.epsRd`, `IndivisibleHoldings.epsRd_succ`, `IndivisibleHoldings.epsRd_one`, `IndivisibleHoldings.gstep_pos`, `IndivisibleHoldings.gstep_succ_lt`, `IndivisibleHoldings.epsRd_lt_succ`, `IndivisibleHoldings.epsRd_strictMono`, `IndivisibleHoldings.spend_iff` |
| p. 121 | the value `υ(m)` of `m` units | `IndivisibleHoldings.payoff`, `IndivisibleHoldings.delta`, `IndivisibleHoldings.best`, `IndivisibleHoldings.upsilon`, `IndivisibleHoldings.best_attained`, `IndivisibleHoldings.best_isGreatest`, `IndivisibleHoldings.best_eq_of_mem` |
| p. 122 | the three formulas for `υ(m) − υ(m−1)`; decreasing | `IndivisibleHoldings.upsilon_succ_sub`, `IndivisibleHoldings.upsilon_succ_sub_tail`, `IndivisibleHoldings.upsilon_succ_sub_layercake`, `IndivisibleHoldings.marginal_antitone`, `IndivisibleHoldings.marginal_strictAnti` |
| p. 122 | the optimality inequalities; one unit optimal when `M < 1` | `IndivisibleHoldings.marginal_ge_iff`, `IndivisibleHoldings.marginal_le_iff`, `IndivisibleHoldings.holdings_optimal` |

## §5.2 Portability, (5.19)–(5.25), pp. 111–115 (Portability)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 112, eq. (5.20) | DM value with a carrying cost | `Portability.eq_520` |
| p. 112, eqs. (5.19)–(5.21) | CM objective; it is the Chapter 4 problem (4.13) at the effective price `φ_t + βκ` | `Portability.cm_objective_eq`, `Portability.portObj_eq_521`, `Portability.portObj_eq_buyerObj`, `Portability.portObj_zero_kappa` |
| p. 112 | holding money is costly iff `βφ_{t+1} < φ_t + βκ` | `Portability.cost_pos_iff` |
| p. 112, eqs. (5.22)–(5.23) | the problem in `q`; FOC, `d = m`; unique, empty or half-line solutions | `Portability.portObj_eq_522`, `Portability.foc_523`, `Portability.portArgmax_of_gt`, `Portability.portArgmax_eq_empty`, `Portability.portArgmax_of_eq` |
| p. 112, eq. (5.24) | market clearing ⇔ `φ_t = Γ(φ_{t+1}) − βκ` | `Portability.portMarketClears_iff`, `Portability.Gamma_eq_524`, `Portability.isPortPath_iff` |
| p. 112 | `φ = 0` does not solve (5.24) for `κ > 0`; the corner nonmonetary equilibrium | `Portability.zero_not_solves_524`, `Portability.zero_not_isPortPath`, `Portability.not_portMarketClears_zero`, `Portability.portArgmax_zero`, `Portability.portAggDemand_zero` |
| p. 113, eq. (5.25) | steady state | `Portability.steady_iff_525` |
| pp. 114–115 | `κ < 0`: the price is at least the fundamental value `−βκ/(1−β)`; no nonmonetary equilibrium | `Portability.fundamental_le_of_le`, `Portability.IsPortPath.fundamental_le`, `Portability.fundamental_pos`, `Portability.zero_not_isPortPath_of_neg`, `Portability.portArgmax_zero_of_neg` |

## §5.2 The example, (5.26)–(5.27), pp. 113–115 (PortabilityExample)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 113, eq. (5.26) | (5.25) ⇔ (5.26) for `c = q`, `σ = 1`, `u = q^(1−a)/(1−a)` | `PortabilityExample.eq_525_iff_526`, `PortabilityExample.steady_iff_526`, `PortabilityExample.eq_526_iff` |
| p. 113 | the left side is strictly concave: at most two roots | `PortabilityExample.net_strictConcaveOn`, `PortabilityExample.not_three_roots`, `PortabilityExample.chord_lt` |
| p. 113 | threshold `κ̄ = a·q_m^(1−a)`: two roots iff `κM < κ̄`, one at `κ̄`, none above | `PortabilityExample.kbar`, `PortabilityExample.qm`, `PortabilityExample.net_le_kbar`, `PortabilityExample.net_qm`, `PortabilityExample.two_roots_iff`, `PortabilityExample.exists_roots`, `PortabilityExample.no_root_of_gt`, `PortabilityExample.lowRoot_unique`, `PortabilityExample.highRoot_unique`, `PortabilityExample.roots_of_eq_kbar` |
| p. 113 | `a = 1/2`: `κ̄ = 1/(4(1+r))`, the printed closed forms are the roots, two iff `4(1+r)κM < 1` | `PortabilityExample.kbar_half`, `PortabilityExample.qHf`, `PortabilityExample.qLf`, `PortabilityExample.qHf_spec`, `PortabilityExample.qLf_spec`, `PortabilityExample.sqrt_root_iff`, `PortabilityExample.qLf_pos_lt_qHf`, `PortabilityExample.two_roots_iff_half`, `PortabilityExample.two_roots_instance` |
| p. 114 | two objects: a steady state for the costlier one implies one for the cheaper, not conversely | `PortabilityExample.ExistsSS`, `PortabilityExample.existsSS_iff`, `PortabilityExample.two_objects`, `PortabilityExample.two_objects_converse_false` |
| p. 114 | `q_H` decreasing and `q_L` increasing in `κ` and `M` | `PortabilityExample.highRoot_anti`, `PortabilityExample.lowRoot_mono`, `PortabilityExample.highRoot_anti_kappa`, `PortabilityExample.highRoot_anti_M`, `PortabilityExample.lowRoot_mono_kappa`, `PortabilityExample.lowRoot_mono_M` |
| p. 114, eq. (5.27) | the dynamics from (5.24) | `PortabilityExample.G`, `PortabilityExample.eq_527`, `PortabilityExample.isPortPath_iff_527`, `PortabilityExample.G_sub_self`, `PortabilityExample.G_root` |
| p. 114 | `G'(q_L) > 1 > G'(q_H)` | `PortabilityExample.hasDerivAt_G`, `PortabilityExample.one_lt_deriv_G_low`, `PortabilityExample.deriv_G_high_lt_one` |
| p. 114, Fig. 5.5 | paths from below `q_H` converge to `q_L` (a continuum); above `q_H` unbounded; only the stationary path stays at `q_H` | `PortabilityExample.tendsto_lowRoot`, `PortabilityExample.exists_path`, `PortabilityExample.unbounded_of_gt_high`, `PortabilityExample.tendsto_highRoot_iff` |
| pp. 114–115 | `κ < 0`: a unique positive root, below `q* = 1` iff `−κM < r`; the unique bounded path is stationary | `PortabilityExample.commodity_root`, `PortabilityExample.commodity_root_lt_one`, `PortabilityExample.commodity_unique_path` |
| p. 113 | "a < 1" must be `0 < a < 1` | `PortabilityExample.net_convexOn_of_nonpos`, `PortabilityExample.printed_at_most_one_root`, `PortabilityExample.printed_a_zero_no_root`, `PortabilityExample.printed_a_zero_not_strictConcave`, `PortabilityExample.printed_a_neg_one_not_concave` |

## §5.3 Recognizability, (5.28)–(5.38), pp. 115–119 (Counterfeiting)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 116, eqs. (5.28)–(5.30) | genuine money is preferred iff `φd ≤ k` | `Counterfeiting.counterfeit_le_genuine_iff` |
| p. 117, eqs. (5.31)–(5.33) | the constrained offer: unique for every `k ≥ 0` | `Counterfeiting.offerObj`, `Counterfeiting.CFeas`, `Counterfeiting.cOffer`, `Counterfeiting.cOffer_isMaxOn`, `Counterfeiting.cOffer_unique`, `Counterfeiting.isMaxOn_iff` |
| p. 118, eqs. (5.34)–(5.37) | the regimes `k ≥ k̄` and `k < k̄` | `Counterfeiting.ratio_qr`, `Counterfeiting.eq_qr_iff`, `Counterfeiting.cOffer_of_le`, `Counterfeiting.cOffer_of_lt` |
| p. 118, eq. (5.38) | `k̄` unique; the regimes meet at `k̄` | `Counterfeiting.kbar`, `Counterfeiting.eq_538_iff`, `Counterfeiting.cinv_kbar`, `Counterfeiting.kbar_mem` |
| pp. 118–119, Fig. 5.6 | `q = min(q_r, c⁻¹(k))`; `q` and `φ` strictly increasing in `k` below `k̄`, constant above; existence for every `k > 0`; no counterfeiting in equilibrium | `Counterfeiting.cq_eq_min`, `Counterfeiting.cq_strictMonoOn`, `Counterfeiting.cphi_strictMonoOn`, `Counterfeiting.cphi_of_lt`, `Counterfeiting.cq_of_le`, `Counterfeiting.cphi_of_le`, `Counterfeiting.exists_monetary`, `Counterfeiting.no_counterfeiting` |
| instance | `u = 2√q, c = q`: `q_r = k̄ = (1/(1+r))²` | `Counterfeiting.sqrtLinear_kbar` |

## Appendix 2: Shi–Trejos–Wright, (5.39)–(5.45), pp. 122–125 (ShiTrejosWright)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 123–124, eqs. (5.39)–(5.42) | the Bellman equations ⇔ `V₀ = 0`, `V₁ = c(q)`, (5.42) | `ShiTrejosWright.bellman_iff`, `ShiTrejosWright.s_pos`, `ShiTrejosWright.kSTW_mem` |
| p. 124 | `q = 0` always solves; a unique `q > 0`; the same condition as (5.7) | `ShiTrejosWright.qSTW`, `ShiTrejosWright.qSTW_spec`, `ShiTrejosWright.existsUnique_542`, `ShiTrejosWright.eq_542_iff`, `ShiTrejosWright.eq_542_iff_57` |
| p. 124 | `q` increasing in `σ`, decreasing in `M` and `r` | `ShiTrejosWright.qSTW_strictMonoOn_sigma`, `ShiTrejosWright.qSTW_strictAntiOn_M`, `ShiTrejosWright.qSTW_strictAntiOn_r` |
| p. 124, eqs. (5.43)–(5.45) | the ODE | `ShiTrejosWright.f`, `ShiTrejosWright.eq_545_iff`, `ShiTrejosWright.eq_544` |
| p. 125, Fig. 5.7 | the phase line: through `0`, strictly convex, unique positive zero `q_ss` | `ShiTrejosWright.f_zero`, `ShiTrejosWright.f_strictConvexOn`, `ShiTrejosWright.f_eq`, `ShiTrejosWright.f_neg_iff`, `ShiTrejosWright.f_pos_iff`, `ShiTrejosWright.f_eq_zero_iff`, `ShiTrejosWright.f_nonpos` |
| p. 125 | from `(0, q_ss)`: nonincreasing, strictly decreasing while positive, `→ 0` | `ShiTrejosWright.le_init`, `ShiTrejosWright.antitoneOn`, `ShiTrejosWright.strictly_decreasing_while_pos`, `ShiTrejosWright.strictAntiOn_of_pos`, `ShiTrejosWright.exists_lt`, `ShiTrejosWright.tendsto_zero`, `ShiTrejosWright.sqrtPath_not_strictAntiOn` |
| p. 125 | from above `q_ss`: at least linear growth, unbounded, surplus eventually negative | `ShiTrejosWright.f_le_of_ge`, `ShiTrejosWright.linear_lower_bound`, `ShiTrejosWright.tendsto_atTop`, `ShiTrejosWright.eventually_surplus_neg` |
| instance | `u = 2√q, r = s = 1`: `q_ss = 1` and a continuum of explicit solutions | `ShiTrejosWright.sqrtLinear_qss`, `ShiTrejosWright.sqrtPath`, `ShiTrejosWright.hasDerivAt_sq_max`, `ShiTrejosWright.sqrtPath_hasDerivAt`, `ShiTrejosWright.sqrt_continuum`, `ShiTrejosWright.sqrtPath_eq_zero`, `ShiTrejosWright.log_pos_absorb` |



## Supporting definitions and lemmas

Auxiliary declarations used in the proofs above (positivity, measurability, continuity,
structure fields, intermediate identities); each carries a docstring with its book reference.

| Module | Lean |
| --- | --- |
| Reservation | `Reservation.Rule.ucinv_pos`, `Reservation.Rule.ucinv_zero`, `Reservation.Rule.epsR_pos`, `Reservation.Rule.epsR_eq_c_div_u`, `Reservation.Rule.epsR_mul_ucinv`, `Reservation.Shock.ShockDist.mk`, `Reservation.Shock.ShockDist.isProb`, `Reservation.Shock.ShockDist.nonneg`, `Reservation.Shock.ShockDist.integrable`, `Reservation.Shock.ShockDist.mean_pos`, `Reservation.Shock.integrable_posPart`, `Reservation.Shock.tailInt_nonneg`, `Reservation.Shock.tailInt_le_add`, `Reservation.Value.eq58_iff_tailInt`, `Reservation.Value.resUtil_spec`, `Reservation.Value.eq_resUtil`, `Reservation.Value.phi55_spec`, `Reservation.Planner.qstarEps_eq`, `Reservation.Planner.qstarEps_pos`, `Reservation.Planner.hasRoot_of_allRoots` |
| Lotteries | `Lotteries.Offer.epsPrefs_cinv`, `Lotteries.Surplus.qstarEps_of_not`, `Lotteries.Surplus.qstarEps_nonneg`, `Lotteries.Surplus.lotQ_nonneg`, `Lotteries.Surplus.lotS_of_nonpos`, `Lotteries.Surplus.lotS_ge_of_hasRoot`, `Lotteries.Surplus.lotS_nonneg`, `Lotteries.Surplus.lotS_le`, `Lotteries.Surplus.lotS_ge`, `Lotteries.Surplus.lotS_of_not`, `Lotteries.Surplus.lotS_zero`, `Lotteries.Surplus.lotS_measurable`, `Lotteries.Surplus.L_zero`, `Lotteries.Surplus.L_nonneg`, `Lotteries.Surplus.L_continuousOn_Ioi`, `Lotteries.Equilibrium.c_qstarEps_monotone`, `Lotteries.Equilibrium.measurableSet_satSet`, `Lotteries.Equilibrium.hasRoot_one` |
| DivisibleShocks | `DivisibleShocks.Demand.lotS_of_le_c`, `DivisibleShocks.Demand.zstar_spec`, `DivisibleShocks.FOC.gd_pos`, `DivisibleShocks.FOC.lotD_nonneg` |
| IndivisibleHoldings | `IndivisibleHoldings.gstep_antitone`, `IndivisibleHoldings.payoff_succ`, `IndivisibleHoldings.payoff_zero`, `IndivisibleHoldings.delta_antitone`, `IndivisibleHoldings.best_succ`, `IndivisibleHoldings.payoff_le_best`, `IndivisibleHoldings.integrable_gain`, `IndivisibleHoldings.integrable_best` |
| Portability | `Portability.tS_zero`, `Portability.portObj`, `Portability.portArgmax`, `Portability.portArgmax_eq`, `Portability.PortMarketClears`, `Portability.IsPortPath` |
| PortabilityExample | `PortabilityExample.le_chord`, `PortabilityExample.net`, `PortabilityExample.net_zero`, `PortabilityExample.net_one`, `PortabilityExample.net_continuous`, `PortabilityExample.qm_pos`, `PortabilityExample.qm_rpow`, `PortabilityExample.qm_lt_one`, `PortabilityExample.rpow_one_sub`, `PortabilityExample.kbar_pos`, `PortabilityExample.net_isMaxOn`, `PortabilityExample.eq_qm_of_net_eq`, `PortabilityExample.net_strictMonoOn`, `PortabilityExample.net_strictAntiOn`, `PortabilityExample.IsLowRoot`, `PortabilityExample.IsHighRoot`, `PortabilityExample.root_cases`, `PortabilityExample.rpow_half`, `PortabilityExample.lowRoot_lt_qm`, `PortabilityExample.qm_lt_highRoot`, `PortabilityExample.beta_mul_one_add_rate`, `PortabilityExample.G_strictMonoOn`, `PortabilityExample.G_continuous`, `PortabilityExample.G_zero`, `PortabilityExample.one_sub_mul_qm_rpow`, `PortabilityExample.net_lt_of_lt_low`, `PortabilityExample.net_lt_of_gt_high`, `PortabilityExample.le_net_of_mem`, `PortabilityExample.lt_net_of_mem`, `PortabilityExample.limit_fixed`, `PortabilityExample.commodity_lt_net`, `PortabilityExample.commodity_net_lt` |
| Counterfeiting | `Counterfeiting.genuineValue`, `Counterfeiting.counterfeitValue`, `Counterfeiting.qr`, `Counterfeiting.offerObj_eq`, `Counterfeiting.one_sub_beta`, `Counterfeiting.qr_mem`, `Counterfeiting.g_le_tS`, `Counterfeiting.offerObj_le`, `Counterfeiting.offerObj_cinv`, `Counterfeiting.eq_cinv_of_eq`, `Counterfeiting.demand_isMaxOn_iff`, `Counterfeiting.demand_strictMonoOn`, `Counterfeiting.cq`, `Counterfeiting.cphi` |
| ShiTrejosWright | `ShiTrejosWright.continuousOn_of_deriv` |

## Not formalised

Jevons quotations, the history of coins and counterfeiting, Figures 5.1–5.7 (their content is in
the theorems), §5.4 Further readings, and the informal welfare comparison of a commodity-money
system (p. 115). Also: the Bellman algebra (5.1)–(5.4), which enters through the stationary
simplification `βV₁ = φ` ((5.5) and (5.6) are the definitions, as in the other chapters); the
conditional-expectation rewriting of (5.8); the ask/bid-price discussion (its content is
`Reservation.Rule.surplus_nonneg_iff`); the remark on the extensive margin with divisible money;
market clearing and existence of `φ` in Appendix 1 (not proved there either); the general
"steady state no longer unique" beyond the example; the satiated branch of (5.24) in the
commodity-money example when `−κM ≥ r`; existence of solutions of the ODE (5.45) in general
(solutions are given, with `q ≥ 0`; an explicit continuum for `u = 2√q`). In (5.24) sellers also
pay the carrying cost on money they hold, which the book leaves implicit.
