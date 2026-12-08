# Source map: Nosal and Rocheteau (2011), Chapter 12, Liquidity and Trading Frictions

Every numbered equation and precise claim of Chapter 12 (pp. 317–338), with the Lean statement.
Book pages; Lean names relative to the namespace `NosalRocheteau.OTCMarkets`. Investor types are a
finite type `ι` with Finset sums; the flow Bellman equation (12.1) is the definition of the value
function. From the cores only the Nash split of a transferable surplus is reused. Departures from
the printed text are in [corrections.md](corrections.md).

## §12.1–12.2 The environment, the Nash solution and the value function, (12.1)–(12.14), pp. 318–325 (Valuation)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 319 | the economy and technologies `f_i`, with instances | `Valuation.Econ`, `Valuation.Tech`, `Valuation.SmoothTech`, `Valuation.uniformEcon`, `Valuation.cobbDouglas`, `Valuation.cobbDouglasSmooth` |
| p. 320, eq. (12.1) | the flow Bellman equation (the definition of `V_i`) | `Valuation.Bellman121` |
| p. 321, eqs. (12.3)–(12.7) | the Nash solution: `k'` maximises `V − pk'`, `φ = θS`, every `θ ∈ [0,1]` | `Valuation.nashObj`, `Valuation.NashFeasible`, `Valuation.nash_isMax_iff` |
| pp. 321–322, eq. (12.8) | the fee turns (12.1) into (12.8): contact rate `σ(1−θ)` | `Valuation.Bellman128`, `Valuation.nashFee`, `Valuation.bellman121_iff_bellman128`, `Valuation.bellman128_iff_fee_zero` |
| p. 322, eqs. (12.9)–(12.12) | the linear system; the closed form with `f̄_i`; existence and uniqueness | `Valuation.Sys129`, `Valuation.omega`, `Valuation.bellman128_iff_sys129`, `Valuation.gam`, `Valuation.closedV`, `Valuation.sum_sys129`, `Valuation.sys129_iff`, `Valuation.fbar`, `Valuation.avg_fbar`, `Valuation.closedV_sub_eq`, `Valuation.value_unique`, `Valuation.gamSol`, `Valuation.value_exists` |
| pp. 322–323, eq. (12.13) | `f̄_i` strictly concave; `k_i` unique; `V` strictly concave | `Valuation.strictConcaveOn_sub_linear`, `Valuation.fbar_strictConcaveOn`, `Valuation.fbar_strictMonoOn`, `Valuation.fbar_continuousOn`, `Valuation.fbar_argmax_unique`, `Valuation.closedV_strictConcaveOn`, `Valuation.closedV_isMaxOn_iff`, `Valuation.isMaxOn_unique` |
| p. 323, eq. (12.14) | the fee | `Valuation.fee_eq_1214` |
| p. 322 | `f̄ → f` as `σ → ∞` (needs `θ < 1`) | `Valuation.tendsto_fbar`, `Valuation.tendsto_fbar_sigma`, `Valuation.not_tendsto_fbar_theta_one` |
| p. 325 | `k_i = f̄'⁻¹(rp)`, decreasing and continuous in `p` | `Valuation.IsMarginal`, `Valuation.margInv`, `Valuation.tendsto_margInv_zero`, `Valuation.tendsto_margInv_atTop`, `Valuation.tendsto_margInv_of_tendsto`, `Valuation.marginal_argmax`, `Valuation.fbar_hasDerivAt`, `Valuation.fbar_isMarginal`, `Valuation.demand`, `Valuation.demand_spec`, `Valuation.demand_strict_max`, `Valuation.demand_isMaxOn`, `Valuation.demand_unique`, `Valuation.demand_strictAntiOn`, `Valuation.demand_continuousOn` |

## §12.2 The steady state, (12.15)–(12.20), pp. 323–326 (SteadyState)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 320, eq. (12.2) | the dealers' value | `SteadyState.dealerValue`, `SteadyState.dealerValue_nonneg` |
| pp. 323–325, eqs. (12.15)–(12.18) | the unique probability solution of the flow balance; marginals `π`; symmetry | `SteadyState.FlowBalance`, `SteadyState.nss`, `SteadyState.rowSum`, `SteadyState.colSum`, `SteadyState.flowBalance_iff_sums`, `SteadyState.flowBalance_iff`, `SteadyState.nss_row_sum`, `SteadyState.nss_col_sum`, `SteadyState.nss_symm` |
| p. 325 | `∂n_ij/∂σ < 0`; `∂n_ii/∂σ > 0` iff `π_i < 1` | `SteadyState.hasDerivAt_nss_offdiag`, `SteadyState.hasDerivAt_nss_diag`, `SteadyState.deriv_nss_diag_pos_iff`, `SteadyState.pi_lt_one_of_ne`, `SteadyState.nss_diag_const_of_subsingleton` |
| p. 325, eq. (12.19) | market clearing; a unique price | `SteadyState.clearing_1219`, `SteadyState.aggDemand`, `SteadyState.tendsto_aggDemand_zero`, `SteadyState.tendsto_aggDemand_atTop`, `SteadyState.existsUnique_clearing`, `SteadyState.clearingPrice`, `SteadyState.steadyState_existsUnique` |
| p. 326, eq. (12.20) | `σ → ∞` (`θ < 1`): demands and price Walrasian, fees `→ 0`, `n_ii → π_i`, `n_ij → 0` | `SteadyState.tendsto_clearingPrice`, `SteadyState.tendsto_demand_sigma`, `SteadyState.tendsto_price_sigma`, `SteadyState.tendsto_eqDemand_sigma`, `SteadyState.tendsto_fbar_comp`, `SteadyState.tendsto_fee_sigma`, `SteadyState.fee_theta_one_const`, `SteadyState.not_tendsto_fee_theta_one`, `SteadyState.tendsto_nss_diag`, `SteadyState.tendsto_nss_offdiag` |

## §12.3 Asset prices, (12.21)–(12.25), pp. 326–329 (AssetPrices)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 326, eq. (12.21) | Cobb–Douglas demand; the power-mean form | `AssetPrices.ab`, `AssetPrices.wt`, `AssetPrices.fbar_mul`, `AssetPrices.ab_eq`, `AssetPrices.demand_cd`, `AssetPrices.demand_cd_powerMean` |
| pp. 326–327 | `k_j` rises with `σ` iff `A_j > Ā` (needs `θ < 1`) | `AssetPrices.ab_lt_iff`, `AssetPrices.ab_gt_iff`, `AssetPrices.demand_cd_lt_iff`, `AssetPrices.demand_cd_gt_iff`, `AssetPrices.demand_theta_one`, `AssetPrices.cd_theta_one_counterex` |
| p. 327, eq. (12.22) | the price; the bracketed terms have constant mean | `AssetPrices.priceCD`, `AssetPrices.priceCD_eq_1222`, `AssetPrices.aggDemand_priceCD`, `AssetPrices.clearingPrice_cd`, `AssetPrices.avg_bracket` |
| pp. 327–328 | `p` nondecreasing in `σ`, strictly if `θ < 1` and `A` not constant (Jensen) | `AssetPrices.convex_spread_le`, `AssetPrices.strictConvex_spread_lt`, `AssetPrices.strictConvexOn_scaled_rpow`, `AssetPrices.priceCD_mono`, `AssetPrices.priceCD_strictMono` |
| pp. 328–329, eqs. (12.23)–(12.24) | log case: `p = Ā/(r(1+K))`, independent of `σ`, `θ` | `AssetPrices.log_isMaxOn`, `AssetPrices.log_foc`, `AssetPrices.price_log_1224`, `AssetPrices.price_log_exists` |
| p. 329, eq. (12.25) | linear case; `∂p/∂σ > 0` iff `θ < 1`; `∂p/∂θ < 0`; `∂p/∂δ < 0` | `AssetPrices.LinEq`, `AssetPrices.linear_equilibrium_iff`, `AssetPrices.linPrice`, `AssetPrices.linear_price_1225`, `AssetPrices.avg_lt_top`, `AssetPrices.hasDerivAt_linPrice_sigma`, `AssetPrices.linPrice_sigma_deriv_pos_iff`, `AssetPrices.hasDerivAt_linPrice_theta`, `AssetPrices.hasDerivAt_linPrice_delta` |

## §12.4 Fees and spreads, (12.26)–(12.27), pp. 329–332 (FeesSpreads)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 330, eq. (12.26) | the Cobb–Douglas fee in equilibrium; positive for intermediate `σ` | `FeesSpreads.cd_strict_max`, `FeesSpreads.abW`, `FeesSpreads.Mw`, `FeesSpreads.kW`, `FeesSpreads.rpW`, `FeesSpreads.bracketW`, `FeesSpreads.wtR`, `FeesSpreads.feeW`, `FeesSpreads.kW_eq`, `FeesSpreads.bracketW_nonneg`, `FeesSpreads.bracketW_le`, `FeesSpreads.kW_ne`, `FeesSpreads.fee_1226`, `FeesSpreads.rp_cd_eq`, `FeesSpreads.demand_cd_eq_kW`, `FeesSpreads.fee_cd_eq_feeW`, `FeesSpreads.feeW_nonneg`, `FeesSpreads.feeW_pos`, `FeesSpreads.feeW_le` |
| p. 330 | fee `→ 0` as `σ → ∞` and in the patient regime `r + s → 0`; not as `σ → 0` with `r > 0` fixed | `FeesSpreads.tendsto_bracketW`, `FeesSpreads.tendsto_feeW_sigma_atTop`, `FeesSpreads.tendsto_feeW_patient`, `FeesSpreads.tendsto_feeW_sigma_zero`, `FeesSpreads.not_tendsto_feeW_sigma_zero` |
| p. 331 | the linear limit `α → 1`; (12.27) as that limit | `FeesSpreads.tendsto_beta`, `FeesSpreads.Dnorm`, `FeesSpreads.tendsto_kW_alpha_one_off`, `FeesSpreads.tendsto_kW_alpha_one_top`, `FeesSpreads.tendsto_rpW_alpha_one`, `FeesSpreads.tendsto_feeW_alpha_one_zero`, `FeesSpreads.tendsto_feeW_alpha_one_1227` |
| p. 331, eq. (12.27) | linear economy: fees zero except states `(I, j < I)`; bid below ask | `FeesSpreads.linFee`, `FeesSpreads.linFee_eq_zero`, `FeesSpreads.linFee_1227`, `FeesSpreads.bid_eq`, `FeesSpreads.bid_lt` |
| pp. 331–332 | the spread: decreasing in `σ` (needs `θ < 1`) and `δ`, increasing in `θ` and the productivity gap | `FeesSpreads.spread`, `FeesSpreads.hasDerivAt_spread_sigma`, `FeesSpreads.spread_theta_one`, `FeesSpreads.hasDerivAt_spread_delta`, `FeesSpreads.hasDerivAt_spread_theta`, `FeesSpreads.spread_strictMono_gap` |

## §12.5 Trading delays and free entry, (12.28)–(12.31), pp. 332–336 (FreeEntry)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 332, eqs. (12.28)–(12.29) | `Σ n_ij(k_j − k_i) = 0`; the average fee; `θ = 0` ⇒ no entry | `FreeEntry.nss_eq_add`, `FreeEntry.sum_nss_mul`, `FreeEntry.sum_nss_diff`, `FreeEntry.avgFee_1229`, `FreeEntry.FreeEntry1228`, `FreeEntry.no_entry_theta_zero` |
| pp. 332–333 | existence needs `σ(υ)/υ → ∞` at `0⁺` (or profit above `κ` somewhere); `κ → 0` ⇒ `υ → ∞` | `FreeEntry.Matching`, `FreeEntry.profit`, `FreeEntry.exists_entry_of_lt`, `FreeEntry.exists_entry`, `FreeEntry.tendsto_entry_kappa_zero` |
| pp. 332–335 | the counterexample `σ(υ) = 2√(1+υ) − 2`: no entry for any `θ ∈ (0,1]` | `FreeEntry.sigmaC`, `FreeEntry.sigmaC_matching`, `FreeEntry.sigmaC_hasDerivAt`, `FreeEntry.sigmaC_ratio_lt_one`, `FreeEntry.sigmaC_ratio_tendsto_one`, `FreeEntry.no_entry_sigmaC`, `FreeEntry.no_entry_1230_sigmaC`, `FreeEntry.no_entry_1231_sigmaC` |
| p. 333, eq. (12.30) | `θ = 1`: uniqueness, `dυ/dκ < 0`, existence (corrected) | `FreeEntry.C1230`, `FreeEntry.avgFee_theta_one`, `FreeEntry.C1230_nonneg`, `FreeEntry.lhs1230`, `FreeEntry.lhs1230_strictAntiOn`, `FreeEntry.entry_unique_1230`, `FreeEntry.entry_kappa_anti_1230`, `FreeEntry.entry_exists_1230` |
| p. 334, eq. (12.31) | linear technology: uniqueness; `∂υ/∂κ < 0`, `∂υ/∂θ > 0`, `∂υ/∂K > 0`; the `δ` effect has both signs | `FreeEntry.fee1231`, `FreeEntry.avgFee_1231`, `FreeEntry.lhs1231`, `FreeEntry.lhs1231_strictAntiOn`, `FreeEntry.entry_unique_1231`, `FreeEntry.entry_shift`, `FreeEntry.entry_kappa_anti_1231`, `FreeEntry.entry_theta_mono_1231`, `FreeEntry.entry_K_mono_1231`, `FreeEntry.fee1231_delta_sub`, `FreeEntry.entry_delta_1231`, `FreeEntry.sqrt_matching`, `FreeEntry.sqrt_ratio_tendsto`, `FreeEntry.entry_exists_1231`, `FreeEntry.entry_delta_both_signs` |
| pp. 335–336 | linear matching `σ₀υ`: none, all, or indifference | `FreeEntry.linear_matching_profit` |

## Supporting definitions and lemmas

Auxiliary declarations used in the proofs above (positivity, continuity, measurability,
structure fields, intermediate identities); each carries a docstring with its book reference.

| Module | Lean |
| --- | --- |
| Valuation | `Valuation.Econ.mk`, `Valuation.Econ.r`, `Valuation.Econ.δ`, `Valuation.Econ.π`, `Valuation.Econ.r_pos`, `Valuation.Econ.δ_pos`, `Valuation.Econ.π_pos`, `Valuation.Econ.π_sum`, `Valuation.Tech.mk`, `Valuation.Tech.f`, `Valuation.Tech.mono`, `Valuation.Tech.concave`, `Valuation.Tech.cont`, `Valuation.avg`, `Valuation.avg_const`, `Valuation.avg_add`, `Valuation.avg_smul`, `Valuation.avg_sub`, `Valuation.IsMarginal.mk`, `Valuation.IsMarginal.cont`, `Valuation.IsMarginal.anti`, `Valuation.IsMarginal.lim0`, `Valuation.IsMarginal.limInf`, `Valuation.IsMarginal.pos`, `Valuation.IsMarginal.exists_eq`, `Valuation.margInv_spec`, `Valuation.margInv_eq_iff`, `Valuation.margInv_apply`, `Valuation.margInv_strictAntiOn`, `Valuation.margInv_continuousOn`, `Valuation.SmoothTech.mk`, `Valuation.SmoothTech.f'`, `Valuation.SmoothTech.hasDeriv`, `Valuation.SmoothTech.cont'`, `Valuation.SmoothTech.inada0`, `Valuation.SmoothTech.inadaInf`, `Valuation.SmoothTech.isMarginal` |
| SteadyState | `SteadyState.sum_erase_eq`, `SteadyState.sum_erase_pi`, `SteadyState.aggDemand_strictAntiOn`, `SteadyState.aggDemand_continuousOn`, `SteadyState.clearingPrice_spec` |
| AssetPrices | `AssetPrices.wt_mem`, `AssetPrices.wt_lt`, `AssetPrices.avg_pos`, `AssetPrices.ab_pos`, `AssetPrices.avg_ab`, `AssetPrices.rpow_beta_alpha_sub_one`, `AssetPrices.rpow_beta_one_sub`, `AssetPrices.rpow_one_sub_beta`, `AssetPrices.sumCD_pos`, `AssetPrices.priceCD_pos`, `AssetPrices.sumCD_eq_spread`, `AssetPrices.fbar_log`, `AssetPrices.ab_lt_of_lt` |
| FeesSpreads | `FeesSpreads.abW_pos`, `FeesSpreads.Mw_pos`, `FeesSpreads.kW_pos`, `FeesSpreads.rpW_pos`, `FeesSpreads.wtR_mem`, `FeesSpreads.tendsto_ratio_pow`, `FeesSpreads.kW_eq_ratio`, `FeesSpreads.tendsto_Dnorm`, `FeesSpreads.tendsto_bracketW_alpha_one`, `FeesSpreads.linFee_eq` |
| FreeEntry | `FreeEntry.Matching.mk`, `FreeEntry.Matching.zero`, `FreeEntry.Matching.mono`, `FreeEntry.Matching.ratio_anti`, `FreeEntry.Matching.cont`, `FreeEntry.Matching.lim_top`, `FreeEntry.Matching.ratio_lim`, `FreeEntry.Matching.nonneg`, `FreeEntry.Matching.pos`, `FreeEntry.tendsto_profit_atTop`, `FreeEntry.sigmaC_ratio`, `FreeEntry.fee1231_strictAntiOn` |

## Not formalised

Figures 12.1–12.5, the microstructure literature, Further readings, the derivation of (12.1) from
a Poisson process (it is the definition), "generically an odd number of equilibria" and "one or
three equilibria" (numerical), and the hump shape of the average fee in the number of dealers
(only its two endpoint limits and positivity in between). Existence of a free-entry equilibrium
in the general strictly concave economy with `0 < θ < 1` is proved abstractly, given a continuous,
bounded average fee positive at `σ = 0`, and instantiated for `θ = 1` and linear technologies;
continuity of the general equilibrium average fee in `σ` is not proved.
