# Source map: Nosal and Rocheteau (2011), Chapter 11, Liquidity, Monetary Policy, and Asset Prices

Every numbered equation and precise claim of Chapter 11 (pp. 285–316, with the appendix), with the
Lean statement. Book pages; Lean names relative to the namespace `NosalRocheteau.AssetPrices`.
Results from the two core projects (money demand, the proportional solution, the portfolio lemma
and its corollaries) are reused, not restated. Departures from the printed text are in
[corrections.md](corrections.md).

## §11.1 A Lucas tree as means of payment, (11.1)–(11.8), pp. 286–291 (LucasTree)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 287–288, eqs. (11.1)–(11.4) | budget substitution; `V^b = σ[u − c] + a(p+κ) + W(0)` with `c(q) = min(c(q*), a(p+κ))` | `LucasTree.cm_objective_eq`, `LucasTree.Vb_eq`, `LucasTree.c_tq_eq_min`, `LucasTree.tioliSurplus_eq_tq` |
| p. 288, eq. (11.5) | the CM choice; `p* = κ/r`; the reduced liquidity problem | `LucasTree.buyerObj`, `LucasTree.pstar`, `LucasTree.cm_choice_eq`, `LucasTree.cm_choice_isMaxOn_iff`, `LucasTree.buyerObj_eq_reduced`, `LucasTree.isMaxOn_buyerObj_iff` |
| p. 288 | the cost `r(p−p*)/(p+κ)`, increasing in `p` | `LucasTree.liqCost_strictMonoOn`, `LucasTree.hasDerivAt_liqCost`, `LucasTree.liqCost_neg_iff`, `LucasTree.liqCost_eq_zero_iff`, `LucasTree.liqCost_pos_iff` |
| p. 288, eq. (11.6) | `p < p*`: no solution; `p = p*`: `a ≥ c(q*)/(p*+κ)`; `p > p*`: unique `a(p)`, FOC, `q < q*`, `a(p)` strictly decreasing | `LucasTree.not_isMaxOn_of_lt_pstar`, `LucasTree.isMaxOn_pstar_iff`, `LucasTree.tq_eq_qstar_of_le`, `LucasTree.isMaxOn_iff_eq_demand`, `LucasTree.existsUnique_isMaxOn_of_gt`, `LucasTree.foc_demand`, `LucasTree.isMaxOn_iff_foc`, `LucasTree.demand_pos`, `LucasTree.demand_strictAntiOn`, `LucasTree.demand_lt`, `LucasTree.zD_continuousAt` |
| p. 289 | sellers' problem | `LucasTree.seller_isMaxOn_iff_of_gt`, `LucasTree.seller_isMaxOn_pstar`, `LucasTree.seller_not_isMaxOn_of_lt` |
| p. 289 | the aggregate demand correspondence over buyers in `[0,1]` | `LucasTree.aggOf`, `LucasTree.aggOf_empty`, `LucasTree.aggOf_singleton`, `LucasTree.aggOf_Ici`, `LucasTree.aggDemand_of_lt`, `LucasTree.aggDemand_pstar`, `LucasTree.aggDemand_of_gt` |
| p. 289, eq. (11.7) | market clearing: a unique `p ≥ p*`, `= p*` iff `A ≥ c(q*)/(p*+κ)` | `LucasTree.marketClears_iff`, `LucasTree.exists_demand_eq`, `LucasTree.existsUnique_marketClears`, `LucasTree.pe`, `LucasTree.pe_spec`, `LucasTree.pe_eq_iff`, `LucasTree.pe_cases`, `LucasTree.pstar_le_pe`, `LucasTree.pe_eq_pstar_iff`, `LucasTree.pstar_lt_pe_iff`, `LucasTree.satThreshold_eq` |
| p. 290, eq. (11.8) | the liquidity premium; positive iff `A` below the threshold | `LucasTree.pe_eq_118`, `LucasTree.qe_eq_qD`, `LucasTree.qe_lt_qstar_iff`, `LucasTree.liquidityPremium_pos_iff` |
| p. 290 | `p` increasing in `σ`, decreasing in `r` when `q < q*`; independent of `σ` when satiated | `LucasTree.pe_strictMonoOn_sigma`, `LucasTree.pe_strictAntiOn_r`, `LucasTree.satThreshold_lt`, `LucasTree.pe_sigma_eq_of_le`, `LucasTree.hasDerivAt_pstar` |
| p. 291 | `κ → 0` recovers (4.14) | `LucasTree.tendsto_liqCost_kappa`, `LucasTree.tendsto_qe_kappa`, `LucasTree.tendsto_pe_kappa`, `LucasTree.qss_foc`, `LucasTree.tendsto_pstar_kappa` |
| instances | `u = 2√q, c = q, σ = r = κ = 1` | `LucasTree.sqrt_pe`, `LucasTree.sqrt_pe_satiated`, `LucasTree.sqrt_satThreshold` |

## §11.2 Monetary policy and asset prices, (11.9)–(11.16), pp. 291–295 (MonetaryPolicy)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 291–292, eqs. (11.9)–(11.11) | budget, `V^b`, the CM choice; `i = (γ−β)/β` | `MonetaryPolicy.cm_objective_eq`, `MonetaryPolicy.Vb_eq`, `MonetaryPolicy.cm_choice_eq`, `MonetaryPolicy.portfolioObj`, `MonetaryPolicy.nominalRate` |
| p. 292, eqs. (11.12)–(11.13) | the rewriting; the cost comparison `r(p−p*) − i(κ+p)`; the core portfolio problem | `MonetaryPolicy.portfolioObj_eq_1112`, `MonetaryPolicy.relCost_eq`, `MonetaryPolicy.portfolioObj_eq_objective`, `MonetaryPolicy.aggregate_liquidity` |
| p. 293 | the three cases | `MonetaryPolicy.isOptimal_iff_of_relCost_neg`, `MonetaryPolicy.isOptimal_iff_of_relCost_pos`, `MonetaryPolicy.isOptimal_iff_of_relCost_eq`, `MonetaryPolicy.isBestRatio_asset`, `MonetaryPolicy.isBestRatio_money` |
| p. 293, eq. (11.14) | `ℓ(i)` well defined, in `(0, c(q*))`, strictly decreasing | `MonetaryPolicy.ell`, `MonetaryPolicy.eq_ell_iff`, `MonetaryPolicy.isMaxOn_reduced_iff_ell`, `MonetaryPolicy.ell_mem`, `MonetaryPolicy.ell_strictAntiOn` |
| p. 293, eq. (11.15) | `p = (1+i)κ/(r−i)` iff equal costs | `MonetaryPolicy.pm`, `MonetaryPolicy.relCost_eq_zero_iff`, `MonetaryPolicy.relCost_neg_iff`, `MonetaryPolicy.relCost_pos_iff`, `MonetaryPolicy.pm_add`, `MonetaryPolicy.liqCost_pm`, `MonetaryPolicy.pstar_lt_pm` |
| pp. 293–294, Fig. 11.4 | the five pieces of the asset demand | `MonetaryPolicy.assetDemand_of_lt_pstar`, `MonetaryPolicy.isOptimal_pstar_iff`, `MonetaryPolicy.assetDemand_pstar`, `MonetaryPolicy.assetDemand_of_lt_pm`, `MonetaryPolicy.isOptimal_pm_iff`, `MonetaryPolicy.assetDemand_pm`, `MonetaryPolicy.assetDemand_of_gt_pm`, `MonetaryPolicy.aggOf_Icc`, `MonetaryPolicy.mem_aggAssetDemand_iff` |
| p. 294 | the price is unique; monetary equilibrium iff `i < r` and `A < (r−i)ℓ(i)/(κ(1+r))` (the book: "if"); `i < r ⇔ γ < 1`; `A < c(q*)/(p*+κ)` necessary, not sufficient | `MonetaryPolicy.existsUnique_marketClears`, `MonetaryPolicy.IsMonetaryEq`, `MonetaryPolicy.exists_monetaryEq_iff`, `MonetaryPolicy.IsMonetaryEq.tie`, `MonetaryPolicy.IsMonetaryEq.lt_r`, `MonetaryPolicy.IsMonetaryEq.price_eq`, `MonetaryPolicy.IsMonetaryEq.z_eq`, `MonetaryPolicy.nominalRate_lt_iff`, `MonetaryPolicy.IsMonetaryEq.gamma_lt_one`, `MonetaryPolicy.monThreshold_lt_satThreshold`, `MonetaryPolicy.demand_pm`, `MonetaryPolicy.monThreshold_pos`, `MonetaryPolicy.sqrt_not_sufficient` |
| p. 294 | `∂p/∂i = κ(1+r)/(r−i)² > 0` | `MonetaryPolicy.hasDerivAt_pm`, `MonetaryPolicy.pm_strictMonoOn` |
| p. 295, eq. (11.16) | `R_a = (1+r)/(1+i) = γ⁻¹ > 1` | `MonetaryPolicy.IsMonetaryEq.assetReturn_eq`, `MonetaryPolicy.assetReturn_eq_gamma_inv`, `MonetaryPolicy.assetReturn_gt_one` |
| p. 295 | limits as `i → 0` | `MonetaryPolicy.tendsto_ell`, `MonetaryPolicy.tendsto_q`, `MonetaryPolicy.tendsto_pm`, `MonetaryPolicy.tendsto_assetReturn`, `MonetaryPolicy.tendsto_realBalances` |
| instances | `u = 2√q, c = q, σ = r = κ = 1, i = 1/2` | `MonetaryPolicy.sqrt_ell`, `MonetaryPolicy.sqrt_monThreshold`, `MonetaryPolicy.sqrt_monetaryEq` |

## §11.3 Risk and liquidity, (11.17)–(11.25), and appendix (11.52)–(11.54), pp. 295–300, 314–315 (RiskLiquidity)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 297 | the environment: two dividend states `κ_H > κ_L ≥ 0`, `κ̄`, `p*` | `RiskLiquidity.RiskEnv`, `RiskLiquidity.RiskEnv.πL`, `RiskLiquidity.RiskEnv.κbar`, `RiskLiquidity.RiskEnv.pstar` |
| p. 297, eq. (11.17) | `V^b` with linear `W^b`; the CM problem | `RiskLiquidity.Vb_eq_1117`, `RiskLiquidity.obj`, `RiskLiquidity.cm_objective_eq` |
| p. 297, eqs. (11.18)–(11.19) | the first-order conditions, necessary and sufficient | `RiskLiquidity.IsOpt`, `RiskLiquidity.foc18`, `RiskLiquidity.foc19`, `RiskLiquidity.hasDerivAt_tS_pos`, `RiskLiquidity.tS_le_add_mul`, `RiskLiquidity.hasDerivAt_obj_z`, `RiskLiquidity.hasDerivAt_obj_a`, `RiskLiquidity.isOpt_iff_foc` |
| p. 297, eq. (11.20) | (11.19) binds; the pricing equation; `q_L < q_H` when short | `RiskLiquidity.foc19_eq_zero`, `RiskLiquidity.foc18_eq_zero`, `RiskLiquidity.price_eq_1120`, `RiskLiquidity.tq_lt`, `RiskLiquidity.tq_mono`, `RiskLiquidity.tq_eq_qstar_iff` |
| p. 298, eq. (11.21) | sufficient for `q_H = q_L = q*`; necessary iff `i > 0`; otherwise a premium | `RiskLiquidity.efficient_price_eq`, `RiskLiquidity.isOpt_of_1121`, `RiskLiquidity.necessary_1121`, `RiskLiquidity.isOpt_at_zero`, `RiskLiquidity.not_necessary_1121_at_zero`, `RiskLiquidity.premium_of_not_1121` |
| p. 298 | monetary ⇒ `i ≤ r(p−p*)/(p+κ_L) < r`, deflation | `RiskLiquidity.monetary_rate_bound`, `RiskLiquidity.gamma_lt_one_iff` |
| pp. 298–299, eq. (11.22) | the covariance `ρ = π_H(κ_H−κ̄)(M_H−M_L) < 0` iff `q_L < q_H` | `RiskLiquidity.rho`, `RiskLiquidity.rho_eq`, `RiskLiquidity.rho_neg_iff`, `RiskLiquidity.rho_self` |
| pp. 314–315, eqs. (11.52)–(11.54); p. 298, eq. (11.23) | the appendix algebra; the price formula, iff (11.18) binds | `RiskLiquidity.eq_1153`, `RiskLiquidity.eq_1154`, `RiskLiquidity.rho_eq_bracket`, `RiskLiquidity.price_identity`, `RiskLiquidity.price_1123_iff`, `RiskLiquidity.price_1123` |
| p. 299, eqs. (11.24)–(11.25) | `R_a > γ⁻¹` iff `ρ < 0`; every monetary equilibrium with `i > 0` has it; the riskless asset is dearer | `RiskLiquidity.return_eq_1124`, `RiskLiquidity.return_gt_iff`, `RiskLiquidity.monetary_eq_return_gt`, `RiskLiquidity.riskless_price_gt` |
| p. 300 | limits as `i → 0` | `RiskLiquidity.tendsto_of_foc`, `RiskLiquidity.tendsto_eq_of_monetary` |
| instances | `u = 2√q, c = q`: a monetary equilibrium with `ρ = −7/288`, `R_a = 81/49 > 8/5` | `RiskLiquidity.sqrtEnv`, `RiskLiquidity.sqrt_ratio`, `RiskLiquidity.instance_isOpt`, `RiskLiquidity.instance_rho`, `RiskLiquidity.instance_return_gt` |

## §11.4 The liquidity structure of yields, (11.26)–(11.36), pp. 300–305 (YieldStructure)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 301, eqs. (11.26)–(11.29) | the DM offer: `U^b(Ω) = S(Ω)`; the marginal values and their ratio `ν_k(p_k+κ_k)` | `YieldStructure.liquidPortfolio`, `YieldStructure.OfferFeasible`, `YieldStructure.offer_le`, `YieldStructure.offer_attained`, `YieldStructure.Ub_eq`, `YieldStructure.liquidPortfolio_update`, `YieldStructure.hasDerivAt_Ub_z`, `YieldStructure.hasDerivAt_Ub_a`, `YieldStructure.marginal_ratio` |
| p. 302, eqs. (11.30)–(11.33) | the CM problem; the price `p_k`, with `r > iν_k` | `YieldStructure.holdCost`, `YieldStructure.liqWeight`, `YieldStructure.portfolio`, `YieldStructure.objective_eq_1130`, `YieldStructure.eq_1131`, `YieldStructure.price_1133`, `YieldStructure.price_add_dividend`, `YieldStructure.tie_of_price` |
| p. 303, eq. (11.34) | money valued iff (11.34); possible with positive inflation | `YieldStructure.isOptimal_of_1134`, `YieldStructure.money_valued_iff`, `YieldStructure.instance_positive_inflation` |
| p. 303 | `∂ln p_k/∂i = ν_k(1+r)/((1+iν_k)(r−iν_k)) ≥ 0`, increasing in `ν_k` | `YieldStructure.hasDerivAt_log_price`, `YieldStructure.price_illiquid`, `YieldStructure.dlogPrice_pos_iff`, `YieldStructure.dlogPrice_strictMonoOn` |
| p. 303, eqs. (11.35)–(11.36) | `R_k = (1+r)/(1+iν_k)`; `R_K ≥ … ≥ R_1 ≥ γ⁻¹`; the ratio `> 1` iff `i > 0` | `YieldStructure.ret`, `YieldStructure.return_eq_1135`, `YieldStructure.returns_ordered`, `YieldStructure.return_lt_of_lt`, `YieldStructure.ratio_gt_one_iff`, `YieldStructure.return_ratio_gt_one`, `YieldStructure.printed_1136_trivial`, `YieldStructure.printed_1136_insufficient` |
| p. 304 | `∂ln R_k/∂i`; dominance of the yield structure (pointwise); `ln R_k' − ln R_k ≈ i(ν_k − ν_k')` | `YieldStructure.hasDerivAt_log_return`, `YieldStructure.dlogReturn_strictMonoOn`, `YieldStructure.return_strictAntiOn`, `YieldStructure.log_return_diff_approx` |
| p. 304 | the premium `R_k' − R_k > 0`; `∂ln(R_k'−R_k)/∂i` with sign iff `1 − i²ν_kν_k' > 0` | `YieldStructure.premium_eq`, `YieldStructure.premium_pos`, `YieldStructure.hasDerivAt_log_premium`, `YieldStructure.dlogPremium_pos_iff`, `YieldStructure.dlogPremium_pos_of_illiquid`, `YieldStructure.premium_strictMonoOn`, `YieldStructure.premium_strictAntiOn` |
| instances | `u = 2√q, c = q` | `YieldStructure.sqrt_tS_isMaxOn` |

## Appendix: concavity under proportional bargaining, pp. 306–307, 311, 315–316 (ProportionalSurplus)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 306, eqs. (11.37)–(11.38) | `ω(q(Ω)) = min(ω(q*), Ω)` characterises `q(Ω)` | `ProportionalSurplus.S`, `ProportionalSurplus.theta_mul_S`, `ProportionalSurplus.zP_qP_eq_min`, `ProportionalSurplus.eq_qP_iff`, `ProportionalSurplus.S_of_le`, `ProportionalSurplus.S_le`, `ProportionalSurplus.S_zero` |
| p. 311 | `ProportionalSurplus.S` concave, strictly concave below `ω(q*)`, not strictly concave overall | `ProportionalSurplus.S_surplusShape`, `ProportionalSurplus.S_concaveOn`, `ProportionalSurplus.S_strictConcaveOn`, `ProportionalSurplus.S_strictMonoOn`, `ProportionalSurplus.S_not_strictConcaveOn` |
| p. 307 | `dq/dz = 1/ω'`; the derivative of `ProportionalSurplus.S` (also at the kink); the liquidity factor | `ProportionalSurplus.zP'`, `ProportionalSurplus.zP'_pos`, `ProportionalSurplus.hasDerivAt_zP`, `ProportionalSurplus.qE`, `ProportionalSurplus.qE_mem`, `ProportionalSurplus.zP_qE`, `ProportionalSurplus.zP_qstar_lt`, `ProportionalSurplus.qE_eq_qP`, `ProportionalSurplus.qP_pos`, `ProportionalSurplus.hasDerivAt_qE`, `ProportionalSurplus.hasDerivAt_qP`, `ProportionalSurplus.hasDerivWithinAt_S_Iic`, `ProportionalSurplus.hasDerivAt_S`, `ProportionalSurplus.S_le_tangent`, `ProportionalSurplus.S_lt_tangent`, `ProportionalSurplus.liq`, `ProportionalSurplus.liq_qstar`, `ProportionalSurplus.liq_eq_ratio`, `ProportionalSurplus.liq_strictAntiOn`, `ProportionalSurplus.liq_pos`, `ProportionalSurplus.liq_qProp`, `ProportionalSurplus.eq_qProp_of_liq`, `ProportionalSurplus.hasDerivAt_liq`, `ProportionalSurplus.liq_continuousOn`, `ProportionalSurplus.hasDerivAt_liq_qP` |
| p. 316 | the curvature `Δ, Δᵘ < 0` follows from the standing assumptions | `ProportionalSurplus.curv`, `ProportionalSurplus.curv_neg`, `ProportionalSurplus.sqrtLinear_curv` |
| p. 315 | `Ψ` concave; strictly concave on `z + (p+κ)a < ω(q*)` for `ν ∈ (0,1)` | `ProportionalSurplus.Psi`, `ProportionalSurplus.region`, `ProportionalSurplus.Psi_concaveOn`, `ProportionalSurplus.convex_region`, `ProportionalSurplus.Psi_strictConcaveOn` |
| p. 315 | first and second partial derivatives; `Ψ_a = −r(p − p*)` when satiated | `ProportionalSurplus.PsiZ`, `ProportionalSurplus.PsiA`, `ProportionalSurplus.hasDerivAt_Psi_z`, `ProportionalSurplus.hasDerivAt_Psi_a`, `ProportionalSurplus.hasDerivAt_PsiZ_z`, `ProportionalSurplus.hasDerivAt_PsiZ_a`, `ProportionalSurplus.hasDerivAt_PsiA_z`, `ProportionalSurplus.hasDerivAt_PsiA_a`, `ProportionalSurplus.PsiA_of_le` |
| p. 316 | the Hessian and `det H`; `det H > 0` iff `ν ∈ (0,1)`; `Ψ_za, Ψ_aa < 0` need `ν > 0` | `ProportionalSurplus.hessian`, `ProportionalSurplus.det_hessian`, `ProportionalSurplus.det_hessian_pos_iff`, `ProportionalSurplus.det_hessian_nu_one`, `ProportionalSurplus.hessian_za_neg_iff`, `ProportionalSurplus.hessian_aa_neg_iff`, `ProportionalSurplus.hessian_zz_neg` |
| pp. 315–316 | the buyer's problem: restrict to the unsatiated region; at `p = p*`; unique for `ν ∈ [0,1)`; at `ν = 1` every portfolio with the right liquidity is optimal | `ProportionalSurplus.isMaxOn_snd`, `ProportionalSurplus.isMaxOn_fst`, `ProportionalSurplus.le_sat_of_isMaxOn_Psi`, `ProportionalSurplus.lt_sat_of_isMaxOn_Psi`, `ProportionalSurplus.isMaxOn_Psi_nu_zero`, `ProportionalSurplus.isMaxOn_Psi_pstar_iff`, `ProportionalSurplus.qP_eq_qstar_iff`, `ProportionalSurplus.buyer_unique`, `ProportionalSurplus.Psi_nu_one_eq`, `ProportionalSurplus.isMaxOn_Psi_nu_one_iff`, `ProportionalSurplus.sqrt_one_ninth`, `ProportionalSurplus.buyer_not_unique_nu_one` |

## §11.5 Endogenous recognizability, (11.37)–(11.51), pp. 305–313 (Recognizability)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 307, eqs. (11.39)–(11.40) | the CM objective; `u − ω = θ(u − c)` | `Recognizability.Vb`, `Recognizability.cm_objective_eq`, `Recognizability.u_sub_omega` |
| p. 307, eqs. (11.41)–(11.42) | the FOCs, necessary and sufficient (for `z > 0` or `ν = 1`); a solution needs `p ≥ p*` | `Recognizability.Foc1141`, `Recognizability.Foc1142`, `Recognizability.kkt_scale_iff`, `Recognizability.kkt_of_isMaxOn`, `Recognizability.S_nonneg`, `Recognizability.hasDerivAt_Psi_z_one`, `Recognizability.isMaxOn_iff_foc`, `Recognizability.pstar_le_of_isMaxOn` |
| p. 308, eqs. (11.43)–(11.44) | the seller's choice; the equilibrium | `Recognizability.seller_choice_iff`, `Recognizability.EqmDef.IsEquilibrium` |
| p. 309, eq. (11.45) | `ν = 1`: `p₁ = (1+i)κ/(r−i) > p*`, increasing in `i` | `Recognizability.p1`, `Recognizability.p1_identity`, `Recognizability.p1_unique`, `Recognizability.pstar_lt_p1`, `Recognizability.p1_strictMonoOn` |
| p. 309, eq. (11.46) | `z₁` strictly decreasing in `i`, from `ω(q*) − (p*+κ)A` to `−∞` (needs `σθ ≥ r(1−θ)`); `ī ∈ (0, r)` | `Recognizability.z1`, `Recognizability.wedge_pos`, `Recognizability.qProp_strictAntiOn`, `Recognizability.zP_mem`, `Recognizability.zP_qProp_lt`, `Recognizability.z1_strictAntiOn`, `Recognizability.tendsto_z1_zero`, `Recognizability.tendsto_z1_r`, `Recognizability.exists_ibar`, `Recognizability.exists_ibar_sqrtLinear`, `Recognizability.z1_neg_of_le`, `Recognizability.qP_of_nonpos` |
| p. 309, eq. (11.47) | the `ν = 1` equilibrium iff `ψ ≤ ψ₁`, unique; `ψ₁ > 0` (needs `θ < 1`); nonmonetary above `ī`; satiated case | `Recognizability.qu1`, `Recognizability.psi1`, `Recognizability.isEquilibrium_one_iff`, `Recognizability.isEquilibrium_one_unique`, `Recognizability.psi1_pos`, `Recognizability.isEquilibrium_one_nonmonetary_iff`, `Recognizability.not_isEquilibrium_one_monetary`, `Recognizability.isEquilibrium_one_satiated_iff` |
| p. 310, eqs. (11.48)–(11.49) | `ν = 0`: `p₀ = p*`; equilibrium iff `ψ ≥ ψ₀`, unique; as `i → 0`, `q → q*` and `ψ₀ → 0`; `ψ₀ > 0` and `q₀ᵘ < q*` for `i > 0` | `Recognizability.z0`, `Recognizability.q0`, `Recognizability.psi0`, `Recognizability.foc_1148`, `Recognizability.isEquilibrium_zero_iff`, `Recognizability.isEquilibrium_zero_unique`, `Recognizability.tendsto_q0u`, `Recognizability.tendsto_z0`, `Recognizability.tendsto_q0`, `Recognizability.surplus_continuousAt_qstar`, `Recognizability.tendsto_psi0`, `Recognizability.q0u_lt_qstar`, `Recognizability.psi0_pos` |
| p. 311, eqs. (11.50)–(11.51) | `ψ₀ < ψ₁`; multiple equilibria for `ψ ∈ [ψ₀, ψ₁]` | `Recognizability.z1_add_eq_z0`, `Recognizability.ineq_1150`, `Recognizability.ineq_1151`, `Recognizability.psi0_lt_psi1`, `Recognizability.multiple_equilibria`, `Recognizability.equilibria_sqrtLinear` |
| pp. 311–312 | the two special cases | `Recognizability.S_continuous`, `Recognizability.tendsto_qu1`, `Recognizability.tendsto_psi1`, `Recognizability.special_case_one`, `Recognizability.printed_qu1_limit_wrong`, `Recognizability.special_case_two` |

## Supporting definitions and lemmas

Auxiliary declarations used in the proofs above (positivity, continuity, measurability,
structure fields, intermediate identities); each carries a docstring with its book reference.

| Module | Lean |
| --- | --- |
| LucasTree | `LucasTree.liqCost`, `LucasTree.mul_sub_pstar`, `LucasTree.liqCost_eq_sub`, `LucasTree.pstar_pos`, `LucasTree.add_pos_of_pstar_le`, `LucasTree.reduced_tioli_iff`, `LucasTree.liq`, `LucasTree.liq_eq_zD`, `LucasTree.liq_mem`, `LucasTree.liq_continuousAt`, `LucasTree.qD_continuousAt`, `LucasTree.liq_strictAntiOn`, `LucasTree.liq_strictMonoOn_sigma`, `LucasTree.tendsto_liq`, `LucasTree.demand`, `LucasTree.sellerObj`, `LucasTree.buyerDemand`, `LucasTree.aggDemand`, `LucasTree.MarketClears`, `LucasTree.satThreshold`, `LucasTree.satThreshold_pos`, `LucasTree.demand_pe`, `LucasTree.qe`, `LucasTree.c_qe`, `LucasTree.lt_satThreshold_of_kappa`, `LucasTree.liqCost_pe_spec` |
| MonetaryPolicy | `MonetaryPolicy.relCost`, `MonetaryPolicy.costs`, `MonetaryPolicy.liquidity`, `MonetaryPolicy.liquidity_nonneg`, `MonetaryPolicy.relCost_eq_mul`, `MonetaryPolicy.relCost_eq_mul_pm`, `MonetaryPolicy.monThreshold`, `MonetaryPolicy.assetDemand`, `MonetaryPolicy.aggAssetDemand` |
| RiskLiquidity | `RiskLiquidity.RiskEnv.mk`, `RiskLiquidity.RiskEnv.r`, `RiskLiquidity.RiskEnv.σ`, `RiskLiquidity.RiskEnv.πH`, `RiskLiquidity.RiskEnv.κH`, `RiskLiquidity.RiskEnv.κL`, `RiskLiquidity.RiskEnv.r_pos`, `RiskLiquidity.RiskEnv.σ_pos`, `RiskLiquidity.RiskEnv.πH_pos`, `RiskLiquidity.RiskEnv.πH_lt_one`, `RiskLiquidity.RiskEnv.κL_nonneg`, `RiskLiquidity.RiskEnv.κL_lt_κH`, `RiskLiquidity.RiskEnv.πL_pos`, `RiskLiquidity.RiskEnv.κH_sub_κbar`, `RiskLiquidity.RiskEnv.κL_sub_κbar`, `RiskLiquidity.RiskEnv.sum_dev_eq_zero`, `RiskLiquidity.RiskEnv.κL_lt_κbar`, `RiskLiquidity.RiskEnv.κbar_lt_κH`, `RiskLiquidity.RiskEnv.κbar_pos`, `RiskLiquidity.RiskEnv.pstar_pos`, `RiskLiquidity.RiskEnv.r_mul_pstar`, `RiskLiquidity.RiskEnv.r_mul_sub_pstar`, `RiskLiquidity.ratio_qstar`, `RiskLiquidity.one_le_ratio`, `RiskLiquidity.tq_pos`, `RiskLiquidity.deriv_nonpos_of_right_le` |
| Recognizability | `Recognizability.EqmDef.IsEquilibrium.mk`, `Recognizability.EqmDef.IsEquilibrium.nu_mem`, `Recognizability.EqmDef.IsEquilibrium.z_nonneg`, `Recognizability.EqmDef.IsEquilibrium.eq_1137`, `Recognizability.EqmDef.IsEquilibrium.eq_1138`, `Recognizability.EqmDef.IsEquilibrium.buyer`, `Recognizability.EqmDef.IsEquilibrium.seller_informed`, `Recognizability.EqmDef.IsEquilibrium.seller_uninformed` |

## Not formalised

Figures 11.1–11.6, the equity-premium calibration discussion, the explanations of `ν_k` (moral
hazard, adverse selection, convention, pp. 304–305), the "risk-averse" wording of p. 299, the
welfare remarks of §11.5 (no welfare criterion is defined there), the intuition of pp. 312–313 and
§11.6. The comparative statics of §11.1 are strict monotonicity (derivatives would need second
derivatives); "first-order stochastic dominance" (p. 304) is stated as pointwise dominance;
existence of a monetary equilibrium for small `i` in §11.3 is shown by an instance; `ψ₀ = 0` at
`i = 0` is a limit.
