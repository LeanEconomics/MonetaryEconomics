# Source map: Nosal and Rocheteau (2011), Chapter 8, Money and Credit

Every numbered equation and precise claim of Chapter 8 (pp. 195–228, with the appendix), with the
Lean statement. Book pages; Lean names relative to the namespace `NosalRocheteau.MoneyCredit`.
Results from the two core projects, from Chapter 2 (`NRPureCredit`: the reputation set `A^R`) and
from Chapter 5 (`NRPropertiesOfMoney`: the shock distribution and `q*_ε`) are reused, not
restated. Departures from the printed text are in [corrections.md](corrections.md).

## §8.1 A dichotomy between money and credit, (8.1)–(8.14), pp. 197–202 (Dichotomy)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 198–199, eqs. (8.1)–(8.4) | CM problems; `W^b`, `W^s` linear; the choice of `z'` independent of the portfolio | `Dichotomy.CM.Wb`, `Dichotomy.CM.Ws`, `Dichotomy.CM.cmValues_iff_budget`, `Dichotomy.CM.Wb_linear`, `Dichotomy.CM.Wb_argmax_indep`, `Dichotomy.CM.Ws_linear` |
| p. 199, eqs. (8.5)–(8.6) | DM2 take-it-or-leave-it offer, unique | `Dichotomy.dm2_offer`, `Dichotomy.tS_monotoneOn`, `Dichotomy.tS_lt_of_lt` |
| p. 200, eqs. (8.7)–(8.8) | `V₂^b`; the seller's participation; the reduced DM1 problem | `Dichotomy.V2b`, `Dichotomy.DM1Feasible`, `Dichotomy.seller_ir_iff`, `Dichotomy.dm1Obj`, `Dichotomy.dm1_payoff_eq` |
| p. 200, eqs. (8.8)–(8.10) | `q₁ = q₁*` with a credit-only offer; all maximisers; `d₁ = 0` if `q₂ < q₂*`; cash payoff-equivalent if `q₂ = q₂*`; KKT | `Dichotomy.creditOffer`, `Dichotomy.cashOffer`, `Dichotomy.dm1Obj_le`, `Dichotomy.dm1_isMaxOn`, `Dichotomy.dm1_isMaxOn_iff`, `Dichotomy.dm1_unique_of_lt`, `Dichotomy.dm1_cash_isMaxOn`, `Dichotomy.kkt_89`, `Dichotomy.kkt_810_neg_iff` |
| pp. 200–201, eqs. (8.11)–(8.14) | the buyer's value; the Ch 4 money-demand problem with `i = (γ−β)/β`; `u'/c' = 1 + i/σ₂` | `Dichotomy.Vb`, `Dichotomy.Vb_eq_812`, `Dichotomy.cm_isMaxOn_iff_813`, `Dichotomy.eq_814` |
| p. 201 | equilibrium exists and is unique; `φ_{t+1}/φ_t = 1/γ` | `Dichotomy.IsEquilibrium`, `Dichotomy.isEquilibrium_iff`, `Dichotomy.existsUnique_equilibrium`, `Dichotomy.phi_ratio` |
| pp. 201–202 | the dichotomy: `q₁` independent of `i`, `q₂` strictly decreasing, `q₂ → q₂*` as `i → 0`; debtors also hold money; indifference at `i = 0` | `Dichotomy.q1_indep`, `Dichotomy.q2_strictAntiOn`, `Dichotomy.tendsto_q2`, `Dichotomy.credit_and_money`, `Dichotomy.indifferent_at_zero` |
| instance | `u = 2√q, c = q`: `q₁ = 1`, `q₂ = (σ₂/(σ₂+i))²` | `Dichotomy.sqrtLinear_equilibrium` |

## §8.2 Costly record keeping, (8.15)–(8.21), pp. 202–208 (RecordKeeping)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 202–203, eq. (8.15) | the offer problem with fixed cost `ζ`; `S^b(z, ε)` | `RecordKeeping.offerObj`, `RecordKeeping.OfferFeasible`, `RecordKeeping.offer_le_Sb`, `RecordKeeping.exists_offer_eq_Sb`, `RecordKeeping.Sb`, `RecordKeeping.smax`, `RecordKeeping.smon`, `RecordKeeping.qEps`, `RecordKeeping.smon_isMaxOn` |
| p. 204 | `S^b` increasing in `ε`; envelope slopes | `RecordKeeping.Sb_monotone`, `RecordKeeping.hasDerivAt_smax`, `RecordKeeping.hasDerivAt_smon` |
| pp. 204–205 | `ε̄(z)` with `q*_{ε̄} = c⁻¹(z)`, increasing in `z` | `RecordKeeping.epsBar`, `RecordKeeping.qstarEps_epsBar`, `RecordKeeping.epsBar_c_qstarEps`, `RecordKeeping.epsBar_strictMonoOn` |
| p. 204, eq. (8.16) | single crossing; a unique `ε_c > ε̄`; credit iff `ε > ε_c` | `RecordKeeping.D`, `RecordKeeping.D_of_le`, `RecordKeeping.D_of_ge`, `RecordKeeping.D_strictMonoOn`, `RecordKeeping.exists_D_pos`, `RecordKeeping.exists_root`, `RecordKeeping.epsC`, `RecordKeeping.existsUnique_epsC`, `RecordKeeping.epsC_spec`, `RecordKeeping.eq_816`, `RecordKeeping.D_pos_iff`, `RecordKeeping.D_neg_iff`, `RecordKeeping.Sb_of_le_epsC`, `RecordKeeping.Sb_of_epsC_lt` |
| p. 204 | `ε_c` may exceed the support: then no trade uses credit | `RecordKeeping.money_only_of_le`, `RecordKeeping.sqrtLinear_epsC_gt` |
| p. 205 | `dε_c/dz > 0`; money and credit are substitutes | `RecordKeeping.gder`, `RecordKeeping.hasDerivAt_epsC`, `RecordKeeping.epsC_num_den_pos`, `RecordKeeping.deriv_epsC_pos`, `RecordKeeping.epsC_strictMonoOn`, `RecordKeeping.epsC_continuousAt`, `RecordKeeping.credit_share_antitoneOn` |
| pp. 205–206, eqs. (8.17)–(8.18) | the CM problem; continuity; constant beyond `c(q*_{ε_max})`; existence | `RecordKeeping.ShockOn`, `RecordKeeping.ES`, `RecordKeeping.zmax`, `RecordKeeping.cm_isMaxOn_iff_818`, `RecordKeeping.ES_continuousOn`, `RecordKeeping.ES_of_zmax_le`, `RecordKeeping.le_zmax_of_isMaxOn`, `RecordKeeping.ES_lt_zmax`, `RecordKeeping.exists_isMaxOn_818` |
| p. 206, eq. (8.19) | the first-order condition by the Leibniz rule when `F` has no atom at `ε_c`; fails with an atom | `RecordKeeping.fprime`, `RecordKeeping.hasDerivAt_Sb_z`, `RecordKeeping.hasDerivAt_ES`, `RecordKeeping.integral_fprime`, `RecordKeeping.eq_819`, `RecordKeeping.kink_counterexample` |
| p. 207, eqs. (8.20)–(8.21) | money demand antitone in `i`, strictly when `z' > 0`; credit use rises with inflation | `RecordKeeping.le_of_lt_818`, `RecordKeeping.lt_of_isMaxOn_of_lt`, `RecordKeeping.lt_of_lt_818`, `RecordKeeping.zero_demand_counterexample`, `RecordKeeping.credit_rises_with_i` |
| p. 207 | `z → c(q*_{ε_max})` as `i → 0⁺` (full support near `ε_max`); then all trades use money | `RecordKeeping.tendsto_zmax`, `RecordKeeping.epsC_zmax_gt` |
| instances | `ε̄ = √z`, `ε_c = √z + √ζ`; the standing hypotheses | `RecordKeeping.sqrtLinear_epsBar`, `RecordKeeping.sqrtLinear_epsC`, `RecordKeeping.standing_instance`, `RecordKeeping.shockOn_dirac` |

## §8.3 Strategic complementarities, (8.22)–(8.31), pp. 207–214 (Complementarities)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 208, eqs. (8.22)–(8.24) | with credit, `q = q*`, `d + b = (1−θ)u* + θc*`; `d = 0` wlog | `Complementarities.CreditFeasible`, `Complementarities.creditFeasible_iff`, `Complementarities.credit_terms_iff`, `Complementarities.credit_terms_credit_only` |
| p. 208, eq. (8.25) | money only: `q = q(z)`, `z = (1−θ)u + θc`, `q(z) < q*` | `Complementarities.nocredit_iff`, `Complementarities.nocredit_terms_iff`, `Complementarities.zP_eq_825`, `Complementarities.qP_lt_qstar`, `Complementarities.qP_zero` |
| p. 209, eq. (8.26) | the seller's gain from investing rises in `z`, from `0` to `σ(1−θ)S*` | `Complementarities.sellerNo`, `Complementarities.sellerYes`, `Complementarities.sellerNo_zero`, `Complementarities.sellerNo_monotone`, `Complementarities.sellerNo_of_le`, `Complementarities.sellerYes_sub_sellerNo`, `Complementarities.sellerNo_lt_iff`, `Complementarities.sellerYes_lt_iff` |
| p. 209, eq. (8.27) | `z_c ∈ (0, z_θ(q*))` exists and is unique iff `ζ < σ(1−θ)S*` | `Complementarities.zc`, `Complementarities.zc_existsUnique_iff`, `Complementarities.zc_spec` |
| p. 209, eq. (8.28) | the sellers' reaction function | `Complementarities.SellerBR`, `Complementarities.sellerBR_iff`, `Complementarities.not_invest_dominant`, `Complementarities.sellerBR_iff_of_bound_lt`, `Complementarities.sellerBR_iff_of_eq_bound` |
| p. 210, Fig. 8.5 | the buyer's gain is `θ/(1−θ)` times the seller's | `Complementarities.buyer_gain_eq` |
| p. 210, eq. (8.29) | the buyer's problem has a unique solution for each `Λ` | `Complementarities.buyerObj`, `Complementarities.buyerObj_eq`, `Complementarities.isMaxOn_buyerObj_iff`, `Complementarities.isMaxOn_buyerObj_one_iff`, `Complementarities.buyer_existsUnique`, `Complementarities.zB`, `Complementarities.zB_spec`, `Complementarities.isMaxOn_iff_eq_zB`, `Complementarities.zB_one` |
| p. 211, eqs. (8.30)–(8.31) | the derivative; the FOC; its right side rises in `Λ`; `z(Λ)` decreasing | `Complementarities.num830`, `Complementarities.den830`, `Complementarities.den830_pos`, `Complementarities.hasDerivAt_buyerObj`, `Complementarities.numerator_830_eq_zero`, `Complementarities.ratio_eq_831`, `Complementarities.rhs831_strictMonoOn`, `Complementarities.zB_eq_of_lt`, `Complementarities.qP_zB`, `Complementarities.zB_antitoneOn`, `Complementarities.zB_strictAntiOn` |
| p. 212 | `z(Λ) = 0` iff `Λ ≥ Λ_c`; `Λ_c > 0` iff `i < σθ/(1−θ)`; at `z = 0` the numerator is negative for `q > 0` | `Complementarities.lamC`, `Complementarities.lamC_le_one`, `Complementarities.lamC_lt_one`, `Complementarities.lamC_pos_iff`, `Complementarities.wedge_nonpos_iff`, `Complementarities.wedge_pos_of_lt`, `Complementarities.num830_neg`, `Complementarities.not_isMaxOn_zero`, `Complementarities.zB_eq_zero_iff`, `Complementarities.zB_pos_iff`, `Complementarities.zB_le` |
| pp. 212–213 | the equilibria: unique `Λ = 0` if `ζ` above the bound; exactly three if below with `z_0 > z_c`; unique `Λ = 1` if `z_0 < z_c`; boundary cases | `Complementarities.IsEquilibrium`, `Complementarities.isEquilibrium_iff`, `Complementarities.isEquilibrium_iff_of_bound_lt`, `Complementarities.isEquilibrium_one_zero`, `Complementarities.isEquilibrium_zero_z0`, `Complementarities.qP_mem_Ioo`, `Complementarities.exists_zB_eq`, `Complementarities.equilibria_eq_three`, `Complementarities.equilibria_ncard_three`, `Complementarities.isEquilibrium_iff_of_z0_lt`, `Complementarities.isEquilibrium_iff_of_eq_bound`, `Complementarities.equilibria_infinite_of_eq_bound`, `Complementarities.isEquilibrium_iff_of_z0_eq`, `Complementarities.eventually_zc_lt_z0`, `Complementarities.z0_lt_zc_of_le` |
| pp. 213–214 | welfare: the exact gap at `z_c`; `W_1 > W_0` near it; `W_0 → σS*` as `i → 0`, so the credit equilibrium can be inferior | `Complementarities.welfare`, `Complementarities.welfare_zero`, `Complementarities.welfare_one`, `Complementarities.welfare_gap_at_zc`, `Complementarities.eventually_welfare_zero_lt_one`, `Complementarities.tendsto_welfare_z0`, `Complementarities.eventually_welfare_one_lt_zero`, `Complementarities.eventually_inferior_credit` |
| instances | `u = 2√q, c = q, θ = 1/2, σ = 1`: three equilibria, unique credit, unique monetary | `Complementarities.SqrtLinear.surplus_sq`, `Complementarities.SqrtLinear.surplus_qstar`, `Complementarities.SqrtLinear.qP_z0`, `Complementarities.SqrtLinear.z0_eq`, `Complementarities.SqrtLinear.sqrtLinear_three_equilibria`, `Complementarities.SqrtLinear.sqrtLinear_unique_credit`, `Complementarities.SqrtLinear.sqrtLinear_unique_monetary` |

## §8.4 Reallocation of liquidity, (8.32)–(8.40), pp. 214–219 (LoanMarket)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 214, eq. (8.32) | without loans `u'/c' = 1 + r/σ` | `LoanMarket.eq_832` |
| p. 215, eqs. (8.33)–(8.35) | borrower and lender values | `LoanMarket.Wb`, `LoanMarket.Vhat`, `LoanMarket.Vhat_borrow`, `LoanMarket.Wb_lend`, `LoanMarket.bVal`, `LoanMarket.lVal`, `LoanMarket.cmObj`, `LoanMarket.bVal_eq`, `LoanMarket.bVal_zero_rate`, `LoanMarket.lVal_eq`, `LoanMarket.cmObj_of_le`, `LoanMarket.cmObj_of_ge` |
| p. 216, eq. (8.36) | loan demand `max(z, x*)`; `u'/c' ≤ 1 + i_ℓ`, equality if borrowing | `LoanMarket.borrowObj`, `LoanMarket.borrowObj_eq`, `LoanMarket.isMaxOn_borrowObj_iff`, `LoanMarket.xStar`, `LoanMarket.xStar_spec`, `LoanMarket.demandObj_strictAntiOn`, `LoanMarket.borrow_isMaxOn_iff`, `LoanMarket.borrow_not_isMaxOn`, `LoanMarket.tS_monotoneOn`, `LoanMarket.eq_836` |
| p. 216 | lenders lend everything iff `i_ℓ > 0` | `LoanMarket.lend_isMaxOn_iff`, `LoanMarket.lend_nominal_isMaxOn_iff`, `LoanMarket.lend_zero_rate` |
| p. 217, Fig. 8.7 | loan demand downward-sloping; at `i_ℓ = 0` borrow up to `q*` | `LoanMarket.xStar_strictAntiOn`, `LoanMarket.loanDemand_antitoneOn`, `LoanMarket.borrow_zero_rate_iff` |
| p. 217, eq. (8.37) | `γ = β[σu'/c' + (1−σ)(1+i_ℓ)]` | `LoanMarket.eq_837` |
| p. 218, eqs. (8.38)–(8.39) | the loan market is active; `u'/c' = 1 + r`, `i_ℓ = r`; existence and uniqueness; `q` rises | `LoanMarket.IsLoanEq`, `LoanMarket.isLoanEq_iff`, `LoanMarket.isLoanEq_active`, `LoanMarket.not_isLoanEq_inactive`, `LoanMarket.noloan_violates_836`, `LoanMarket.eq_838_general`, `LoanMarket.eq_838`, `LoanMarket.eq_839`, `LoanMarket.qloan_gt_qnoloan` |
| p. 219, eq. (8.40) | `ℓ_d = (1−σ)M/σ`; `φ = σc(q)/M`, increasing in `σ` | `LoanMarket.loan_size`, `LoanMarket.eq_840`, `LoanMarket.phi_strictMono_sigma` |
| p. 219 | sellers indifferent to lending; Fisher `i_ℓ = (γ−β)/β = (γ−1) + r + (γ−1)r` | `LoanMarket.seller_lend_indifferent`, `LoanMarket.fisher_identity`, `LoanMarket.hasDerivAt_fisher` |
| instances | `u = 2√q, c = q, β = 1/2, γ = 1, σ = 1/2`: `q = 1/4` with loans, `1/9` without | `LoanMarket.sqrtLinear_xStar_one`, `LoanMarket.sqrtLinear_isLoanEq`, `LoanMarket.sqrtLinear_qnoloan` |

## §8.5 Short-term and long-term partnerships, (8.41)–(8.60), pp. 219–228 (Partnerships)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 221–223, eqs. (8.41)–(8.51) | the value functions as fixed-point equations; solutions exist; CM values linear | `Partnerships.SellerSystem`, `Partnerships.BuyerSystem`, `Partnerships.cmVal`, `Partnerships.WLs`, `Partnerships.exists_sellerSystem`, `Partnerships.exists_buyerSystem`, `Partnerships.BuyerSystem.Wu_linear`, `Partnerships.BuyerSystem.WL_linear`, `Partnerships.BuyerSystem.VS_eq`, `Partnerships.BuyerSystem.VL_eq`, `Partnerships.BuyerSystem.Vu_eq`, `Partnerships.BuyerSystem.cmVal_Vu`, `Partnerships.BuyerSystem.cmVal_VL` |
| p. 224 | sellers indifferent between matched and unmatched | `Partnerships.SellerSystem.values_zero` |
| p. 224, eqs. (8.52)–(8.53) | participation and incentive constraints; slack ⇒ `q*`, `y + d = c*` | `Partnerships.LTFeasible`, `Partnerships.seller_participation_iff`, `Partnerships.BuyerSystem.ic_iff`, `Partnerships.lt_terms_iff`, `Partnerships.lt_terms_credit_only`, `Partnerships.qstar_all_z_iff` |
| p. 224, eqs. (8.54)–(8.55) | long-term buyers hold no money; money demand; `u'/c' = 1 + i/σ_S`; `σ_S = 0` gives `q_S = 0` (from (8.54)) | `Partnerships.BuyerSystem.zl_eq_zero`, `Partnerships.BuyerSystem.zu_isMaxOn_854`, `Partnerships.BuyerSystem.c_qS`, `Partnerships.BuyerSystem.eq_855`, `Partnerships.BuyerSystem.zu_eq_zero_of_sigmaS` |
| pp. 227–228, eqs. (8.58)–(8.60) | the appendix algebra | `Partnerships.BuyerSystem.eq_858`, `Partnerships.BuyerSystem.eq_859`, `Partnerships.BuyerSystem.eq_860`, `Partnerships.BuyerSystem.eq_appendix_Vu`, `Partnerships.BuyerSystem.eq_appendix_main` |
| p. 225, eqs. (8.56)–(8.57) | (8.56) ⇔ (8.57) | `Partnerships.BuyerSystem.eq_856_iff_857`, `Partnerships.BuyerSystem.rhs_eq`, `Partnerships.mVal`, `Partnerships.rhs857`, `Partnerships.le_mVal` |
| p. 225 | `σ_S = 0` gives exactly Ch 2's `(q*, c(q*)) ∈ A^R` | `Partnerships.BuyerSystem.ic_iff_mem_AR` |
| p. 225 | more short-term matches tighten (8.57); inflation relaxes it; real balances rise with `σ_S` | `Partnerships.mVal_strictMonoOn_sigma`, `Partnerships.mVal_antitoneOn_i`, `Partnerships.mVal_strictAntiOn_i`, `Partnerships.rhs857_strictAntiOn_sigmaS`, `Partnerships.rhs857_strictMonoOn_i`, `Partnerships.ic857_of_sigmaS_le`, `Partnerships.ic857_of_i_le`, `Partnerships.zu_strictMonoOn_sigmaS`, `Partnerships.lt_terms_of_857` |
| instances | `u = 2√q, c = q` | `Partnerships.sqrtLinear_mVal`, `Partnerships.sqrtLinear_ic857` |

## Supporting definitions and lemmas

Auxiliary declarations used in the proofs above (positivity, continuity, measurability,
structure fields, intermediate identities); each carries a docstring with its book reference.

| Module | Lean |
| --- | --- |
| RecordKeeping | `RecordKeeping.abs_slope_sub_le`, `RecordKeeping.hasDerivAt_of_supporting`, `RecordKeeping.qstarEps_of_nonpos`, `RecordKeeping.qstarEps_nonneg`, `RecordKeeping.qstarEps_monotone`, `RecordKeeping.smax_of_nonpos`, `RecordKeeping.le_smax`, `RecordKeeping.smax_pos`, `RecordKeeping.smax_supporting`, `RecordKeeping.smax_monotone`, `RecordKeeping.qstarEps_continuousAt`, `RecordKeeping.qEps_mem`, `RecordKeeping.smon_of_nonpos`, `RecordKeeping.smon_nonneg`, `RecordKeeping.smon_le_smax`, `RecordKeeping.smon_eq_smax_of_le`, `RecordKeeping.smon_eq_of_ge`, `RecordKeeping.smon_lt_smax`, `RecordKeeping.smon_supporting`, `RecordKeeping.smon_monotone`, `RecordKeeping.smon_monotoneOn_z`, `RecordKeeping.Sb_measurable`, `RecordKeeping.Sb_mem`, `RecordKeeping.Sb_monotoneOn_z`, `RecordKeeping.smon_continuousOn_z`, `RecordKeeping.Sb_continuousOn_z`, `RecordKeeping.epsBar_pos`, `RecordKeeping.qstarEps_lt_cinv_iff`, `RecordKeeping.cinv_lt_qstarEps_iff`, `RecordKeeping.smax_continuousOn`, `RecordKeeping.D_continuousOn`, `RecordKeeping.D_continuousAt_z`, `RecordKeeping.ShockOn.mk`, `RecordKeeping.ShockOn.isProb`, `RecordKeeping.ShockOn.supp`, `RecordKeeping.ShockOn.emax_pos`, `RecordKeeping.Sb_integrable`, `RecordKeeping.ES_monotoneOn`, `RecordKeeping.Sb_of_zmax_le`, `RecordKeeping.g_sub_le`, `RecordKeeping.smon_sub_le`, `RecordKeeping.eventually_D_neg_epsBar`, `RecordKeeping.epsBar_zmax`, `RecordKeeping.sqrtLinear_cinv`, `RecordKeeping.sqrtLinear_smax`, `RecordKeeping.sqrtLinear_smon`, `RecordKeeping.sqrtLinear_Sb_two` |
| Complementarities | `Complementarities.surplus_qP_zero`, `Complementarities.surplus_qP_monotone`, `Complementarities.surplus_qP_strictMonoOn`, `Complementarities.surplus_qP_continuous`, `Complementarities.surplus_qP_of_le`, `Complementarities.surplus_qP_lt`, `Complementarities.surplus_qP_pos`, `Complementarities.surplus_qP_nonneg`, `Complementarities.surplus_qP_le`, `Complementarities.lt_iff_surplus_qP_lt`, `Complementarities.surplus_qP_lt_of_lt` |
| Partnerships | `Partnerships.SellerSystem.mk`, `Partnerships.SellerSystem.Wus`, `Partnerships.SellerSystem.Vus`, `Partnerships.SellerSystem.VLs`, `Partnerships.SellerSystem.VSs`, `Partnerships.SellerSystem.eq_843`, `Partnerships.SellerSystem.eq_844`, `Partnerships.SellerSystem.eq_846`, `Partnerships.SellerSystem.eq_850`, `Partnerships.BuyerSystem.mk`, `Partnerships.BuyerSystem.Wu`, `Partnerships.BuyerSystem.Vu`, `Partnerships.BuyerSystem.VL`, `Partnerships.BuyerSystem.VS`, `Partnerships.BuyerSystem.WL`, `Partnerships.BuyerSystem.zu`, `Partnerships.BuyerSystem.zl`, `Partnerships.BuyerSystem.zu_nonneg`, `Partnerships.BuyerSystem.zl_nonneg`, `Partnerships.BuyerSystem.zu_max`, `Partnerships.BuyerSystem.zl_max`, `Partnerships.BuyerSystem.eq_841`, `Partnerships.BuyerSystem.eq_842`, `Partnerships.BuyerSystem.eq_845`, `Partnerships.BuyerSystem.eq_848`, `Partnerships.BuyerSystem.eq_849` |

## Not formalised

The introduction and the payment-history narrative (hysteresis is a story about switching between
equilibria, not a dynamic result), Figures 8.1–8.8 (the intersections of Fig. 8.4 are the
equilibrium classification), the credit-card discussion and Further readings. Also: positivity of
money demand under full support of `F` in §8.2 (only the counterexample without it); the remark
that the loan-market allocation equals that with preference shocks learned in the CM (implicit in
`LoanMarket.eq_838_general`); "sellers do not borrow at a positive rate" (trivial). In §8.4 the CM
value is taken in the book's linear form (the Chapter 1 core proves CM linearity), and in §8.5 the
value functions are fixed-point equations for the class of equilibria the book considers
(long-term terms `(q*, c*, 0)`, take-it-or-leave-it in short-term matches); break-up and
continuation choices, argued in words in the book, are not formalised (decision 6).
