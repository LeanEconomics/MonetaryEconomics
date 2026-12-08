# Source map: Nosal and Rocheteau (2011), Chapter 2, Pure Credit Economies

Every numbered equation and precise claim of Chapter 2 (pp. 21–46, with the appendix), with the
Lean statement. Book pages; Lean names relative to the namespace `NosalRocheteau.PureCredit`.
Results from the Chapter 1 core (`NREnvironment`) are reused, not restated. Departures from the
printed text are in [corrections.md](corrections.md). Following decision 6 of the proposal, the
book's one-shot-deviation inequalities are the definitions of incentive feasibility.

## §2.1 Commitment, (2.1)–(2.8), pp. 22–26, and appendix (2.48)–(2.49) (Commitment)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 24, eq. (2.1) | `V^b = σ(u−y)/(1−β)`; unique bounded solution | `Commitment.eq_2_1_iff`, `Commitment.eq_2_1_bounded`, `Commitment.buyerValue` |
| p. 24, eq. (2.2) | `V^s` stationary | `Commitment.eq_2_2_iff`, `Commitment.sellerValue` |
| p. 24, eqs. (2.3)–(2.5) | participation constraints ⇔ `A^C`, for any `β`, values | `Commitment.buyerPC`, `Commitment.sellerPC`, `Commitment.AC`, `Commitment.mem_AC_iff`, `Commitment.eq_2_5`, `Commitment.irFeasible_iff_mem_AC`, `Commitment.snd_nonneg_of_mem_AC` |
| p. 25 | `{q*}×[c(q*),u(q*)] ⊆ A^C`; `q*` incentive-feasible for all `β, σ` | `Commitment.qstar_prod_subset_AC`, `Commitment.exists_qstar_mem_AC` |
| p. 26, eqs. (2.6)–(2.8) | Nash solution unique: `q*`, `y = (1−θ)u* + θc*`, every `θ ∈ [0,1]` | `Commitment.nash_mem_AC`, `Commitment.nash_isMaxOn_AC_iff`, `Commitment.nash_existsUnique_AC` |
| p. 26 | Nash set over `θ` is `{q*}×[c*,u*]`; payment strictly decreasing in `θ`; surplus shares | `Commitment.nash_set_eq`, `Commitment.nash_payment_strictAntiOn`, `Commitment.nash_surplus_strictMono`, `Commitment.nash_buyer_surplus`, `Commitment.nash_seller_surplus` |
| p. 26, Fig. 2.3 | bargaining set; Pareto frontier ⇔ `q = q*` | `Commitment.surplusPair`, `Commitment.bargaining_set_eq`, `Commitment.pareto_frontier_iff` |
| pp. 45–46, eqs. (2.48)–(2.49) | derivatives of the log Nash product; Nash solution satisfies them for `θ ∈ (0,1)`; converse | `Commitment.foc_2_48`, `Commitment.foc_2_49`, `Commitment.hasDerivAt_logNash_q`, `Commitment.hasDerivAt_logNash_y`, `Commitment.nash_focs`, `Commitment.focs_imp_nash` |
| p. 26, appendix | boundary cases `θ ∈ {0, 1}` | `Commitment.nash_boundary_theta_one`, `Commitment.nash_boundary_theta_zero`, `Commitment.not_foc_2_49_theta_one` |
| instances | `u = 2√q, c = q`: payment `2 − θ`, FOCs | `Commitment.sqrtLinear_nashPayment`, `Commitment.sqrtLinear_nash_focs` |

## §2.2 Default, (2.9)–(2.18), pp. 26–31 (Default)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 27, eqs. (2.9)–(2.10) | values with default | `Default.eq_2_9_iff`, `Default.eq_2_10_iff` |
| p. 28 | homogeneous `δ`: `(q,y) ↦ (q,δy)` is a bijection onto `A^C`; quantities unchanged | `Default.ADelta`, `Default.mem_ADelta_iff`, `Default.default_rescale_bijOn`, `Default.fst_image_ADelta` |
| p. 28 | with a bound `ȳ` the set shrinks as `δ` falls; `q*` lost once `δȳ < c(q*)` | `Default.ADeltaBdd`, `Default.rescale_ADeltaBdd`, `Default.rescale_ADeltaBdd_mono`, `Default.qstar_mem_ADeltaBdd_iff`, `Default.bounded_default_reduces`, `Default.fst_le_cinv_of_mem_ADeltaBdd` |
| p. 28, eqs. (2.11)–(2.12) | type-dependent values; average repayment rate | `Default.eq_2_11_iff`, `Default.eq_2_12_iff`, `Default.dbar`, `Default.dbar_pos_le` |
| p. 29, eqs. (2.13)–(2.16) | constraints; pooling IC automatic; (2.13)_H ⇒ (2.13)_L | `Default.eq_2_13`, `Default.eq_2_14`, `Default.prefers`, `Default.pooling_IC_auto`, `Default.eq_2_13_H_imp_L` |
| p. 29 | pooling ⇔ `c/δ̄ ≤ y ≤ u/δ_H` | `Default.AP`, `Default.pooling_iff` |
| p. 30 | `q*` poolable iff `c* ≤ (1 − π_L(δ_H−δ_L)/δ_H)u*`; always if `δ_H = δ_L`; factor decreasing in `δ_H/δ_L` | `Default.poolingFactor_eq`, `Default.pooling_efficient_iff`, `Default.pooling_efficient_of_eq`, `Default.poolingFactor_ratio`, `Default.poolingFactor_strictAntiOn` |
| p. 29, Fig. 2.4 | `A^P` shrinks as `δ_H/δ_L` rises | `Default.APscaled`, `Default.rescale_AP_eq`, `Default.APscaled_mono` |
| p. 30, eqs. (2.17)–(2.18) | separating constraints | `Default.SepIF`, `Default.eq_2_17`, `Default.eq_2_18`, `Default.sepIF_iff` |
| p. 31 | `y_L ≥ y_H`, `q_L ≥ q_H`; strict when separating with `δ_L > 0`; never efficient | `Default.separating_order`, `Default.separating_strict`, `Default.separating_not_strict_deltaL_zero`, `Default.separating_not_efficient` |
| p. 31 | shutdown as `δ_L → 0` with bounded `y`; fails without the bound | `Default.tendsto_cinv_mul`, `Default.separating_shutdown`, `Default.no_shutdown_without_bound` |
| instances | `u = 2√q, c = q` separating menu and pooling factors | `Default.sqrtLinear_separating`, `Default.sqrtLinear_pooling` |

## §2.3 Public record keeping, (2.19)–(2.28), pp. 31–38 (PublicRecord)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 32–33, eqs. (2.19)–(2.21) | constraints; (2.21) ⇒ (2.20) | `PublicRecord.sellerPartPR`, `PublicRecord.buyerPartPR`, `PublicRecord.buyerIC`, `PublicRecord.eq_2_21_imp_2_20` |
| p. 33, eqs. (2.22)–(2.23) | reduced forms | `PublicRecord.eq_2_22`, `PublicRecord.eq_2_23` |
| p. 34, eq. (2.24) | `A^PR = {c(q) ≤ y ≤ σu(q)/(r+σ)}`; values nonnegative; `u − y ≥ 0` necessary, not sufficient | `PublicRecord.APR`, `PublicRecord.mem_APR`, `PublicRecord.mem_APR_iff`, `PublicRecord.values_nonneg_of_mem_APR`, `PublicRecord.u_sub_nonneg_of_eq_2_23`, `PublicRecord.not_eq_2_23_of_upper` |
| p. 34 | `A^PR ⊊ A^C`; strictly larger as `σ` rises and `r` falls | `PublicRecord.allocSet_ssubset`, `PublicRecord.APR_subset_AC`, `PublicRecord.APR_ssubset_AC`, `PublicRecord.APR_mono_sigma`, `PublicRecord.APR_ssubset_sigma`, `PublicRecord.APR_anti_r`, `PublicRecord.APR_ssubset_r` |
| pp. 34–35 | `A^PR → A^C` as `r → 0`, precise form | `PublicRecord.eventually_mem_APR`, `PublicRecord.not_mem_APR_of_upper`, `PublicRecord.iUnion_APR`, `PublicRecord.iUnion_APR_ne_AC` |
| p. 35 | replacing (2.19)–(2.20) by (2.3)–(2.4) leaves `A^PR` unchanged | `PublicRecord.mem_APR_iff_commitment_pc` |
| p. 35, eq. (2.25) | `q*` incentive-feasible ⇔ (2.25) ⇔ `β ≥ β̄(σ)`; `β̄ ∈ (0,1)` strictly decreasing; below `β̄` every IF allocation has `q < q*` | `PublicRecord.eq_2_25`, `PublicRecord.betaBar`, `PublicRecord.eq_2_25_iff_betaBar`, `PublicRecord.qstar_IF_iff_betaBar`, `PublicRecord.betaBar_mem_Ioo`, `PublicRecord.betaBar_strictAntiOn`, `PublicRecord.lt_qstar_of_lt_betaBar` |
| p. 36, eqs. (2.26)–(2.28) | buyer take-it-or-leave-it solution, unique | `PublicRecord.tioliSet`, `PublicRecord.tioliSol`, `PublicRecord.tioliSol_of_le`, `PublicRecord.tioliSol_of_lt`, `PublicRecord.tioliSet_eq_empty`, `PublicRecord.tioli_solution`, `PublicRecord.tioli_isMaxOn_iff`, `PublicRecord.tioliSol_snd`, `PublicRecord.tioliSol_fst_eq_qstar_iff` |
| p. 36 | `V^s = 0`, `V^b = σ(u−c)/(1−β)`; equilibria are autarky and one credit equilibrium | `PublicRecord.IsTioliEq`, `PublicRecord.isTioliEq_sellerValue`, `PublicRecord.isTioliEq_buyerValue`, `PublicRecord.key_eq`, `PublicRecord.isTioliEq_iff`, `PublicRecord.credit_eq_unique` |
| p. 36 | efficient iff `c* ≤ σ(u*−c*)/r` ⇔ (2.25) | `PublicRecord.tioli_condition_iff_2_25`, `PublicRecord.VbStar`, `PublicRecord.isTioliEq_VbStar`, `PublicRecord.tioli_efficient_iff` |
| p. 38 | otherwise `q_e = q̂(σ/(r+σ))`, the largest root; `q_e` ↑ `σ`, ↓ `r` | `PublicRecord.VbE`, `PublicRecord.isTioliEq_VbE`, `PublicRecord.qe`, `PublicRecord.qe_eq_qstar_iff`, `PublicRecord.qe_eq_qhat`, `PublicRecord.isTioliEq_fst_eq_qe`, `PublicRecord.roots_eq`, `PublicRecord.qhat_strictMonoOn_sigma`, `PublicRecord.qhat_strictAntiOn_r`, `PublicRecord.qe_monotoneOn_sigma`, `PublicRecord.qe_antitoneOn_r` |
| p. 38 | autarky always an equilibrium; with zero continuation values only `(0,0)` | `PublicRecord.autarky_isTioliEq`, `PublicRecord.autarky_only_allocation` |
| instances | `u = 2√q, c = q`: `β̄(σ) = 1/(1+σ)`, `q̂(k) = 4k²`, `β = 1/3, σ = 1` gives `q_e = 4/9`; `β = 9/10` efficient | `PublicRecord.sqrtLinear_u_qstar`, `PublicRecord.sqrtLinear_c_qstar`, `PublicRecord.sqrtLinear_betaBar`, `PublicRecord.sqrtLinear_qhat`, `PublicRecord.rate_one_third`, `PublicRecord.rate_nine_tenths`, `PublicRecord.sqrtLinear_inefficient`, `PublicRecord.sqrtLinear_efficient` |

## §2.4 Reputation in partnerships, (2.29)–(2.38), pp. 38–41, and appendix (2.50)–(2.53) (Partnership)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 39, eq. (2.29) | law of motion of matched buyers | `Partnership.eNext`, `Partnership.eNext_eq` |
| p. 40, eq. (2.30) | steady state `ē = σ/(σ+λ(1−σ))`, unique | `Partnership.ebar`, `Partnership.ebar_denom_eq`, `Partnership.ebar_denom_pos`, `Partnership.eNext_eq_self_iff`, `Partnership.steady_state_existsUnique` |
| pp. 39–40 | `e_t − ē = [(1−λ)(1−σ)]^t (e_0 − ē)`; `e_t → ē` | `Partnership.ePath_eq`, `Partnership.tendsto_ePath` |
| p. 40 | `ē` increasing in `σ`, decreasing in `λ` | `Partnership.ebar_strictMonoOn_sigma`, `Partnership.ebar_strictAntiOn_l` |
| pp. 40, 43 | `ē ∈ [0,1]`, `ē(0) = 0`, `ē(1) = 1`, derivative, continuity | `Partnership.ebar_nonneg`, `Partnership.ebar_pos`, `Partnership.ebar_le_one`, `Partnership.ebar_zero`, `Partnership.ebar_one`, `Partnership.hasDerivAt_ebar`, `Partnership.ebar_continuousOn` |
| p. 46, appendix | `Δ = (1−β)[1−(1−σ)(1−λ)β] ∈ (0,1)`; matrix form and inverse | `Partnership.pdet`, `Partnership.pmat`, `Partnership.padj`, `Partnership.pdet_eq_book`, `Partnership.pmat_det`, `Partnership.pdet_mem_Ioo`, `Partnership.pmat_mulVec_iff`, `Partnership.pmat_mul_padj`, `Partnership.pmat_inv`, `Partnership.padj_solution` |
| p. 40, eqs. (2.31)–(2.34), (2.50)–(2.51) | buyer values in closed form | `Partnership.valE`, `Partnership.valU`, `Partnership.buyer_values_iff` |
| pp. 40–41, eqs. (2.35)–(2.38), (2.52)–(2.53) | seller values in closed form | `Partnership.seller_values_iff` |
| p. 40 | the system has a unique solution | `Partnership.values_existsUnique` |

## §2.4 Reputation, (2.39)–(2.47) and welfare, pp. 41–44 (Reputation, OptimalSigma)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 42 | the borrowing-limit factor `k = β(1−λ)(1−σ)` | `Reputation.kR`, `Reputation.den_eq_one_sub_kR`, `Reputation.kR_nonneg`, `Reputation.kR_lt_one`, `Reputation.kR_pos_iff`, `Reputation.den_pos` |
| pp. 41–42, eqs. (2.43)–(2.44) | surpluses `V_e − V_u` | `Reputation.valE_sub_valU`, `Reputation.eq_2_43`, `Reputation.eq_2_44` |
| p. 41, eqs. (2.39)–(2.40) | participation ⇔ flow surplus `≥ 0` | `Reputation.valE_sub_beta_valU`, `Reputation.participation_iff` |
| p. 41, eqs. (2.41)–(2.42) | continuation ⇔ surplus `≥ 0` if `σ < 1`; always if `σ = 1` | `Reputation.continuation_iff`, `Reputation.continuation_of_sigma_one` |
| p. 41 | (2.41)–(2.42) ⇒ (2.39)–(2.40), given `V_u ≥ 0` or `σ < 1` | `Reputation.part_of_cont_of_nonneg`, `Reputation.part_of_cont`, `Reputation.printed_cont_imp_part_false` |
| p. 42 | (2.41)∧(2.42) ⇔ `u(q) − y ≥ 0 ∧ y − c(q) ≥ 0` | `Reputation.cont_iff_surplus_nonneg`, `Reputation.printed_p42_typo_false` |
| p. 42, eq. (2.45) | repayment ⇔ `y ≤ (1−λ)β(V_e − V_u)` ⇔ `y ≤ β(1−λ)(1−σ)u(q)` | `Reputation.repay_iff_diff`, `Reputation.repay_iff` |
| pp. 41–42, eq. (2.46) | incentive feasibility ⇔ `A^R` | `Reputation.IncentiveFeasible`, `Reputation.AR`, `Reputation.incentiveFeasible_iff`, `Reputation.AR_eq_setOf` |
| p. 42 | borrowing limit ↑ `β`, ↓ `λ`, ↓ `σ`, ↑ `q`; `A^R` monotone accordingly | `Reputation.kR_strictMono_beta`, `Reputation.kR_strictAnti_l`, `Reputation.kR_strictAnti_sigma`, `Reputation.limit_strictMonoOn_q`, `Reputation.AR_mono_beta`, `Reputation.AR_anti_l`, `Reputation.AR_anti_sigma` |
| pp. 42, 44 | `λ = 1` or `σ = 1` ⇒ `A^R = {(0,0)}`; credit iff `λ < 1 ∧ σ < 1` | `Reputation.AR_eq_singleton`, `Reputation.zero_mem_AR`, `Reputation.printed_AR_empty_false`, `Reputation.singleton_ssubset_AR_iff` |
| p. 42, eq. (2.47) | `q*` implementable ⇔ `c(q*) ≤ β(1−λ)(1−σ)u(q*)` | `Reputation.eq_2_47` |
| p. 43 | ⇔ the curves cross at `q̂ ≥ q*`; (2.47) monotone in `β, λ, σ` ("β close to one" only as monotonicity) | `Reputation.eq_2_47_iff_le_qhat`, `Reputation.eq_2_47_mono` |
| p. 43 | `q̂` facts used for welfare | `OptimalSigma.qhat_of_nonpos`, `OptimalSigma.qhat_nonneg`, `OptimalSigma.qhat_lt_qbar`, `OptimalSigma.qhat_c_div_u` |
| p. 43 | `W*(σ) = ē(σ)·(u−c)(min(q*, q̂))` is the maximum over `A^R` | `OptimalSigma.qR`, `OptimalSigma.Wstar`, `OptimalSigma.qR_nonneg`, `OptimalSigma.surplus_le_surplus_min`, `OptimalSigma.isGreatest_Wstar`, `OptimalSigma.Wstar_eq_sSup` |
| p. 44 | `W*(0) = W*(1) = 0`; `W* > 0` on `(0,1)`; not monotone | `OptimalSigma.Wstar_zero`, `OptimalSigma.Wstar_one`, `OptimalSigma.Wstar_pos`, `OptimalSigma.Wstar_not_monotoneOn`, `OptimalSigma.Wstar_not_antitoneOn` |
| p. 44 | continuity; a maximiser exists on `[0,1]` | `OptimalSigma.qhat_continuousAt_pos`, `OptimalSigma.qhat_continuousAt_zero`, `OptimalSigma.Wstar_continuousOn`, `OptimalSigma.exists_isMaxOn_Wstar` |
| p. 44 | `σ*` solves `c(q*) = β(1−λ)(1−σ*)u(q*)`, uniquely; `σ* < 1` | `OptimalSigma.sigmaStar`, `OptimalSigma.sigmaStar_iff`, `OptimalSigma.constraint_qstar_iff`, `OptimalSigma.sigmaStar_lt_one`, `OptimalSigma.sigmaStar_nonneg_iff` |
| p. 44 | on `[0, σ*]` the constraint is slack and `W*` strictly increasing | `OptimalSigma.qR_eq_qstar`, `OptimalSigma.Wstar_strictMonoOn`, `OptimalSigma.Wstar_le_sigmaStar` |
| p. 44 | a first-order gain above `σ*`; every maximiser has `σ° > σ*`, `q(σ°) < q*`, constraint binding | `OptimalSigma.exists_Wstar_gt`, `OptimalSigma.qR_binds`, `OptimalSigma.optimal_sigma_binds`, `OptimalSigma.binds_everywhere_of_lt`, `OptimalSigma.printed_sigmaStar_not_mem` |
| instance | `u = 2√q, c = q, β = 9/10, λ = 1/10`: `σ* = 31/81`, optimal `σ° > 31/81` with `q < 1` | `OptimalSigma.sqrtLinear_optimal_sigma` |

## Not formalised

Figures 2.1–2.8 (diagrammatic intuition; Fig. 2.3 through the bargaining set and frontier), the
individual-punishment remark (pp. 35–36, "very little is changed"), the subgame-perfection
narrative of pp. 38–39 (decision 6), strict shrinkage of the bounded-default set for every
`δ₁ < δ₂` (monotone shrinkage and the loss of `q*` are proved), the literal limit `β → 1` on
p. 43 (false in general; monotonicity proved), and §2.5 Further readings.
