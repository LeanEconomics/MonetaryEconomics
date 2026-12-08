# Source map: Nosal and Rocheteau (2011), Chapter 7, Information, Monetary Policy, and the Inflation–Output Trade-Off

Every numbered equation and precise claim of Chapter 7 (pp. 161–193, with the appendix), with the
Lean statement. Book pages; Lean names relative to the namespace
`NosalRocheteau.InformationInflation`. Results from the two core projects are reused, not
restated. Following decision 6 of the proposal, §7.2 formalises the signalling game itself: a
continuum of offers, perfect Bayesian equilibrium and the intuitive criterion. Departures from the
printed text are in [corrections.md](corrections.md).

## §7.1 Stochastic money growth, (7.1)–(7.6), pp. 162–166 (Uninformed)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 163 | `R̄ = (1−α)/γ̲ + α/γ̄`, strictly between `1/γ̄` and `1/γ̲` | `Uninformed.Rbar`, `Uninformed.Rbar_pos`, `Uninformed.Rbar_mem_Ioo` |
| p. 165, eq. (7.3) | uninformed: `β` times Ch 4's money demand with `i = 1/(βR̄) − 1` | `Uninformed.iU`, `Uninformed.obj73`, `Uninformed.obj73_eq`, `Uninformed.obj73_isMaxOn_iff`, `Uninformed.demandObj_c_eq` |
| p. 165, eq. (7.4) | unique solution; `u'/c' = 1 + i/σ`; `q = q*` iff `R̄ = 1/β` | `Uninformed.uninformed_existsUnique`, `Uninformed.uninformed_q_eq`, `Uninformed.uninformed_foc`, `Uninformed.uninformed_q_eq_qstar_iff`, `Uninformed.iU_pos_iff`, `Uninformed.iU_eq_zero_iff`, `Uninformed.sqrtLinear_uninformed_q` |
| p. 165 | many `(γ̲, γ̄)` give the Friedman rule (for `γ̄ > αβ`) | `Uninformed.friedman_rule_existsUnique` |
| p. 166 | informed: `q_L(m) ≤ q_H(m)`; `i·R̄ = ı̂` | `Uninformed.ihat`, `Uninformed.qHm`, `Uninformed.qLm`, `Uninformed.qL_le_qH`, `Uninformed.iU_mul_Rbar`, `Uninformed.ihat_eq_zero_iff` |
| p. 166, eqs. (7.5)–(7.6) | (7.6) is the FOC of (7.5); its root is unique (unproved in the book) | `Uninformed.Sinf`, `Uninformed.obj75`, `Uninformed.foc76`, `Uninformed.obj75_eq`, `Uninformed.obj75_isMaxOn_iff`, `Uninformed.Sinf_demandShape`, `Uninformed.Sinf_demandSmooth`, `Uninformed.hasDerivAt_Sinf`, `Uninformed.informed_existsUnique`, `Uninformed.informed_isMaxOn_iff_foc`, `Uninformed.foc76_unique`, `Uninformed.foc76_existsUnique` |
| p. 166 | `ı̂ = 0` ⇒ `q_L = q_H = q*` | `Uninformed.informed_friedman_rule` |

## §7.2 The offers, (7.12)–(7.20), pp. 171–174 (SeparatingOffer)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 171, eqs. (7.12)–(7.14) | the L offer is the complete-information take-it-or-leave-it offer | `SeparatingOffer.qL`, `SeparatingOffer.dL`, `SeparatingOffer.UL`, `SeparatingOffer.qL_eq_min`, `SeparatingOffer.dL_eq_min`, `SeparatingOffer.qL_mem`, `SeparatingOffer.qL_pos`, `SeparatingOffer.dL_le_m`, `SeparatingOffer.offerL_isMaxOn`, `SeparatingOffer.offerL_unique`, `SeparatingOffer.UL_eq`, `SeparatingOffer.UL_nonneg`, `SeparatingOffer.UL_pos` |
| pp. 171–173, eqs. (7.15)–(7.16) | the H problem has a unique solution; both constraints bind (the book's two steps) | `SeparatingOffer.Accept`, `SeparatingOffer.HSet`, `SeparatingOffer.qH`, `SeparatingOffer.dH`, `SeparatingOffer.offerH_mem`, `SeparatingOffer.offerH_isMaxOn`, `SeparatingOffer.offerH_unique`, `SeparatingOffer.offerH_binds`, `SeparatingOffer.ic_binds`, `SeparatingOffer.pc_binds`, `SeparatingOffer.completeInfo_violates_ic`, `SeparatingOffer.relaxed_violates_pc` |
| p. 173, eqs. (7.17)–(7.19) | (7.17); `d_H = c(q_H)/φ_H`; `U_H^b` formula, decreasing in `q` | `SeparatingOffer.lhs717`, `SeparatingOffer.qH_717`, `SeparatingOffer.dH_eq`, `SeparatingOffer.UH_eq_of_ic_binds`, `SeparatingOffer.UH_eq_719`, `SeparatingOffer.payoff_strictAnti_of_ic_binds` |
| p. 173 | `q_H` the unique root in `(0, q_L)`, the smallest root | `SeparatingOffer.hinv`, `SeparatingOffer.qHof`, `SeparatingOffer.qHof_spec`, `SeparatingOffer.qHof_mem_Ioo`, `SeparatingOffer.qHof_unique`, `SeparatingOffer.qHof_le_of_root`, `SeparatingOffer.qH_mem`, `SeparatingOffer.qH_mem_Ioo`, `SeparatingOffer.qH_unique_root`, `SeparatingOffer.qH_le_of_root` |
| pp. 173–174 | `c(q_H) < c(q_L)`; `d_H < d_L ≤ m` | `SeparatingOffer.c_qH_lt`, `SeparatingOffer.dH_le_dL`, `SeparatingOffer.dH_lt_dL` |
| p. 174, eq. (7.20) | the closed form for `u = 2√q, c = q`; `φ_H = φ_L` ⇒ `q_H = q_L` | `SeparatingOffer.qH720`, `SeparatingOffer.sqrtLinear_qL`, `SeparatingOffer.sqrtLinear_qHof`, `SeparatingOffer.sqrtLinear_qH`, `SeparatingOffer.qH720_one`, `SeparatingOffer.qHof_one` |

## §7.2 The signalling game, (7.7)–(7.11), pp. 166–169 (SignallingGame)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 167–168, Fig. 7.2 | the game: two buyer types `φ_L < φ_H`, offers in `ℝ≥0 × [0, m]`, seller beliefs | `SignallingGame.SigGame`, `SignallingGame.SigGame.val`, `SignallingGame.SigGame.offers`, `SignallingGame.SigGame.Profile`, `SignallingGame.SigGame.postVal`, `SignallingGame.SigGame.postVal_eq`, `SignallingGame.SigGame.postVal_zero`, `SignallingGame.SigGame.postVal_one`, `SignallingGame.SigGame.φL_le_postVal`, `SignallingGame.SigGame.postVal_le_φH`, `SignallingGame.SigGame.postVal_lt_φH` |
| p. 169, eq. (7.7) | the acceptance set `A(λ)`: sequentially rational, and the largest such rule | `SignallingGame.SigGame.sellerGain`, `SignallingGame.SigGame.acceptSet`, `SignallingGame.SigGame.SellerRational`, `SignallingGame.SigGame.acceptSet_sellerRational`, `SignallingGame.SigGame.subset_acceptSet`, `SignallingGame.SigGame.sellerGain_pos_of_c_lt`, `SignallingGame.SigGame.sellerGain_le` |
| p. 169, eq. (7.8) | the buyer's payoff `[u(q) − φd]·𝟙_A(q,d)` | `SignallingGame.SigGame.buyerPayoff`, `SignallingGame.SigGame.buyerPayoff_of_mem`, `SignallingGame.SigGame.buyerPayoff_of_notMem`, `SignallingGame.SigGame.buyerPayoff_zero` |
| pp. 168–169 | perfect Bayesian equilibrium (pure offers) | `SignallingGame.SigGame.IsPBE`, `SignallingGame.SigGame.UL`, `SignallingGame.SigGame.UH`, `SignallingGame.SigGame.IsPBE.UL_nonneg`, `SignallingGame.SigGame.IsPBE.UH_nonneg`, `SignallingGame.SigGame.IsPBE.mem_acc_of_c_lt`, `SignallingGame.SigGame.IsPBE.c_le_of_mem_acc`, `SignallingGame.SigGame.exists_offer_strict`, `SignallingGame.SigGame.IsPBE.UL_pos`, `SignallingGame.SigGame.IsPBE.UH_pos`, `SignallingGame.SigGame.IsPBE.offerL_mem_acc`, `SignallingGame.SigGame.IsPBE.offerH_mem_acc` |
| p. 169, eqs. (7.9)–(7.11) | the intuitive criterion | `SignallingGame.SigGame.BreaksIC`, `SignallingGame.SigGame.SatisfiesIC`, `SignallingGame.SigGame.ic_gap`, `SignallingGame.SigGame.satisfiesIC_of_UL_le_UH` |
| instance | `u = 2√q, c = q, φ_L = 1, φ_H = 2, m = 1, π = 1/2` | `SignallingGame.SigGame.sqrtGame` |

## §7.2 No pooling, pp. 169–171 (NoPooling)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 169–170, Fig. 7.3 | an accepted pooling offer `≠ (0,0)` has `q̄, d̄ > 0` and `c(q̄) < φ_H d̄` | `NoPooling.exists_u_close_below`, `NoPooling.pooling_pos`, `NoPooling.pooling_c_lt` |
| pp. 169–171 | the explicit deviation in the shaded region breaks the criterion; with `m > 0` no pooling PBE satisfies it | `NoPooling.pooling_breaksIC`, `NoPooling.not_isPBE_of_offerL_zero`, `NoPooling.no_pooling_of_m_pos` |
| p. 171 | with `m = 0` the zero pooling offer is a PBE satisfying the criterion | `NoPooling.eq_zero_of_mem_acc`, `NoPooling.zeroMoney_payoffs`, `NoPooling.zeroMoney_satisfiesIC`, `NoPooling.zeroPooling`, `NoPooling.zeroMoney_pooling_isPBE`, `NoPooling.pooling_survives_of_m_zero`, `NoPooling.sqrtGameNoMoney`, `NoPooling.sqrtGameNoMoney_pooling` |
| p. 171 | the L type gets at least the complete-information surplus; in a separating equilibrium exactly, with the take-it-or-leave-it offer (7.12)–(7.14) | `NoPooling.ciL`, `NoPooling.le_ciL`, `NoPooling.ciL_nonneg`, `NoPooling.ciL_le_UL`, `NoPooling.UL_le_ciL_of_separating`, `NoPooling.UL_eq_ciL_of_separating`, `NoPooling.offerL_eq_of_separating` |

## §7.2 The separating equilibrium, (7.15)–(7.16), pp. 171–173 (SeparatingPBE)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 171 | the L offer | `SeparatingPBE.offerLci`, `SeparatingPBE.c_offerLci`, `SeparatingPBE.offerLci_mem`, `SeparatingPBE.payoffL_offerLci` |
| pp. 171–172, eqs. (7.15)–(7.16) | the H problem | `SeparatingPBE.hFeasible`, `SeparatingPBE.hPayoff`, `SeparatingPBE.IsHSolution`, `SeparatingPBE.offerLci_mem_hFeasible`, `SeparatingPBE.zero_mem_hFeasible`, `SeparatingPBE.mem_hFeasible_of_c_le`, `SeparatingPBE.hPayoff_nonneg`, `SeparatingPBE.hPayoff_pos`, `SeparatingPBE.hFeasible_eq`, `SeparatingPBE.offerHsep`, `SeparatingPBE.offerHsep_isHSolution`, `SeparatingPBE.offerHsep_unique` |
| p. 172, Fig. 7.4 | the belief system; the separating offers form a PBE satisfying the criterion | `SeparatingPBE.sepBel`, `SeparatingPBE.sepProfile`, `SeparatingPBE.sepBel_zero_or_one`, `SeparatingPBE.mem_hFeasible_of_accepted`, `SeparatingPBE.sepProfile_isPBE`, `SeparatingPBE.sepProfile_payoffs`, `SeparatingPBE.sepProfile_satisfiesIC`, `SeparatingPBE.separating_isPBE_satisfiesIC` |
| p. 172 | the criterion selects the Pareto-best separating equilibrium | `SeparatingPBE.separating_UH_le` |
| pp. 169–173 | the unique outcome surviving the criterion (`m > 0`); `d_H < d_L` | `SeparatingPBE.outcome_of_satisfiesIC`, `SeparatingPBE.offers_unique_of_satisfiesIC`, `SeparatingPBE.unique_IC_offers`, `SeparatingPBE.offerHsep_ne` |
| instance | the separating equilibrium of `SignallingGame.SigGame.sqrtGame` | `SeparatingPBE.sqrtGame_separating` |

## §7.3 Equilibrium, (7.21)–(7.29), pp. 174–177 (SignallingEquilibrium)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 174–175, eqs. (7.21)–(7.23) | the money-holding problem in real balances; the display before (7.21) omits resale value | `SignallingEquilibrium.obj721`, `SignallingEquilibrium.obj723`, `SignallingEquilibrium.obj174`, `SignallingEquilibrium.obj721_eq`, `SignallingEquilibrium.obj721_isMaxOn_iff`, `SignallingEquilibrium.obj721_eq_obj174_add`, `SignallingEquilibrium.printed_174_ne`, `SignallingEquilibrium.sqrtLinear_printed_174_ne`, `SignallingEquilibrium.tq_c`, `SignallingEquilibrium.obj723_eq_obj727`, `SignallingEquilibrium.obj723_lt_of_gt`, `SignallingEquilibrium.obj723_isMaxOn_iff` |
| p. 176, eqs. (7.24)–(7.26) | derivatives of `S_L`, `S_H`, and of `q_H(q_L) ≥ 0`; `S_H` is differentiated in `q_L` | `SignallingEquilibrium.hasDerivAt_SL`, `SignallingEquilibrium.hasDerivAt_SH`, `SignallingEquilibrium.hasDerivAt_qHof`, `SignallingEquilibrium.hasDerivAt_hinv`, `SignallingEquilibrium.dqH_nonneg`, `SignallingEquilibrium.printed_725_false`, `SignallingEquilibrium.sqrtLinear_printed_725_false` |
| p. 176 | `S_L`, `S_H` increase in `q_L` | `SignallingEquilibrium.SL_strictMonoOn`, `SignallingEquilibrium.SH_strictMonoOn`, `SignallingEquilibrium.qHof_strictMonoOn` |
| p. 176, eq. (7.27) | the objective is concave (unproved in the book: needs `R` antitone) | `SignallingEquilibrium.Rfun`, `SignallingEquilibrium.Rfun_eq_ratio`, `SignallingEquilibrium.Rfun_nonneg`, `SignallingEquilibrium.Rfun_pos`, `SignallingEquilibrium.Rfun_lt_one`, `SignallingEquilibrium.Rfun_antitoneOn`, `SignallingEquilibrium.SH_concaveOn`, `SignallingEquilibrium.obj727`, `SignallingEquilibrium.obj727_strictConcaveOn` |
| pp. 176–177, eq. (7.28) | FOC; right side from `+∞` to `0` (needs `u'(0) = ∞`); unique root (Darboux) | `SignallingEquilibrium.dobj727`, `SignallingEquilibrium.rhs728`, `SignallingEquilibrium.hasDerivAt_obj727`, `SignallingEquilibrium.dobj727_eq`, `SignallingEquilibrium.dobj727_eq_zero_iff`, `SignallingEquilibrium.rhs728_eq`, `SignallingEquilibrium.tendsto_rhs728`, `SignallingEquilibrium.rhs728_qstar`, `SignallingEquilibrium.rhs728_pos`, `SignallingEquilibrium.rhs728_strictAntiOn`, `SignallingEquilibrium.exists_root728`, `SignallingEquilibrium.rhs728_existsUnique`, `SignallingEquilibrium.obj727_isMaxOn_iff`, `SignallingEquilibrium.obj727_existsUnique`, `SignallingEquilibrium.obj727_isMaxOn_zero_iff`, `SignallingEquilibrium.qLeq`, `SignallingEquilibrium.qLeq_spec`, `SignallingEquilibrium.qLeq_isMaxOn` |
| p. 177 | `φ_{t−1} = γ̄c(q_L)/M` | `SignallingEquilibrium.phi_eq` |
| p. 177, eq. (7.29) | `S'_H ≤ S'_L`, strict iff `q_L < q*` | `SignallingEquilibrium.SH_deriv_le`, `SignallingEquilibrium.SH_deriv_lt_iff` |

## §7.4 The inflation–output trade-off, (7.30)–(7.31), pp. 177–184 (TradeOff)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 177, Fig. 7.5 | Phillips curve and velocity | `TradeOff.phillips_velocity` |
| p. 179 | with `c` linear, `d_H/q_H = γ̲/φ`, `d_L/q_L = γ̄/φ` | `TradeOff.linear_prices`, `TradeOff.sqrtLinear_prices` |
| pp. 179–180 | `Γ`, `Γ_α`; "`Γ_α ≈ 1/γ̲ − 1/γ̄` near `ı̂ = 0`" as an exact bound and a limit; `dq_L/dα < 0` near `ı̂ = 0` | `TradeOff.Gam`, `TradeOff.GammaA`, `TradeOff.Gam_affine`, `TradeOff.hasDerivAt_Gam_alpha`, `TradeOff.Gam_strictMonoOn`, `TradeOff.GammaA_eq`, `TradeOff.GammaA_bound`, `TradeOff.GammaA_pos`, `TradeOff.tendsto_GammaA`, `TradeOff.qL_lt_of_GammaA_pos`, `TradeOff.qL_strictAnti_alpha` |
| pp. 180–181 | `α → 0⁺` with `γ̲ = β`: `dq_H/dα = 0`, `dY/dα > 0`, `dW/dα > 0` (right derivatives) | `TradeOff.qLa`, `TradeOff.qHa`, `TradeOff.qHt`, `TradeOff.Ya`, `TradeOff.Wa`, `TradeOff.tendsto_qLa`, `TradeOff.tendsto_qHa`, `TradeOff.tendsto_slope_qHa`, `TradeOff.tendsto_slope_SH`, `TradeOff.tendsto_slope_Y`, `TradeOff.tendsto_slope_W`, `TradeOff.hasDerivWithinAt_Y_W`, `TradeOff.sqrtLinear_slope_Y_pos` |
| p. 181 | the discontinuity at `α = 0` | `TradeOff.alpha_zero_q_eq_qstar`, `TradeOff.discontinuity_at_zero` |
| p. 184 | Friedman rule ⇒ `γ̲ < β < γ̄`; `q_L → q*` as `ı̂ → 0` | `TradeOff.friedman_rule_gamma`, `TradeOff.qLeq_friedman`, `TradeOff.tendsto_qLeq` |
| p. 184, eqs. (7.30)–(7.31) | `q_H < q*`, the smallest root; efficient iff `γ̲ = β = γ̄` | `TradeOff.qH_730`, `TradeOff.qH_730_smallest`, `TradeOff.efficient_iff_731` |

## §7.5 Informed sellers: the screening problem, (7.32)–(7.39), (7.42)–(7.49), pp. 184–190 (Screening)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 185, eq. (7.32); p. 189, eqs. (7.42)–(7.46) | the buyer's menu problem and its constraints | `Screening.Menu`, `Screening.buyerObj`, `Screening.Feasible`, `Screening.IsOptimal`, `Screening.buyerObj_eq_732` |
| pp. 189–190 | (7.43) and (7.46) bind; (7.47)–(7.48) are (7.37)–(7.38) | `Screening.exists_gt_c_lt`, `Screening.not_ir_H_lt_and_ic_H_lt`, `Screening.not_ir_L_lt_and_ic_L_lt`, `Screening.ic_H_eq`, `Screening.pooled_cut_payment`, `Screening.ir_L_eq`, `Screening.binding_747_748` |
| p. 190, third step | the printed deviation (lower `q`) does not work; cutting the payment does | `Screening.lower_q_lowers_buyerObj`, `Screening.lower_q_raises_seller`, `Screening.printed_deviation_fails` |
| p. 186, eq. (7.39) | the information rent | `Screening.rent_739`, `Screening.rent_pos_iff` |
| p. 190, eq. (7.49); p. 186 | `d_L ≤ d_H`, `q_L ≤ q_H`; pooling or strictly separating | `Screening.ineq_749`, `Screening.dL_le_dH`, `Screening.qL_le_qH`, `Screening.pooling_or_separating` |
| p. 190 | the reduction to the binding constraints; "(7.6)" should be the `S_H^b` objective | `Screening.feasible_of_binding`, `Screening.ic_L_iff_of_binding`, `Screening.substitute_750` |

## Appendix: the two-step reduction, (7.50)–(7.59), pp. 190–192 (ScreeningReduction)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 190, eqs. (7.50)–(7.51) | the H-state problem: attained, unique | `ScreeningReduction.budgetH`, `ScreeningReduction.qHof`, `ScreeningReduction.dHof`, `ScreeningReduction.SHb`, `ScreeningReduction.SHb_attained`, `ScreeningReduction.le_SHb`, `ScreeningReduction.SHb_unique` |
| p. 191, eqs. (7.52)–(7.53) | `S_H^b` piecewise; decreasing, differentiable (also at the kink), concave (the book's "easy to check") | `ScreeningReduction.SHb_eq_752`, `ScreeningReduction.SHb_eq_753`, `ScreeningReduction.qHof_antitoneOn`, `ScreeningReduction.SHb_strictAntiOn`, `ScreeningReduction.SHb_concaveOn`, `ScreeningReduction.hasDerivAt_tS_ratio`, `ScreeningReduction.hasDerivAt_SHb`, `ScreeningReduction.hasDerivAt_SHb_752`, `ScreeningReduction.hasDerivAt_SHb_753` |
| p. 191, eqs. (7.54)–(7.56) | the L-state problem; an optimal menu exists (omitted in the book); optimal iff from the maximiser | `ScreeningReduction.Fobj`, `ScreeningReduction.Qmax`, `ScreeningReduction.menuOf`, `ScreeningReduction.Fobj_continuousOn`, `ScreeningReduction.exists_isMaxOn_Fobj`, `ScreeningReduction.Fobj_strictConcaveOn`, `ScreeningReduction.Fobj_lt_qstar`, `ScreeningReduction.menuOf_feasible`, `ScreeningReduction.buyerObj_le_Fobj`, `ScreeningReduction.isOptimal_iff`, `ScreeningReduction.exists_isOptimal` |
| p. 192, eq. (7.57) | the FOC; unique maximiser; `q_L ≤ q*`; positive rent | `ScreeningReduction.Fderiv`, `ScreeningReduction.hasDerivAt_Fobj`, `ScreeningReduction.Fderiv_eq`, `ScreeningReduction.pos_of_isMaxOn`, `ScreeningReduction.foc_757`, `ScreeningReduction.isMaxOn_of_foc`, `ScreeningReduction.isMaxOn_unique`, `ScreeningReduction.le_qstar_of_isMaxOn`, `ScreeningReduction.rent_pos_of_isOptimal` |
| p. 192, eq. (7.58) | case 1: `q_H = q*`, `q̃_L < q*` | `ScreeningReduction.qtilde`, `ScreeningReduction.qtilde_mem`, `ScreeningReduction.ratio_qtilde`, `ScreeningReduction.eq_qtilde_iff`, `ScreeningReduction.case1_condition_iff`, `ScreeningReduction.case1`, `ScreeningReduction.case1_converse` |
| p. 192, eq. (7.59) | case 2: a unique root below `q*` | `ScreeningReduction.case2_759`, `ScreeningReduction.root_759_unique`, `ScreeningReduction.root_759_lt_qstar`, `ScreeningReduction.case2_dL_iff`, `ScreeningReduction.ratio_quotient_759` |
| p. 192 | case 3 and the threshold: exists iff `φ_L > (1−α)φ_H` | `ScreeningReduction.qbar3`, `ScreeningReduction.Fderiv_Qmax`, `ScreeningReduction.isMaxOn_Qmax_iff`, `ScreeningReduction.not_case3_of_qstar_le`, `ScreeningReduction.case3_iff`, `ScreeningReduction.never_case3`, `ScreeningReduction.threshold_rate_pos`, `ScreeningReduction.threshold_eq`, `ScreeningReduction.case3_iff_threshold`, `ScreeningReduction.threshold_exists_iff` |
| p. 192 | `q_L`, `q_H` increasing in `m` | `ScreeningReduction.le_qHof`, `ScreeningReduction.qL_mono_m`, `ScreeningReduction.qH_mono_m` |
| instances | `u = 2√q, c = q` | `ScreeningReduction.sqrtLinear_qtilde`, `ScreeningReduction.sqrtLinear_qtilde_num`, `ScreeningReduction.sqrtLinear_qbar3_num`, `ScreeningReduction.sqrtLinear_case1`, `ScreeningReduction.sqrtLinear_case3_iff`, `ScreeningReduction.sqrtLinear_never_case3` |

## §7.5 and the appendix: equilibrium, (7.40)–(7.41), (7.60)–(7.61), pp. 186–187, 192–193 (ScreeningEquilibrium)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 187, eq. (7.40) | at `ı̂ = 0` the objective in real balances | `ScreeningEquilibrium.ihat`, `ScreeningEquilibrium.ihat_eq_zero_iff`, `ScreeningEquilibrium.kappa_eq`, `ScreeningEquilibrium.phi_lt`, `ScreeningEquilibrium.obj740`, `ScreeningEquilibrium.objL`, `ScreeningEquilibrium.obj740_eq`, `ScreeningEquilibrium.obj732_eq_740` |
| p. 187, eq. (7.41) | `q_H = q*`; `q_L < q*` iff `γ̲ < γ̄`; efficient iff `γ̲ = γ̄` | `ScreeningEquilibrium.qL740`, `ScreeningEquilibrium.objL_strictConcaveOn`, `ScreeningEquilibrium.hasDerivAt_objL`, `ScreeningEquilibrium.ratio_qL740`, `ScreeningEquilibrium.eq_qL740_iff`, `ScreeningEquilibrium.isMaxOn_objL`, `ScreeningEquilibrium.isMaxOn_740_iff`, `ScreeningEquilibrium.isMaxOn_740_iff_eq`, `ScreeningEquilibrium.qL_lt_qstar_iff`, `ScreeningEquilibrium.efficient_iff` |
| p. 187 | at `ı̂ = 0` the constraints `d ≤ m` can be ignored; no solution for `ı̂ < 0` | `ScreeningEquilibrium.mem_dom760_iff`, `ScreeningEquilibrium.Fobj_le_Wstar`, `ScreeningEquilibrium.Fobj_at_case1`, `ScreeningEquilibrium.isMaxOn_ihat_zero_iff`, `ScreeningEquilibrium.not_isMaxOn_of_ihat_neg` |
| p. 193, eq. (7.60) | money demand; solutions exist | `ScreeningEquilibrium.obj760`, `ScreeningEquilibrium.dom760`, `ScreeningEquilibrium.qH760`, `ScreeningEquilibrium.budget760`, `ScreeningEquilibrium.qH760_eq`, `ScreeningEquilibrium.obj760_eq`, `ScreeningEquilibrium.Fobj760_eq`, `ScreeningEquilibrium.Fobj_le_sstar`, `ScreeningEquilibrium.Fobj_zero`, `ScreeningEquilibrium.exists_isMaxOn_760`, `ScreeningEquilibrium.Fobj_diag`, `ScreeningEquilibrium.pos_z_of_isMaxOn`, `ScreeningEquilibrium.isMaxOn_Fobj_of_isMaxOn`, `ScreeningEquilibrium.pos_qL_of_isMaxOn` |
| p. 193 | `d_H ≤ m` binds | `ScreeningEquilibrium.budget_le_of_isMaxOn`, `ScreeningEquilibrium.c_tq_eq`, `ScreeningEquilibrium.dH_binds` |
| p. 193, eq. (7.61) | the FOC at every optimum; the second term vanishes if `d_L ≤ m` is slack | `ScreeningEquilibrium.foc_761`, `ScreeningEquilibrium.foc_761_interior` |
| p. 193 | as `ı̂ → 0⁺`, `q_L → q̃_L` and `q_H → q*` for any choice of optima | `ScreeningEquilibrium.tendsto_of_value`, `ScreeningEquilibrium.tendsto_ihat_zero`, `ScreeningEquilibrium.exists_selection` |
| pp. 186–187 | the sign flip: `q_L ≤ q_H`, `d_L ≤ d_H = m` | `ScreeningEquilibrium.output_velocity_order`, `ScreeningEquilibrium.limit_qL_lt_qH` |
| instances | `α = 1/2, γ̲ = 1, γ̄ = 2, σ = 1`: `q_L = 1/4`, limits `1/4` and `1` | `ScreeningEquilibrium.sqrtLinear_qL740`, `ScreeningEquilibrium.sqrtLinear_ihat_zero`, `ScreeningEquilibrium.sqrtLinear_tendsto` |

## Supporting definitions and lemmas

Auxiliary declarations used in the proofs above (positivity, continuity, measurability,
structure fields, intermediate identities); each carries a docstring with its book reference.

| Module | Lean |
| --- | --- |
| Uninformed | `Uninformed.ratio_qstar`, `Uninformed.hasDerivAt_tS_of_pos`, `Uninformed.strictConcaveOn_comp_div`, `Uninformed.concaveOn_comp_div` |
| SeparatingOffer | `SeparatingOffer.lhs717_zero`, `SeparatingOffer.lhs717_eq`, `SeparatingOffer.lhs717_strictMonoOn`, `SeparatingOffer.lhs717_continuousOn`, `SeparatingOffer.surplus_le_lhs717`, `SeparatingOffer.hinv_spec`, `SeparatingOffer.hinv_lhs717`, `SeparatingOffer.eq_hinv`, `SeparatingOffer.surplus_mem_range`, `SeparatingOffer.lhs717_qHof`, `SeparatingOffer.qHof_nonneg`, `SeparatingOffer.qHof_le`, `SeparatingOffer.ratio_le_one` |
| SignallingGame | `SignallingGame.SigGame.mk`, `SignallingGame.SigGame.P`, `SignallingGame.SigGame.φL`, `SignallingGame.SigGame.φH`, `SignallingGame.SigGame.m`, `SignallingGame.SigGame.prior`, `SignallingGame.SigGame.φL_pos`, `SignallingGame.SigGame.φL_lt_φH`, `SignallingGame.SigGame.m_nonneg`, `SignallingGame.SigGame.prior_pos`, `SignallingGame.SigGame.prior_lt_one`, `SignallingGame.SigGame.val_false`, `SignallingGame.SigGame.val_true`, `SignallingGame.SigGame.φH_pos`, `SignallingGame.SigGame.zero_mem_offers`, `SignallingGame.SigGame.Profile.mk`, `SignallingGame.SigGame.Profile.offerL`, `SignallingGame.SigGame.Profile.offerH`, `SignallingGame.SigGame.Profile.acc`, `SignallingGame.SigGame.Profile.bel`, `SignallingGame.SigGame.IsPBE.mk`, `SignallingGame.SigGame.IsPBE.offerL_mem`, `SignallingGame.SigGame.IsPBE.offerH_mem`, `SignallingGame.SigGame.IsPBE.bel_nonneg`, `SignallingGame.SigGame.IsPBE.bel_le_one`, `SignallingGame.SigGame.IsPBE.seller`, `SignallingGame.SigGame.IsPBE.optL`, `SignallingGame.SigGame.IsPBE.optH`, `SignallingGame.SigGame.IsPBE.bayes_pool`, `SignallingGame.SigGame.IsPBE.bayes_sepL`, `SignallingGame.SigGame.IsPBE.bayes_sepH` |
| SignallingEquilibrium | `SignallingEquilibrium.deriv_sub_eq`, `SignallingEquilibrium.one_le_ratio`, `SignallingEquilibrium.deriv_sub_nonneg`, `SignallingEquilibrium.deriv_sub_pos`, `SignallingEquilibrium.deriv_sub_qstar`, `SignallingEquilibrium.tendsto_ratio`, `SignallingEquilibrium.hasDerivAt_lhs717`, `SignallingEquilibrium.deriv_lhs717_pos`, `SignallingEquilibrium.hinv_monotoneOn`, `SignallingEquilibrium.hinv_image`, `SignallingEquilibrium.hinv_continuousAt`, `SignallingEquilibrium.surplus_lt_lhs717`, `SignallingEquilibrium.surplus_mem_Ioo`, `SignallingEquilibrium.qHof_zero`, `SignallingEquilibrium.qHof_continuousOn`, `SignallingEquilibrium.k_lt_one`, `SignallingEquilibrium.bracket_eq`, `SignallingEquilibrium.rhs728_ge`, `SignallingEquilibrium.obj727_isMaxOn_of_root`, `SignallingEquilibrium.qLeq_of_nonpos` |
| TradeOff | `TradeOff.ihat_strictMono`, `TradeOff.tendsto_qstar_of_ratio`, `TradeOff.ratio_sub_one_le`, `TradeOff.hasDerivWithinAt_update`, `TradeOff.ihat_beta`, `TradeOff.qLa_spec`, `TradeOff.qHt_lt_qstar`, `TradeOff.ratio_qLa_le`, `TradeOff.surplus_gap_le`, `TradeOff.tendsto_slope_SL`, `TradeOff.surplus_qLa_isLittleO` |
| Screening | `Screening.Menu.mk`, `Screening.Menu.qL`, `Screening.Menu.dL`, `Screening.Menu.qH`, `Screening.Menu.dH`, `Screening.Feasible.mk`, `Screening.Feasible.qL_nonneg`, `Screening.Feasible.qH_nonneg`, `Screening.Feasible.dL_nonneg`, `Screening.Feasible.dL_le`, `Screening.Feasible.dH_nonneg`, `Screening.Feasible.dH_le`, `Screening.Feasible.ir_L`, `Screening.Feasible.ir_H`, `Screening.Feasible.ic_L`, `Screening.Feasible.ic_H` |
| ScreeningReduction | `ScreeningReduction.concave_le_tangent`, `ScreeningReduction.exists_left_gt_of_deriv_neg`, `ScreeningReduction.exists_right_gt_of_deriv_pos`, `ScreeningReduction.tendsto_ratio`, `ScreeningReduction.ratio_qstar`, `ScreeningReduction.deriv_u_eq_ratio_mul`, `ScreeningReduction.tS_monotoneOn`, `ScreeningReduction.budgetH_ge`, `ScreeningReduction.budgetH_c_div`, `ScreeningReduction.mem_Icc_Qmax_iff`, `ScreeningReduction.c_div_mem`, `ScreeningReduction.Qmax_pos`, `ScreeningReduction.c_Qmax_div`, `ScreeningReduction.tq_c_of_le`, `ScreeningReduction.budgetH_pos_of_mem`, `ScreeningReduction.ratio_pos` |

## Not formalised

The Lucas quotation and the signal-extraction and sticky-price narrative (pp. 178–179), the game
trees of Figs. 7.1, 7.2 and 7.7, Fig. 7.6 and its numbers, the "deflation hurts" narrative and
Further readings. Also: `dq_L/dα` as an actual derivative (it needs second derivatives; stated as
strict decrease), the general (7.1)–(7.2) (formalised through (7.3), (7.5) and (7.21), with CM
linearity from the Chapter 1 core), mixed offers in the signalling game (pure offers, as in the
book), existence of a root of (7.59) for every `m` (uniqueness, the bound `q < q*`, and existence
when case 2 is optimal are proved), uniqueness of the maximiser of (7.60) (the limits hold for any
choice of optima), and a single theorem comparing the signs in §7.2 and §7.5 (each side is proved
in its module). The intuitive criterion is the book's version (7.9)–(7.11); the seller's
acceptance rule may be any sequentially rational rule, with `A(λ)` the largest.
