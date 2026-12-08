# Corrections to the source

Places where Chapter 7 of Nosal and Rocheteau (2011), *Money, Payments, and Liquidity*, is false,
imprecise, or relies on an unstated hypothesis, and where the Lean statement departs from the
printed one. Each was found in the chapter survey (`notes-NosalRocheteau/survey_ch07.md`) or
during formalisation, and confirmed by formalisation. Lean names are relative to the namespace
`NosalRocheteau.InformationInflation`.

## Claims that are false as printed

| Where | Book says | Finding |
| --- | --- | --- |
| p. 171 | pooling offers are not compatible with an equilibrium satisfying the intuitive criterion | False when the buyer holds no money (`m = 0`): the only outcome is no trade and the pooling PBE at `(0,0)` satisfies the criterion. True for every `m > 0`, for every pooling PBE including the zero and rejected offers. Proved: `NoPooling.no_pooling_of_m_pos`; counterexample `NoPooling.sqrtGameNoMoney_pooling` (general: `NoPooling.pooling_survives_of_m_zero`). |
| p. 176, eq. (7.25); p. 177, eq. (7.29) | left side `dS_H/dq_H` | The left side is `dS_H/dq_L = R(q_H)·S'_L`. The derivative in `q_H` is `u'(q_H) − c'(q_H)`, which is positive at `q_L = q*` where the right side is `0`. Proved: `SignallingEquilibrium.hasDerivAt_SH`; counterexamples `SignallingEquilibrium.printed_725_false`, `SignallingEquilibrium.sqrtLinear_printed_725_false`. |
| p. 174, display before (7.21) | the buyer's objective `−φm + βσ{α[u(q_L) + (φ/γ̄)(m − d_L)] + (1−α)[…]}` | It omits the resale value `(1−σ)βφᵉm` of unmatched buyers' money, so for `σ < 1` it is not (7.21); (7.21) itself is correct. `SignallingEquilibrium.obj721_eq_obj174_add`; counterexamples `SignallingEquilibrium.printed_174_ne`, `SignallingEquilibrium.sqrtLinear_printed_174_ne`. |
| p. 190, appendix, third step | "the seller would be able to increase his expected payoff by lowering `q_L` and `q_H`" | Lowering `q` raises the seller's payoff but strictly lowers the buyer's, so it contradicts nothing; the working deviation cuts the common payment to `c(q)/φ_L`. Corrected: `Screening.pooled_cut_payment`; counterexample `Screening.printed_deviation_fails` (`u = 2√q, c = q, α = 1/2, φ_L = 1, φ_H = 2, m = 2`). |

## Gaps in the proofs and missing hypotheses

| Where | Issue | Lean |
| --- | --- | --- |
| p. 166 | Uniqueness of the root of (7.6) is asserted, not proved. | `Uninformed.foc76_unique` |
| p. 176 | Concavity of (7.27) is asserted; it needs `R` antitone, from `u'/c'` decreasing. | `SignallingEquilibrium.Rfun_antitoneOn`, `SignallingEquilibrium.obj727_strictConcaveOn` |
| p. 177 | The right side of (7.28) "runs from `+∞` to `0`": needs `u'(0) = ∞`; existence of the root uses Darboux's theorem (no continuity of `u'`, `c'` assumed). | `SignallingEquilibrium.tendsto_rhs728`, `SignallingEquilibrium.exists_root728` |
| p. 184 | Friedman-rule pairs `(γ̲, γ̄)` exist only for `γ̄ > αβ`. | `Uninformed.friedman_rule_existsUnique` |
| pp. 179–181 | The "≈" claims are stated as exact bounds, limits, or right derivatives of the function extended at `α = 0` by its limit; none is false. `dq_L/dα` is stated as strict decrease (the derivative needs second derivatives). | `TradeOff.GammaA_bound`, `TradeOff.qL_strictAnti_alpha`, `TradeOff.hasDerivWithinAt_Y_W` |
| p. 190 | "After `φ_H d_H` from (7.50) is substituted into (7.6)": the cross-reference should be the objective `u(q_H) − φ_H d_H` of the `S_H^b` problem. | `Screening.substitute_750` |
| p. 192 | The case-2/3 threshold "exists if `φ_L > (1−α)φ_H`": iff; otherwise `d_L ≤ m` never binds. | `ScreeningReduction.threshold_exists_iff`, `ScreeningReduction.never_case3` |
| pp. 189–193 | Existence of an optimal menu and of solutions of (7.60), concavity and differentiability (at the kink) of `S_H^b` are not proved in the book. | `ScreeningReduction.exists_isOptimal`, `ScreeningEquilibrium.exists_isMaxOn_760`, `ScreeningReduction.SHb_concaveOn`, `ScreeningReduction.hasDerivAt_tS_ratio` |
| pp. 169–173 | The book checks the separating offers only against the deviations it draws; the full PBE check, the lower bound on `U_L^b` when the seller may reject offers he is indifferent about, and uniqueness of the outcome under the criterion are proved. | `SeparatingPBE.separating_isPBE_satisfiesIC`, `NoPooling.ciL_le_UL`, `SeparatingPBE.unique_IC_offers` |
