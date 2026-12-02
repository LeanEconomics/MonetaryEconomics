# Corrections and departures

Bilbiie, *Heterogeneous Agent Macroeconomics*, manuscript Chapter 6. Page numbers are those of
the chapter PDF; items 1 and 2 were checked on the page images (pp. 10, 12), the budget
constraints of item 7 on p. 4, the others on the text layer, which is reliable for words.

## Errors and imprecisions

1. **"Sufficiently procyclical such that `Ω > 1`" (p. 10).** The response to an announced cut,
   `∂c_t/∂(-r_{t+T}) = ΘᵀΩ`, grows with the horizon iff `Θ > 1` (for `Ω > 0`;
   `tk_fg_strictMono_iff`): `Ω` is the impact multiplier, `Θ` the growth factor. Under the
   section's maintained assumptions (`λ > 0`, risk `s < 1`, `1 - λχa > 0`) the two conditions
   are equivalent, both being `χa > 1` (`tk_omega_gt_one_iff`, `tk_one_lt_theta_iff`,
   `tk_omega_iff_theta`), so the printed condition picks out the right parameter region, but it
   is not the reason: without risk (`s = 1`) at `λ = I_Y = 1/2`, `χ = 1`, `η = 5/4` one has
   `Ω = 3/2 > 1` and `Θ = 1`, and the response is constant in `T` (`tk_omega_printed_tank`).

2. **The hand-to-mouth transfer budget (p. 12).** Printed `λT^H_t = τ^D + τ^K r^K_t K_t`; the
   text says the government taxes profit income, so it should read
   `λT^H_t = τ^D D_t + τ^K r^K_t K_t`. With the corrected budget, `τ^D = τ^K = λ` gives every
   household aggregate income `wN + D + r^K K` (`qt_perfect_redistribution`), and it is the only
   scheme that equalises incomes for all `D`, `r^K K` (`qt_perfect_redistribution_iff`). With the
   printed one it does not: at `λ = 1/2`, `wN = 0`, `D = 2`, `r^K K = 0`, hand-to-mouth income is
   `1` and saver income `2` (`qt_printed_budget_false`).

3. **"Consumption inequality is more countercyclical than income inequality if `η > 1`"
   (p. 8).** False as printed. Reading "more countercyclical" as a smaller coefficient on `y_t`
   (`consCoef < incCoef`), the exact condition for `0 ≤ λ < 1`, `0 < I_Y < 1` is
   `λC_Y(χ-1) + (1-λC_Y)(η-1) > 0` (`iq_coef_gap`, `iq_more_counter_iff`). It holds for
   `χ ≥ 1` and `η > 1` (`iq_more_counter_of`, the corrected statement), and "`η > 1` suffices"
   holds for all admissible `λ, I_Y, η` exactly when `χ ≥ 1` (`iq_more_counter_univ_iff`).
   Counterexample: `λ = 3/10`, `I_Y = 1/5`, `η = 11/10`, `χ = 1/2` (`1 - ηI_Y > 0`): the
   consumption coefficient `19/28` exceeds the income coefficient `25/38`
   (`iq_more_counter_printed_false`).

4. **The multiplier of the multiplier (p. 7), stronger than printed.** The book shows the joint
   multiplier exceeds the product of the separate ones "if `η > 1` and `χ > 1`"
   (`cp_book_sufficient`, which needs only `1 - λχa > 0` besides `0 < λ < 1`, `I_Y > 0`,
   `1 - ηI_Y > 0`). The gap is `λ(1-λ)(χ-1)(a-1)/[(1-λχa)(1-λa)(1-λχ)]` (`cp_gap_eq`), so with
   positive denominators the complementarity holds iff `(χ-1)(a-1) > 0`
   (`cp_complementarity_iff`), iff `(χ-1)(η-1) > 0` (`cp_complementarity_iff_eta`): it also holds
   when both are below one (`cp_both_procyclical`: `χ = η = 1/2`), and the joint multiplier is
   exactly the product when `χ = 1` or `η = 1` (`cp_neutral`).

5. **Implicit positivity conditions (pp. 5–7, 9).** "Amplifies … if and only if `η > 1`" (p. 6)
   needs `1 - ηI_Y > 0` and `1 - λa > 0` (both hypotheses of `sm_one_lt_multK_iff`).
   Counterexamples: at `λ = I_Y = 1/2`, `η = 3` gives `1 - ηI_Y < 0` and multiplier `1/3`
   (`sm_multK_needs_investment_pos`); `η = 9/5` gives `1 - λa < 0` and multiplier `-1/3`
   (`sm_multK_needs_denominator`). The THANK results assume `1 - λχa > 0` likewise.

6. **Determinacy (p. 10).** "The coefficient on expected consumption must be less than one" means
   in absolute value: determinacy iff `|Θ + κΩ| < |1 + φ_π κΩ|` (`tk_determinate_iff`). The
   printed threshold `φ_π > 1 + (Θ-1)/(κΩ)` is exact for `φ_π ≥ 0` and `Θ + κΩ ≥ 0`
   (`tk_taylor_iff`; from primitives `tk_taylor_principle_K`, using `Θ ≥ 0`, `tk_theta_nonneg`);
   in general there is a second branch `φ_π < -1 - (Θ+1)/(κΩ)` (`tk_determinacy_two_branch`).

7. **The compounding condition (p. 9)** is printed with `⇒`; it is an equivalence
   (`tk_compounding_iff`), given `s < 1`, `λχa < 1`, `I_Y > 0` and `1 - ηI_Y > 0`.

8. **The consistency of the saver budget (pp. 4–5).** The book derives `c^S` from the aggregation
   of consumption only; the saver budget `C_Y c^S + I_Y/(1-λ) i = Y^S_Y y^S` is consistent with
   it: the budgets and the aggregations imply goods-market clearing (`sm_budgets_goods`).

## Numbering, labels and typos

9. The three tables are labelled Tables 1–3 but cited in the text as Tables 4, 5 and 6
   (pp. 12–14); Table 3 has a stray "1.53‘". The table entries come from the numerical model and
   are not formalised; the text's arithmetic on them is (`qt_complementarity_arith`,
   `qt_ratio_arith`).
10. p. 7: "hand-to-mouth income is more volatile than aggregate income (`χ`)" lacks "`> 1`".
11. Title page: the running title reads "A Tractable New Keynesian Perspective" (other chapters
    "Framework"); "Chapter 62" is "Chapter 6" with footnote marker 2.
12. Typos: "Bsed" → "Based" (fn 1; the author's own typo list), "cleaaring" (p. 5),
    "hand-tom-mouth" (p. 7), "Aggregate consumption and investment and given by" → "are given
    by" (p. 4), "yields and aggregate" → "an aggregate" (p. 9), "alrger" (p. 13), "recive"
    (p. 12), "wit capital" (p. 15), "indivudal" (p. 15), "complementary" for "complementarity"
    (pp. 13, 15).
