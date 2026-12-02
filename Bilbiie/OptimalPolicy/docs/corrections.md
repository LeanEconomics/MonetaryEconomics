# Corrections and departures

Bilbiie, *Heterogeneous Agent Macroeconomics*, manuscript Chapter 8. Page numbers are those of
the chapter PDF. Items 1–3, 5–11 and 13 were checked on the page images (pp. 3, 12, 16, 17, 19,
20, 21, 22); the others on the text layer, which is reliable for words.

## Errors

1. **Profits (p. 3).** Printed: `D_t = (1 - ψπ²/2 - W_t)(λN^H_t + (1 - λN^S_t))`. With linear
   technology and labour-market clearing the hours term is `λN^H + (1-λ)N^S`
   (`rm_profits`); the printed expression differs (`rm_profits_printed_false`).

2. **`Ξ₄`, the bracket (p. 3).** Printed: `((ε-1)/ψ)[ε/(ε-1) · U_N(N^H)/(U_C(C^H) + 1 + τ^S)]`.
   The term `U_N/(U_C + 1 + τ^S)` changes when utility is rescaled at an unchanged real wage
   (`rm_xi4_bracket_false`), so it cannot be a marginal-cost term; the bracket closes after
   `U_N/U_C`: `((ε-1)/ψ)(ε/(ε-1) · U_N/U_C + 1 + τ^S)`. The line also has a double "=".

3. **`Ξ₄`, the sign (p. 3; moderate confidence about the intended form).** With the bracket fixed
   and `W = -U_N/U_C` (the convention of `Ξ₁` and `Ξ₂`, with `U_N < 0`), the marginal-cost term
   equals `-(ε/ψ)(W - (1+τ^S)(ε-1)/ε)`: the negative of the Rotemberg Phillips curve of p. 11,
   `+(θ/ψ)(W - (1+τ^S)(θ-1)/θ)` (`rm_xi4_sign`). The two agree only at the steady-state wage;
   e.g. at `ε = 2`, `ψ = 1`, `τ^S = 0`, `W = 1` they are `-1` and `1`
   (`rm_xi4_sign_counterexample`). `RamseyConstraintsSS` uses the p. 11 form.

4. **The hand-to-mouth budget misses the labour term (p. 12).** Printed:
   `c^H = (1 - τ^D/λ)w - t^H`. The correct log-linear budget is
   `c^H = (1 - τ^D/λ)w + n^H - t^H`; with it the printed `χ = 1 + ϕ(1-τ^D/λ)` and
   `z = (1+(ϕσ)⁻¹)⁻¹` follow (`tr_cH`). Without it they do not: at `ϕ = σ = 1`, `τ^D = 0`,
   `λ = 1/2`, `c = 0`, `f = 1` the printed equations force `c^H = 1`, the printed result gives
   `1/2` (`tr_cH_printed_false`).

5. **`γ ≡ c^S - c^S` (p. 12)** should read `c^S - c^H` (`tr_gamma`; the printed definition is
   identically zero, `tr_gamma_printed_false`).

6. **Inequality under optimal policy with exogenous transfers (p. 16).** Printed:
   `γ = -z/(1-λ)(1 + κφ/(1-βp))Φ f + (χ-1)/(1-λ) θ/(1-βp) Φ_t u`. Correct:
   `γ = -z/(1-λ)(1 + κθ/(1-βp))Φ f + (χ-1)/(1-λ) θ/(1-βp) Φ u` (`ex_gamma`). With `κϕ` the
   coefficient is wrong whenever `θ ≠ ϕ` (`ex_gamma_printed_false`); `Φ` is a constant, not
   `Φ_t`. The other four printed coefficients (`c_f`, `c_u`, `π_f`, `π_u`) are correct
   (`ex_coeffs`, `ex_solution`).

7. **Footnote 15 (p. 16).** Printed `c**_t = -z/(χ-1)`; it is `c**_t = -z/(χ-1) f_t`
   (`tr_perfect_insurance`, `tr_loss_rewrite`).

8. **The balanced budget with spending (p. 19).** Printed `G_t = T_t = λT^H_t + (1-λ)T^H_t`; the
   second `T^H` is `T^S`. As printed, together with `λT^H = αT` and `T ≠ 0`, it forces `α = λ`
   (`gs_tax_printed_false`).

9. **Hand-to-mouth consumption with spending (p. 20).** Printed:
   `c^H = χc - z̃t^H = χc + z̃(χ - α/λ)g̃`. With `t^H = (α/λ)g̃` the middle expression differs from
   the right-hand one by `χz̃g̃`, the effect of spending on the wage; the middle step should read
   `χc + χz̃g̃ - z̃t^H` (`gs_cH_printed_false`; the Ch 3 derivation gives the right-hand form,
   `gs_cH_ch3`).

10. **Inflation with exogenous spending (p. 21; not in the survey).** Printed:
    `π_t = κΦ̃/(1 - 0βp) (c_t + z̃g̃_t)`. Besides the stray `0`, the factor `Φ̃` is wrong: with no
    cost-push shock the Phillips curve gives `π = κ/(1-βp)(c + z̃g̃)` (`gs_exog_pi`); since
    `0 < Φ̃ < 1` when `κθ > 0`, the printed expression is wrong whenever the gap is nonzero
    (`gs_exog_pi_printed_false`). The printed `c + z̃g̃` and `γ` are right (`gs_exog_pi`).

11. **The cyclicality condition for countercyclical spending (pp. 22–23).** Printed: "In the
    case with progressive taxation (`α < λ`) and countercyclical income inequality (`χ < 1`),
    optimal government spending is countercyclical"; the next sentence says "As `χ > 1`".
    Countercyclical inequality is `χ > 1`, and with `α < λ`, `χ > 1` spending rises and
    consumption falls after a positive cost-push shock (`gs_countercyclical`). With `χ < 1` the
    claim is false: at `λ = 1/2`, `α = 1/4`, `χ = 3/4`, `z̃ = 1/2`, `σ = σ̃_G = Ψ = u = 1` both
    consumption and spending fall (`gs_printed_chi_lt_one_false`).

12. **Units of the Bilbiie–Ragot numbers (pp. 8–9; moderate confidence).** The text gives the
    optimal inflation rate as `-0.79%`, "the long-run annual inflation implied by `π*` (`-3.2%`)",
    and the Friedman rule as `-2%`, with `Friedman Rule ≤ π* ≤ 0`. Read as quarterly, `-0.79%`
    annualises to `-3.16%` (≈ `-3.2%`, also compounded) — below `-2%`, contradicting the
    ordering; read as annual it is not `-3.2%` (`lq_units_inconsistent`). The Friedman rule is
    presumably `-0.5%` quarterly (`β ≈ 0.995`), or `π*` annual is `-3.2%` with a different
    Friedman rule; the source tables are "To Be Added".

## Imprecisions and strengthenings

13. **The fiscal reaction to a cost-push shock (p. 17).** "The fiscal policymaker optimally
    responds by introducing a tax on hand-to-mouth households": the response of `zf` to `u` is
    `-θϕσ(1-λχ)/D`, negative iff `λχ < 1` (`er_tax_on_htm`); the book leaves the condition
    implicit. `Ψ` itself (p. 17) need not be positive for `p > 0` (`er_psi_neg_example`); the
    book does not claim it is, but sign statements need it.

14. **Risk and implementation (fn 7, fn 10).** Risk is irrelevant for the optimal allocation:
    for every `s` the allocation is implemented by a rate read off the THANK aggregate Euler
    equation (`thank_risk_implementation`). For the instrument itself, the implementing real rate
    is `(δp - 1)/(σ(1-λ)/(1-λχ)) · a u` (`thank_rate_ar1`): independent of `s` at the
    divine-coincidence allocation (`a = 0`) or with i.i.d. shocks (`p = 0`), but dependent on
    `s` through `δ` with persistent cost-push shocks. Footnote 7's "the cyclicality of risk does
    not matter for implementation either" holds in the first two cases.

15. **Strengthenings.** The THANK output weight exceeds the RANK weight iff `χ ≠ 1`
    (`thank_weight_gt_iff`); the targeting rules are necessary and sufficient
    (`dlq_period_iff`, `thank_targeting_rule`, `er_period_iff`, `sep_period_iff`); the
    AD equivalences are iff statements (`tr_ad_equivalence`, `gs_ad_equivalence`); inequality
    falls with consumption iff `χ > 1` (`tr_gamma_mono`); `Γ ≥ 1` iff `i ≥ 0`
    (`lq_gamma_ge_one_iff`); the separation instrument rule holds iff the Euler equation does
    (`sep_rate`); the discretionary equilibria are unique among bounded processes
    (`dlq_iff_msv`, `thank_disc_solution`, `ex_solution`, `sep_solution`, `gs_exog_solution`).

## Departures

16. **Loss functions as definitions.** The welfare criteria (1) (p. 4), the transfers loss
    (p. 15) and the liquidity loss (p. 8) are taken as definitions (`thankLoss`,
    `transferLoss`, `liqCoef`): their second-order derivations are in appendices / papers not
    available. Their mutual consistency is proved (`tr_alpha_consistent`).

17. **Ramsey steady state.** "It is simple to show that the Ramsey-optimal steady-state
    inflation rate is zero" (p. 4) is proved in the form: if an allocation satisfying the
    Ramsey constraints maximises steady-state welfare over the larger set allowed by the
    resource constraint alone (as with the efficient subsidy), every Ramsey steady state with
    positive employment has zero inflation (`rm_ss_zero_inflation`), with an instance
    (`U = C - N²/2`, `1 + τ^S = θ/(θ-1)`, `rm_ss_example`). A proof for every utility function
    would need the existence of the first best, which the chapter does not state.

18. **Spending loss, `Φ̃` and `Ψ` (pp. 21–22) are not printed.** For exogenous spending the loss
    is taken to be the transfers loss at `ϕ̃`, `z̃` with the welfare-relevant gap `x = c + z̃g̃` of
    fn 17; this reproduces the printed `c + z̃g̃` and `γ` exactly (`gs_exog_solution`,
    `gs_exog_pi`). For endogenous spending the printed first-order condition is taken as given
    and the printed solution is checked against it for every `Ψ` (`gs_endog_consistent`).

19. **Exogenous rate (pp. 16–17).** Uniqueness is proved among minimal-state-variable solutions
    (coefficients of `i*` and `u`, `er_block_iff`), not among all bounded processes (a
    two-dimensional problem the book does not address); the period problem and its first-order
    condition are proved at the process level (`er_iff_foc`).

20. **Commitment (p. 6)** uses Galí's deterministic commitment problem at the THANK weight
    (`thank_commitment_plt`).

## Typos (not formalised)

"Bsed" (fn 1, the author's typo list), "subject the the", "rte", "Here,,", "a sthe",
"corrolary", "equilibirum", "obtins", "environement", "temrinology", "concidence", "doe snot",
"log-run", "ass of their income", "aggreagte", "he New Keynesian cross", "han-to-mouth", "lads",
"riuse", "can be use", "comapred", "in -0.79%" (is), "1 - 0βp" (p. 21); `Ψ` denotes different
objects on p. 17 and p. 22.
