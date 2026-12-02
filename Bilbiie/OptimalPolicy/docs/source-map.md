# Source map

Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable New Keynesian Framework*
(forthcoming, MIT Press), manuscript Chapter 8, "Optimal Monetary and Fiscal Policy with
Inequality: Stabilization and Redistribution" (chapter PDF pp. 1–27; text pp. 2–25). Page
numbers are those of the chapter PDF. The chapter numbers two equations, (1) and (2), and has no
propositions or exercises.

**Notation.** `lam` is the book's `λ` (a reserved token in Lean), `ϕ` the inverse Frisch
elasticity, `τD` the profit tax `τ^D`, `infl` inflation `π` (`π` is never used as a binder),
`zt`, `ϕt` the book's `z̃`, `ϕ̃`, `σG` its `σ̃_G`, `GY` its `G_Y`. `chi`, `zeta` (`z`),
`eulerCoef` (`σ(1-λ)/(1-λχ)`) are the Ch 3 core definitions of `BLBTANK`; `delta` is the Ch 4
`δ` of `BLBTHANK`.

**Expectations.** `E_t` is the `Gali.DiscretionCommitment.ExpectationSystem` of Galí's
`DiscretionCommitment` project (linear, monotone, constant-preserving operators on random
variables `Ω → ℝ` with the law of iterated expectations), so every process-level result holds
under perfect foresight and under uncertainty. `toCochrane` repackages it, field for field, as
the Cochrane `KeynesianStickyPrices` system on which the Ch 3 and Ch 4 results are stated, so
those results are applied to the same operator. Shocks are AR(1) (`IsAR1 p`,
`E_t u_{t+1} = p u_t`), "unique" means unique among bounded processes.

**Discretion.** One framework (`DiscretionLQ`) serves every case: the period problem
`min π² + A x² + B (g x + h)²` on the Phillips-curve line, taking expectations as given
(`IneqDiscretionEq`), is reduced by completing the square to Galí's `DiscretionEq` with weight
`A + B g²`, gap `x + s h` and cost-push shock `v − κ s h` (`dlq_iff_gali`), whence existence and
uniqueness (`dlq_iff_msv`) from Galí's `discretionEq_iff_msv`. The exogenous-rate and joint cases
use the same period lemma `dlq_period_iff` (respectively Galí's `period_problem_iff`).

**Loss functions.** The welfare criteria (1) (p. 4), the transfers loss (p. 15) and the
liquidity loss (p. 8) are definitions (`thankLoss`, `transferLoss`, `liqCoef`); their
second-order derivations are in appendices / papers that are not available (Bilbiie 2008, 2024;
Bilbiie–Monacelli–Perotti 2024; Bilbiie–Ragot 2021). The spending loss, `Φ̃` and the `Ψ` of p. 22
are not printed at all (see `GovSpending`).

## The Ramsey problem (pp. 2–4) — `Ramsey`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 2 | First best: lump-sum transfers equalise marginal utilities | narrative; not formalised |
| p. 2 | Primal Ramsey problem, objective `λU(C^H,N^H) + (1-λ)U(C^S,N^S)` | `ssWelfare` (steady state) |
| p. 3 | `Ξ₁`: equal wages | `rm_xi1` |
| p. 3 | `Ξ₂`: hand-to-mouth budget | `rm_xi2` |
| p. 3 | `Ξ₃`: resource constraint | `ResourceSS` |
| p. 3 | `Ξ₄`: nonlinear Phillips curve | `RamseyConstraintsSS` (corrected form); `rm_xi4_sign`, `rm_xi4_sign_counterexample`, `rm_xi4_bracket_false` (corrections 7–8) |
| p. 3 | `C = (1 - ψπ²/2)Y = (1 - ψπ²/2)N` | used in `ResourceSS`, `rm_profits` (hypotheses) |
| p. 3 | `D = (1 - ψπ²/2 - W)(λN^H + (1-λ)N^S)` | `rm_profits`; printed `(1 - λN^S)`: `rm_profits_printed_false` |
| p. 3, fn 4 | Walras' law: savers' budget holds | not formalised (no saver budget in the Ramsey constraints) |
| p. 3 | Euler equation not a constraint; rate residual | `thank_risk_implementation` |
| p. 3, fn 3 | Primal and dual approaches agree | not formalised (dual not stated) |
| p. 3, fn 5 | With liquidity the Euler is a constraint | narrative (Ch 5 model) |
| p. 4 | Ramsey-optimal steady-state inflation is zero | `rm_ss_zero_inflation` (general argument), `rm_ss_example` (instance) |

## The welfare criterion and optimal policy in THANK (pp. 4–6) — `THANKPolicy`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 4, (1) | Loss `π² + α_y y² + α_γ γ²`, `α_y = (σ⁻¹+ϕ)/ψ`, `α_γ = λ(1-λ)σ⁻¹ϕ⁻¹α_y` | `thankLoss`, `alphaY`, `alphaGamma` (definitions; derivation: appendix not available) |
| p. 4 | Subject to `π = βE π' + κy + u` | `IneqDiscretionEq` with `h = 0` |
| p. 4 | Output coefficient as in RANK | `alphaY` (no `λ`, `χ`) |
| p. 5, (2) | `γ = y^S - y^H = (1-χ)/(1-λ) y` | `eq_8_2` (the Ch 3 `eq_3_1`) |
| p. 5 | Divine coincidence: stabilising inflation stabilises output and inequality | `thank_divine_coincidence`, `thank_zero_minimises` |
| p. 5 | A rule mimicking optimal policy wipes out heterogeneity effects | `thank_divine_coincidence` (`γ = 0`) |
| p. 5 | Substituted loss `π² + α_y(1 + λ/(1-λ)σ⁻¹ϕ⁻¹(χ-1)²)y²` | `thank_loss_subst`, `thank_weight_eq` |
| p. 6 | Larger output weight when `χ ≠ 1` | `thank_weight_ge`, `thank_weight_gt_iff` (iff) |
| p. 6 | Discretionary targeting rule `π = -(α_y/κ)(1+…)y` | `thank_targeting_rule` (iff), `thank_disc_solution` |
| p. 6 | Higher inflation, lower output volatility than RANK | `thank_more_inflation_less_output`, `thank_psi_mono` |
| p. 6 | Sign of the cyclicality irrelevant | `thank_weight_symm` |
| p. 6, fn 11 | Positive SS inequality would make the rule asymmetric | narrative (no model); not formalised |
| p. 6 | Commitment amounts to price-level targeting | `thank_commitment_plt` (Galí `Commitment.Det.isOptimal_iff_foc`) |
| p. 6, fn 10 | Risk irrelevant: `s` only in the self-insurance Euler | `thank_risk_implementation` |
| p. 5, fn 7 | Cyclical risk does not matter for implementation | `thank_rate_ar1` (true at the divine-coincidence allocation or `p = 0`; see corrections 14) |
| pp. 4–5, fn 6, 8, 9 | Literature | not formalised |

## The liquidity motive (pp. 6–9) — `Liquidity`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 7 | Money Euler `c^S = sβE c^S' + (1-sβ)E c^H' + σE π'` | stated without derivation (Bilbiie–Ragot model); not formalised |
| p. 7 | `γ^c = -(s-(1-λ))/λ x` | `lq_consumption_inequality` |
| p. 7 | Friedman rule `π = β - 1`, `i = 0` | `lq_friedman_rule` |
| p. 7 | H budget `c^H = Y^H + X + (1-s)/λ M/(1+π)`; drops raise `c^H`, inflation erodes money | `lq_htm_budget` |
| p. 8 | Loss with linear term `-2λc^H(Γ^{1/σ}-1)/ψ c^H` | `liqCoef` (definition; Bilbiie–Ragot appendix not available) |
| p. 8 | Linear term rewards `c^H` | `lq_linear_coef_neg` |
| p. 8 | `Γ = ((1+π)/β - s)/(1-s) = 1 + i/(1-s) ≥ 1` | `lq_gamma_eq`, `lq_gamma_ge_one_iff`, `lq_gamma_eq_one_iff` |
| p. 8 | Motive stronger with higher `Γ`; vanishes at the Friedman rule | `lq_linear_coef_strictAnti`, `lq_linear_coef_eq_zero_iff`, `lq_friedman_rule` |
| p. 8, fn 12 | Positive SS inequality needed for money demand | narrative |
| p. 8 | LQ approach cannot be used; full Ramsey needed | narrative |
| pp. 8–9 | `π* = -0.79%`, welfare gain 0.61%, Friedman `-2%`, `π*` annual `-3.2%` | numerical results of Bilbiie–Ragot: not formalisable; units checked in `lq_units_inconsistent` (correction 12) |
| p. 9 | Tables from Bilbiie–Ragot | "To Be Added": not in the manuscript |

## TANK with transfers (pp. 9–15) — `Transfers`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 10 | Preferences `U(C, N, G)`, elasticities `σ, ϕ, σ_G`; Samuelson rule | definitions in the text; not formalised (no nonlinear model) |
| p. 10 | Budgets, labour supply, saver Euler | log-linear forms used as hypotheses below |
| p. 11 | Rotemberg Phillips curve; resource constraint | log-linear NKPC (`NKPC`), Ramsey module for the nonlinear form |
| p. 11 | `λt^H = -(1-λ)t^S`, `t^H = -f`, `t^S = λ/(1-λ) f` | `tr_tax_split` |
| p. 11, fn 14 | Taxes in units of steady-state output | convention |
| p. 12 | Log-linear H budget, labour supply, wage | `tr_cH` (corrected), `tr_cH_printed_false` |
| p. 12 | `c^H = χc + zf`, `χ = 1+ϕ(1-τ^D/λ)`, `z = (1+(ϕσ)⁻¹)⁻¹` | `tr_cH` (`chi`, `zeta`; `core_zeta_eq` of `BLBTANK` for the printed form) |
| p. 12 | `c^S = (1-λχ)/(1-λ)c - λ/(1-λ)zf` | `tr_cS` |
| p. 12 | `γ = (1-χ)/(1-λ)c - z/(1-λ)f` | `tr_gamma` (printed `c^S - c^S`: `tr_gamma_printed_false`) |
| p. 12 | Decreasing in transfers; in `c` when `χ > 1` | `tr_gamma_mono` (iff) |
| pp. 12–13 | Saver Euler; aggregate Euler with transfers | `tr_agg_euler` (via `core_agg_euler_iff`) |
| p. 13 | Monetary–fiscal AD equivalence `σ(1-λ)(-r) = λz(f - Ef')` | `tr_ad_equivalence` (iff) |
| p. 13 | Wolf (2021) generalisation; liquidity trap | narrative |
| p. 14 | Flexible prices `c* = 0`, `γ* = -z/(1-λ) f` | `tr_flex` |
| p. 14 | Perfect insurance `c** = -z/(χ-1) f`, `γ** = 0` | `tr_perfect_insurance` (iff) |
| p. 14 | `π = βπ' + κc`, `κ = θ(ϕ+σ⁻¹)/ψ` | `NKPC`, `kappaT` |
| p. 14 | `π** = -κ/(1-βp) z/(χ-1) f` | `tr_pi_star_star` (unique bounded) |
| p. 14 | `χ > 1`: transfers bring deflation and recession under perfect insurance | `tr_recession_deflation` |
| p. 15 | Loss `π² + (ϕ+σ⁻¹)/ψ c² + (σz)⁻¹/ψ λ(1-λ)γ²` | `transferLoss` (definition; appendix not available) |
| pp. 4, 15 | The two welfare criteria agree | `tr_alpha_consistent` |
| p. 15, fn 15 | Substituted loss, `(c - c**)²` | `tr_loss_rewrite` (fn 15's `c**` corrected) |

## Optimal monetary policy with exogenous transfers (pp. 15–16) — `ExogTransfers`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 15 | Discretionary LQ problem; Euler residual | `IneqDiscretionEq` (`A = α_y`, `B = α_γ`, `g = (1-χ)/(1-λ)`, `h = -z/(1-λ)f`) |
| p. 16 | `Φ > 0` | `ex_phi_pos` |
| p. 16 | `c = -λ/(1-λ)(χ-1)/(1+σϕ)Φf - θ/(1-βp)Φu` | `ex_solution`, `exCf`, `exCu`, `ex_coeffs` |
| p. 16 | `π = -λ/(1-λ)(χ-1)/(1+σϕ) κΦ/(1-βp) f + (1 + λ(χ-1)²/((1-λ)ϕσ))Φ/(1-βp) u` | `ex_solution`, `exPf`, `exPu` |
| p. 16 | `γ = -z/(1-λ)(1 + κθ/(1-βp))Φf + (χ-1)/(1-λ) θ/(1-βp) Φu` | `ex_gamma`, `exGf`, `exGu` (corrected; `ex_gamma_printed_false`) |
| p. 16 | `χ > 1`: deflation and recession; `χ < 1`: inflation and expansion; no zero inflation | `ex_signs` |
| p. 15–16 | Verification of a two-shock candidate | `ex_two_shock` |

## Optimal fiscal policy with an exogenous rate (pp. 16–17) — `ExogRate`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 17, fn 16 | Aggregate Euler is a constraint | `FiscalDiscretionEq`, `er_gamma_line` |
| p. 17 | The discretionary problem | `er_period_iff`, `er_iff_foc` (FOC `κπ + α_y c - (α_γ/λ)γ = 0`) |
| p. 17 | `c = -σ(1-λ)/(1-p) Ψ i* - (λθϕσ - pσ(1-λ)/(1-p))/(1-βp) Ψ u`, `Ψ` | `er_block_iff`, `erCi`, `erCu`, `psiEr` (existence and uniqueness among MSV solutions) |
| p. 17 | Fiscal reaction function (`p = 0`) | `er_fiscal_reaction` |
| p. 17 | Cost-push shock: tax on the hand-to-mouth, recession | `er_tax_on_htm` (needs `λχ < 1`) |
| p. 17 | `Ψ` | `er_psi_neg_example` (not always positive) |

## Separation principles (pp. 17–19) — `Separation`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 17–18 | Both policies optimal | `JointDiscretionEq`, `sep_period_iff`, `sep_iff_foc` |
| p. 18 | Targeting rule for transfers `c + z/(χ-1) f = 0` | `sep_transfer_rule` |
| p. 18 | Separation / Tinbergen | `sep_iff_foc` (`γ = 0` and the RANK rule) |
| p. 18 | RANK solution `c = -θ/(θκ+1-βp) u`, `π = u/(θκ+1-βp)` | `sep_solution`, `sep_psi_eq` |
| p. 18 | `f = (χ-1)/z θ/(θκ+1-βp) u` | `sep_transfers` |
| p. 18 | `χ > 1`: positive transfer after a cost-push shock | `sep_transfer_sign` |
| p. 18 | Instrument rule `i = Eπ' + σ⁻¹z/(χ-1)(f - Ef') = (p + σ⁻¹θ(1-p))/(θκ+1-βp) u` | `sep_rate` (iff), `sep_rate_ar1` |
| p. 19 | Monetary policy independent of distribution | `sep_rate` (RANK form `Eπ' + σ⁻¹(Ec' - c)`) |

## Government spending (pp. 19–23) — `GovSpending`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 19 | `G = T = λT^H + (1-λ)T^S`, `λT^H = αT` | `gs_tax_printed_false` (printed `T^H`) |
| p. 19 | `t^H = (α/λ)g = g - (1-α/λ)t` | `gs_tax_split` |
| p. 19 | `α < λ`: implicit transfer to H | `gs_gamma` (spending = transfers `(1-α/λ)g̃`) |
| p. 20 | `c* = -z̃g̃`, `z̃`, `g̃`, `ϕ̃` | `gs_flex` |
| p. 20 | `c^H = χc - z̃t^H = χc + z̃(χ-α/λ)g̃` | `gs_cH_ch3`, `gs_cH_printed_false` (middle step corrected) |
| p. 20 | Aggregate Euler with spending | `gs_agg_euler` (via `fm_euler_is`) |
| p. 20 | AD equivalence with spending | `gs_ad_equivalence` (iff) |
| p. 20 | No equivalence if `χ = α/λ` | `gs_no_equivalence` |
| p. 20, fn 17 | Supply effect: `π = βEπ' + κ(c + z̃g̃)` | the gap `x = c + z̃g̃` of `gs_exog_solution` |
| p. 21 | Exogenous spending: `c + z̃g̃`, `π`, `γ` | `gs_exog_solution`, `gs_exog_pi` (π corrected; `gs_exog_pi_printed_false`) |
| p. 21 | `(1-α/λ)(χ-1)` key statistic; negative gap and deflation | `gs_exog_signs` |
| p. 21 | Spending as a "cost-pull" shock | `gs_exog_solution` (shock `h = -z̃/(1-λ)(1-α/λ)g̃`) |
| p. 22 | FOC for endogenous spending | `gs_endog_foc`, `gs_endog_consistent` (printed FOC taken as given: loss not printed) |
| p. 22 | `c** = c* + (1-α/λ)/(1-χ) z̃g̃ = -(χ-α/λ)/(χ-1) z̃g̃` | `gs_c_star_star` |
| p. 22 | Sign of `g̃` set by `(1-α/λ)(χ-1)` | `gs_g_sign` |
| p. 22 | Uniform incidence: `g̃ = 0`, `κπ + (σ⁻¹+ϕ̃)/ψ c = 0` | `gs_uniform_separation` (the `g̃ = 0` part); the RANK rule is `sep_iff_foc`'s with weight `(σ⁻¹+ϕ̃)/ψ` |
| p. 22 | `g̃^opt`, `c`, `γ` with `Ψ > 0` | `gsG`, `gsC`, `gs_endog_consistent` (for every `Ψ`; `Ψ` not printed) |
| pp. 22–23 | Countercyclical spending for `α < λ` and (printed) `χ < 1` | `gs_countercyclical` (with `χ > 1`), `gs_printed_chi_lt_one_false` |
| p. 23 | Regressive taxes: procyclical spending | `gs_regressive_procyclical` |

## Not in the manuscript / beyond the text

| Source | Item | Status |
| --- | --- | --- |
| table of contents | Optimal policy in a liquidity trap: optimal forward-guidance duration | not in the manuscript |
| table of contents | Quantitative easing | not in the manuscript |
| p. 9 | Bilbiie–Ragot tables | "To Be Added": not in the manuscript |
| pp. 4, 8, 15, 21 | Second-order derivations of the losses | appendix not available (losses taken as definitions) |
| p. 21 | Spending loss, `Φ̃` | not printed; taken by analogy with the transfers case (`gs_exog_solution`) |
| p. 22 | `Ψ` with endogenous spending | not printed; a free positive parameter |
| survey item 18 | Second-order welfare approximation in the style of Woodford's `StabilizationWelfare` | beyond the text, deferred |
| pp. 23–25 | Notes on the literature, summary | narrative |
