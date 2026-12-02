# Source map

Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable New Keynesian Framework*
(forthcoming, MIT Press), manuscript Chapter 6, "Illiquidity, Unequal Saving, and Physical
Capital Investment: Multiplier-Accelerator Redux" (chapter PDF pp. 1–18; text pp. 2–16). Page
numbers are those of the chapter PDF. The chapter numbers no equations and has no propositions
or exercises.

**Notation.** `lam` is the book's `λ` (a reserved token in Lean), `IY` is `I_Y` with
`C_Y = 1 - I_Y`; `accel IY η` is `a = (1-I_Y)/(1-ηI_Y)`; `ysShare lam IY` is
`Y^S_Y = C_Y + I_Y/(1-λ)`; `multK`, `multY`, `multKY` are the K-, Y- and K&Y-inequality
multipliers; `thetaK` is `Θ` and `multKY` is `Ω` (pp. 9–10); `incCoef`, `consCoef` are the
coefficients of income and consumption inequality on output. The book sets `σ = 1` throughout the
chapter; so do we.

**Expectations.** `E_t` is the `Cochrane.KeynesianStickyPrices.ExpectationSystem` (linear,
monotone, constant-preserving operators on random variables `Ω → ℝ` with the law of iterated
expectations), as in the Ch 2–4 projects, so every process-level result holds under perfect
foresight and under uncertainty.

**Reused.** From `BLBTANK.Core` (Ch 3): `eulerCoef`. From `BLBTHANK` (Ch 4): `delta`,
`ae_delta_mul`, `ae_agg_euler_iff`, `ae_delta_tank`, `ae_one_lt_delta_iff`, `dt_one_equation`,
`dt_determinate_iff`, `dt_hank_taylor_iff`, `lamStat`, `mk_stationary`. From `BLBRANKCross` (Ch 2,
through `BLBTHANK.CatchTwentyTwo`): `fg_iterate`, `fg_response`. The key observation is that the
model with capital is the Ch 3/Ch 4 model with effective cyclicality `χa` in place of `χ`
(`sm_htm_eq`).

## Introduction, A tale of two inequalities (pp. 2–3)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 3 | budget `C^j + S^j = Y^j`; with equalising transfers `C^j + S^j = Y` | identities taken as model setup; the equalising scheme is `qt_perfect_redistribution` |
| pp. 2–3 | narrative (RBC facts, the two channels) | narrative, not formalised |

## A simple heterogeneous-agent model with capital (pp. 4–6) — `SimpleModel`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 4 | saver Euler `c^S = E c^S' - r`, budgets, `c^H = y^H = χy`, `i = ηy`, aggregations | hypotheses of `sm_agg_euler_iff`, `sm_budgets_goods` |
| p. 4 | `Y^H_Y = C_Y`, `Y^S_Y = C_Y + I_Y/(1-λ)` (fn 3, symmetric steady state) | `ysShare`, `sm_ss_shares`, `sm_ysShare_mul` |
| p. 5 | goods-market clearing `y = C_Y c + I_Y i`, `C_Y + I_Y = 1` | `sm_budgets_goods` (implied by the budgets) |
| p. 5 | `χ = 1` ⇒ `y = y^S = y^H` | `sm_equal_incomes` |
| p. 5 | `c^S = (c - λy)/(1-λ)` | inside `sm_agg_euler_iff` (Ch 3 `core_saver_split` via Ch 4 `ae_agg_euler_iff`) |
| p. 5 | `c = (1-ηI_Y)/(1-I_Y) y` | `sm_cons_share`, `sm_output_eq` |
| p. 5 | aggregate Euler `c = E c' - (1-λ)/(1-λa) r` (`χ = 1`) | `sm_agg_euler_K`, `multK` |
| p. 6 | `∂c/∂r` with K inequality | `multK`, `sm_agg_euler_K` |
| p. 6 | amplification iff `η > 1` | `sm_accel_sub_one`, `sm_one_lt_accel_iff`, `sm_one_lt_multK_iff`; positivity needed: `sm_multK_needs_investment_pos`, `sm_multK_needs_denominator` |
| p. 6 | Keynesian-cross / Samuelson multiplier-accelerator reading | `sm_cross_fixed_point`, `sm_cross_series` |
| p. 6 | "well documented business cycle statistics show that the condition will be satisfied" | empirical, not formalised |

## Aggregate demand complementarity (pp. 6–8) — `SimpleModel`, `Complementarity`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 7 | `∂c/∂r` with K&Y inequality `(1-λ)/(1-λχa)` | `multKY`, `sm_htm_eq`, `sm_agg_euler_iff`, `sm_multKY_eq` |
| p. 7 | Y-inequality multiplier `(1-λ)/(1-λχ)` | `multY`, `sm_multY_eq` (Ch 3 `eulerCoef`), `sm_multK_eq` |
| p. 7 | joint > product "if `η > 1` and `χ > 1`" | `cp_book_sufficient`; exact: `cp_gap_eq`, `cp_complementarity_iff`, `cp_complementarity_iff_eta` |
| p. 7 | the product case | `cp_neutral` (equality iff a channel is off); `cp_both_procyclical` (condition not necessary) |
| pp. 7–8 | rounds of the multiplier interact nonlinearly | `sm_cross_series` (round-by-round sum) |

## Simple testable predictions (p. 8) — `Inequality`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 8 | `y^S - y^H = (1-χ)/((1-λ)Y^S_Y) y` | `incCoef`, `iq_income_ineq` |
| p. 8 | `c^S - c^H = (1-χC_Y-ηI_Y)/((1-λ)C_Y) y` | `consCoef`, `iq_cons_ineq` |
| p. 8 | income inequality countercyclical when `χ > 1` | `iq_denom_pos`, `iq_income_counter_iff` (iff) |
| p. 8 | consumption inequality countercyclical iff `C_Y(χ-1) + I_Y(η-1) > 0` | `iq_cons_counter_iff` |
| p. 8 | can be countercyclical when income inequality is not | `iq_cons_counter_acyclical_income` |
| p. 8 | consumption inequality more countercyclical than income inequality "if `η > 1`" | false as printed: `iq_more_counter_printed_false`; exact: `iq_coef_gap`, `iq_more_counter_iff`; corrected (`χ ≥ 1`): `iq_more_counter_of`; sharp: `iq_more_counter_univ_iff` |
| p. 8 | Coibion et al. (2017) evidence | empirical, not formalised |

## Policy implications: determinacy and forward guidance (pp. 9–11) — `ThankCapital`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 9 | self-insurance Euler; aggregate Euler `c = ΘE c' - Ωr` | `thetaK`, `tk_thetaK_eq`, `tk_theta_tank`, `tk_agg_euler_iff` |
| p. 9 | compounding `Θ > 1` iff `χa > 1` ⇒ `η > 1 + (1-χ)(1-I_Y)/I_Y` | `tk_one_lt_theta_iff`, `tk_chi_accel_iff`, `tk_compounding_iff` (iff) |
| p. 9 | good-news mechanism | narrative, not formalised |
| p. 10 | `∂c_t/∂(-r_{t+T}) = ΘᵀΩ` | `tk_fg_iterate`, `tk_fg_response` |
| p. 10 | increasing in the horizon "when `Ω > 1`" | `tk_fg_strictMono_iff` (iff `Θ > 1`); `tk_omega_gt_one_iff`, `tk_omega_iff_theta`, `tk_omega_printed_tank` |
| p. 10 | puzzle persists with acyclical or procyclical income inequality | `tk_compounding_acyclical`, `tk_fg_puzzle_procyclical` |
| p. 10 | `r^n = r + Eπ' = φ_π π`, `π = κc` ⇒ `c = (Θ+κΩ)/(1+φ_π κΩ) E c'` | `tk_one_equation` |
| p. 10 | determinacy iff `φ_π > 1 + (Θ-1)/(κΩ)` | `tk_determinate_iff`, `tk_taylor_iff`, `tk_theta_nonneg`, `tk_taylor_principle_K`, `tk_determinacy_two_branch` |
| p. 11 | more stringent than the Taylor principle when `Θ > 1` | `tk_threshold_gt_one_iff` |

## A tractable HANK with capital (pp. 11–12) — `Quantitative`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 11 | `λ = (1-s)/(2-s-h)` | `qt_htm_share` (Ch 4 `lamStat`, `mk_stationary`) |
| p. 11 | capital accumulation `K' = (1-δ)K + Φ(I/K)K` | model statement; the full model (BKS 2022, App. B) is not available, not formalised |
| p. 12 | bond Euler (self-insurance), Tobin's-Q condition | model statements without derivation or claim; appendix not available, not formalised |
| p. 12 | `C^H = wN + T^H`, `λT^H = τ^D D + τ^K r^K K` (printed without `D`) | `htmIncome`, `saverIncome`, `qt_income_aggregate`; misprint: `qt_printed_budget_false` |
| p. 12 | `τ^D = τ^K = λ` ⇒ incomes equal (`χ = 1`) | `qt_perfect_redistribution`, `qt_perfect_redistribution_iff` (iff) |

## Quantifying the complementarity (pp. 12–15) — `Quantitative`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 13–15, Tables 1–3 (cited as 4–6) | amplification numbers from the quantitative model | numerical solution, not formalised |
| p. 13 | `2.25 > 1.51 × 1.11` | `qt_complementarity_arith` |
| p. 15 | `1.77 > 1.53 × 1.01` | `qt_complementarity_arith` |
| p. 15 | `1.53/0.94` ≈ 63%, `1.11/0.66` ≈ 68% | `qt_ratio_arith` |
| pp. 13–15 | explanations (profits countercyclical, capital income procyclical, sticky wages) | narrative about numerical results, not formalised |

## Notes on the literature, Summary (pp. 15–16)

Narrative, not formalised. The table of contents also promises "measurement and empirical
evidence", which is not in the PDF.

## Beyond the text, deferred

* The full quantitative THANK with illiquid capital of Bilbiie, Känzig and Surico (2022,
  Appendix B): its log-linearisation, the Tobin's-Q dynamics and the numerical tables.
* An endogenous investment rule (the chapter takes `i = ηy` as given).
