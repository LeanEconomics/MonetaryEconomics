# Source map

Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable New Keynesian Framework*
(forthcoming, MIT Press), manuscript Chapter 2, "The Representative-Agent New Keynesian Model: A
Keynesian-Cross Reinterpretation" (chapter PDF pp. 1–16). Page numbers are those of the chapter
PDF. The chapter has no numbered equations, propositions or exercises.

**Expectations.** `E_t` is the `Cochrane.KeynesianStickyPrices.ExpectationSystem` of the Cochrane
`KeynesianStickyPrices` project (the convention of the Galí projects it restates): linear,
monotone, constant-preserving operators on random variables `Ω → ℝ` with the law of iterated
expectations; `perfectForesight` is one instance, finite event trees another. Forward sums are
that project's `forwardSeries`, and uniqueness of bounded solutions is its `forward_unique` /
`eq_forwardSeries`; the peg's indeterminacy uses `ForwardSolution.scalar_determinate_iff`.
**Persistence.** The book's guess `E_t c_{t+1} = p c_t` is derived, not assumed, for AR(1)
forcing processes (`ExpectationSystem.IsAR1 p`, i.e. `E_t u_{t+1} = p u_t`) in
`cf_pe_curve_ar1`; in the static NK-cross algebra it enters as the substitution
`E_t c_{t+1} = p c_t` (`cf_pe_curve`, `kc_fiscal_multiplier`).

## Introduction and RANK (pp. 2–5) — `ConsumptionFunction`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 2 | a rule `i_t = E_t π_{t+1} + r_t` controls the real rate | `cf_real_rate_control` |
| p. 3 | household problem, no-arbitrage pricing `Z_{t+1}/P_t = E_t Q B_{t+1}/P_{t+1}`, shares | taken as the setting of the IBC theorems (flow constraint priced by the SDF) |
| p. 3 | `1/R_t = E_t Q_{t,t+1}` | definition; used in `cf_euler_gross`, `cf_euler_iff_sdf` |
| pp. 3–4 | flow budget + no-arbitrage + limit on wealth ⇒ IBC `∑ E Q C ≤ ∑ E Q Y` | `cf_budget_telescope`, `cf_ibc_le`, `cf_ibc_eq` |
| p. 4 | income `Y = Θ D + (W/P) N` | definition (enters as the income process `y`) |
| p. 4 | FOC `β U_c(C_{t+1})/U_c(C_t) = Q_{t,t+1}` ⇒ Euler `1/R_t = β E_t[U_c'/U_c]` | `cf_euler_gross` |
| p. 4 | log SDF `q_{t,t+i} = -σ⁻¹(c_{t+i} - c_t)` | `cf_sdf_loglin`, `cf_sdf_loglin_dev` (exact under isoelastic `U_c`) |
| p. 5 | Euler `c_t = E_t c_{t+1} - σ r_t` and `c_t = E_t c_{t+1} + σ E_t q_{t,t+1}` | `cf_euler_sdf_form`, `cf_euler_iff_sdf` |
| p. 5 | consumption function `c_t = -σβ ∑ βⁱ E_t r_{t+i} + (1-β) ∑ βⁱ E_t y_{t+i}` (printed `δβ`) | `cf_cons`, `cf_consumption_function`, `cf_adapted_of_euler` |
| p. 5 | log-linear IBC `∑ βⁱ E_t c_{t+i} = ∑ βⁱ E_t y_{t+i}` | appendix not available: taken as the stated equation (hypothesis `hibc` of `cf_consumption_function`) |
| p. 5 | recursive form `c_t = (1-β) y_t - σβ r_t + β E_t c_{t+1}` (printed `δβ`) | `cf_consumption_recursive`, `cf_recursive_unique`, `cf_cons_bounded` |
| p. 5 | MPC out of purely transitory income `= 1-β` | `cf_mpc_transitory` |
| p. 5 | `E_t c_{t+1} = p c_t` and the PE curve `c_t = (1-β)/(1-βp) y_t - σβ/(1-βp) r_t` | `cf_pe_curve`, `cf_pe_curve_ar1` |
| p. 4 fn 3 | "full derivation … in the Appendix" | appendix not available |

## The NK cross (pp. 6–9) — `KeynesianCross`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 6 | `ω = (1-β)/(1-βp)` is the slope of the PE curve (the MPC) | `kc_omega`, `kc_pe`, `kc_pe_eq`, `kc_pe_slope` |
| p. 6 | `Ω_D = dc_t/d(-r_t)` at `y = ȳ` is the shift | `kc_OmegaD`, `kc_pe_shift` |
| p. 6 | `0 < ω < 1` (implicit: an MPC) | `kc_omega_mem` |
| pp. 6–7 | rounds `Ω_D, ωΩ_D, ω²Ω_D, …` sum to `Ω = Ω_D/(1-ω)` | `kc_Omega`, `kc_hasSum_rounds` |
| p. 7 | `Ω` is the total equilibrium effect (with `c = y`) | `kc_equilibrium` |
| p. 7 | closed form `Ω = σ/(1-p)` (not printed; follows from the definitions, and gives p. 9's `Ω = σ`) | `kc_one_sub_omega`, `kc_Omega_eq` |
| p. 7 | `Ω_I = Ω - Ω_D` | `kc_OmegaI`, `kc_OmegaI_eq` (`Ω_I = ωΩ`), `kc_hasSum_indirect` |
| p. 7 | `ω ≡ Ω_I/Ω_D`, "the indirect effect's share in the total effect" | corrected: `kc_omega_eq_share` (`ω = Ω_I/Ω`); printed false: `kc_OmegaI_div_OmegaD`, `kc_printed_share_false`, `kc_printed_share_counterexample` |
| p. 7 | Figure XX / Figure 1 (p. 8): the NK cross diagram | not formalised (figure) |
| pp. 7–9 | i.i.d. case `p = 0`: `ω = 1-β`, `Ω_D = σβ ≈ σ = Ω`, "all shift, no slope" | `kc_iid`, `kc_iid_tendsto` |
| p. 9 | micro evidence on MPC and EIS ("σ close to zero") | not formalised (empirical) |

## Fiscal multipliers (pp. 9–10) — `KeynesianCross`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 9 | PE curve on disposable income `c_t = (1-β)(y_t - t_t) - σβ r_t + β E_t c_{t+1}`, `y = c + g`, `g = t` | hypotheses of `kc_fiscal_equilibrium_iff` |
| p. 10 | the PE curve does not move with `g` | `kc_fiscal_equilibrium_iff` |
| p. 10 | `M = dy/dg = 1` | `kc_fiscal_multiplier`, `kc_fiscal_multiplier_one` |
| p. 10 | with an NKPC the multiplier is smaller than one | stated without a model; proved in a model we specify (static PC, rule `i = φπ`): `kc_fiscal_multiplier_sticky` |
| p. 10 | empirical evidence on consumption multipliers | not formalised (empirical) |

## Forward guidance puzzle (pp. 10–12) — `ForwardGuidance`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 11 | `π_t = κ c_t` in the Euler-IS gives `c_t = v₀ E_t c_{t+1} - σ i_t` | `fg_euler_is`, `fg_adapted` |
| p. 11 | `v₀ ≡ 1 + κσ ≥ 1` | `fg_v0`, `fg_one_le_v0` |
| p. 11 | peg "i.e. a Taylor rule with a unit coefficient on expected inflation" | corrected: `fg_unit_rule_euler`, `fg_unit_rule_response`, `fg_peg_ne_unit_rule` |
| p. 11 | `c_t = v₀ᵀ E_t c_{t+T} - σ ∑_{j<T} v₀ʲ E_t i_{t+j}` | `fg_iterate` |
| p. 11 | a promised cut at `t+T` has effect `σ v₀ᵀ`, larger the further away when `v₀ > 1` | `fg_response`, `fg_effect_strictMono_iff` (iff `κσ > 0`) |
| p. 12 | `κ = 0` ⇒ `v₀ = 1`, the same effect at every horizon | `fg_effect_const` |
| p. 11 (context) | the peg Euler-IS is a scalar forward equation with root `v₀ ≥ 1`, not determinate | `fg_peg_scalarEq_iff`, `fg_peg_not_determinate` (beyond the text) |
| p. 11 fn 5 | the puzzle persists with a forward-looking NKPC | not formalised (stated without a model) |

## Supply shocks (pp. 12–13) — `SupplyShocks`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 12 | `Y = A L` | hypothesis of `ss_fixed_price_eqm` |
| p. 12 fn 6 | log utility ⇒ fixed flexible-price labour `L̄`, `Y* = A L̄` | `ss_flex_labour`, `ss_flex_labour_indep`, `ss_flex_labour_exists` |
| p. 12 | fixed prices and the money rule `Y = M/P` | `ss_fixed_price_eqm` |
| p. 13 | a fall in `A` leaves output unchanged and raises hours (countercyclical hours) | `ss_fixed_price_eqm`, `ss_hours_strictAntiOn` |
| p. 13 | the induced income effect (falling profits) | not formalised (narrative; the labour-supply side of the fixed-price economy is not specified) |
| p. 13 | negative comovement of the gap `Y - Y*` with supply shocks | `ss_gap_strictAnti`, `ss_gap_rises_of_negative_shock`, `ss_log_gap`, `ss_log_gap_hasDerivAt` |
| p. 13 fn 7 | entry and exit overturn the comovement (Bilbiie–Melitz) | not formalised (literature) |

## Not in scope

| Source | Item | Reason |
| --- | --- | --- |
| pp. 13–14 | Notes on the literature, summary | narrative |
| — | liquidity traps, neo-Fisherian effects | not in the manuscript (the Notes defer liquidity traps to a later chapter) |
| — | the Appendix (derivation of the log-linear IBC and consumption function) | appendix not available |
