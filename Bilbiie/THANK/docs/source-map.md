# Source map

Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable New Keynesian Framework*
(forthcoming, MIT Press), manuscript Chapter 4, "Risk and Precautionary Saving: THANK, A
Tractable Heterogeneous-Agent New Keynesian Model" (chapter PDF pp. 1–33). Page numbers are those
of the chapter PDF. The chapter numbers three equations, (1)–(3), and has no propositions or
exercises.

**Notation.** `lam` is the book's `λ` (a reserved token in Lean); `G = Γ^{1/σ}`; `e = s_Y Y`;
`v0` is the book's `v₀`. The book writes `θ` for `σ` on pp. 20–23 (`θ` is never defined); we use
`σ` throughout.

**Expectations.** `E_t` is the `Cochrane.KeynesianStickyPrices.ExpectationSystem` of the Cochrane
`KeynesianStickyPrices` project, as in the Ch 2 and Ch 3 projects: linear, monotone,
constant-preserving operators on random variables `Ω → ℝ` with the law of iterated expectations,
so every process-level result holds under perfect foresight and under uncertainty. Determinacy of
the one-equation model uses `ForwardSolution.scalar_determinate_iff`; the price-level equation is
solved directly (quasi-difference plus `ExpectationSystem.forward_unique`).

**Reused.** From `BLBTANK.Core`: `saverCoef`, `ineqCoef`, `eulerCoef`, `peSlope`, `peShift`,
`totalEffect`, `core_saver_split`, `core_totalEffect_eq_div`. From `BLBRANKCross`: `fg_iterate`,
`fg_response`, `fg_v0`.

## Ingredients (pp. 2–4) — `Markov`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 2 | transition matrix `[[h,1-h],[1-s,s]]` | `mk_vecMul` |
| p. 3 | stationary `λ = (1-s)/(2-s-h)` | `lamStat`, `mk_stationary`, `mk_stationary_unique`, `mk_vecMul` |
| p. 3 | `λ` is a probability | `mk_mem_Icc`, `mk_pos_iff`, `mk_lt_one_iff` |
| pp. 3, 5 | TANK `s = 1` (no switching) | `mk_tank_any` |
| p. 4 | bond flows across islands; rescaling | `mk_balance`, `mk_bond_rescale_S` (corrected), `mk_bond_rescale_H`, `mk_bond_printed_false`, `mk_bond_total` |
| pp. 3–4 | islands narrative, family head pools resources | narrative, not formalised |

## Family head (pp. 4–5) — `FamilyHead`, `Markov`, `Risk`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 4 | Bellman problem with no-borrowing constraints | the one-dimensional choices with the continuation value `W̄` (`fh_kt_saver`, `fh_kt_htm`); the existence of `W` and the envelope condition are not formalised (no dynamic-programming argument in the book) |
| p. 4 | Kuhn–Tucker conditions | `fh_kt` |
| p. 5 | shares: `Θ = (1-λ)⁻¹` | `mk_shares`; the share Euler inequality is not formalised (same pattern as `fh_kt_saver`) |
| p. 5 | S saving KT conditions | `fh_kt_saver` |
| p. 5 | H saving KT conditions (printed `U'(C^S)` in slackness) | `fh_kt_htm` (corrected), `fh_printed_htm_false` |
| p. 5 | `Z^H = 0` equilibria, β shock to H | assumption, not formalised |
| p. 5 | self-insurance Euler equation | `rk_marginal_utility`, `eulerResidual`, `rk_euler_residual_zero` |
| p. 8 | its log-linearisation | `rk_euler_loglin`, `rk_euler_loglin_iff` |

## Inequality and risk (pp. 6–7) — `Risk`, `Markov`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 6 | `Γ = Y^S/Y^H`; `var = s(1-s)(ln Γ)²` (appendix of Bilbiie 2018 not available; derived) | `condVar`, `rk_var_two_point`, `rk_var_log` |
| p. 6 | `-s_Y` is the cyclicality of risk | definition (sign convention), not a claim |
| p. 7 | `d var/dY` decomposition | `rk_hasDerivAt`, `rk_bracket`, `rk_two_log`, `printedDVar`, `rk_printed_ineq_false`, `rk_printed_risk_false` |
| p. 7 | `s > 1/2`, `s_Y > 0`: pure risk countercyclical | `rk_pure_risk_neg` |
| p. 7 | `Γ_Y < 0`: risk more countercyclical | `rk_ineq_neg` (needs `Γ > 1`) |
| p. 7 | no risk at `s = 1`, `s = 0` | `rk_no_risk` |
| p. 7 | `s = 0` gives `λ = 1/2` | `mk_s_zero`, `mk_s_zero_eq_half_iff` (needs `h = 0`) |
| p. 7 | `Γ = 1`: acyclical to first order | `rk_gamma_one`, `rk_no_risk` |
| p. 7 | acyclical inequality "`Γ_Y = 1`" | `rk_acyclical` (`Γ_Y = 0`), `rk_gammaY_one_false` |
| p. 7 | `s_Y = 0`: only the inequality channel | `rk_sY_zero` |

## Aggregate demand (pp. 8–11) — `AggregateEuler`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 8 | `c^H = χy`, `c^S = (1-λχ)/(1-λ)y` | TANK Core (`core_saver_split`), hypotheses of `ae_agg_euler_iff` |
| p. 8 | log-linear self-insurance Euler | `rk_euler_loglin_iff` |
| p. 8 | aggregate Euler equation, `δ` | `delta`, `ae_agg_euler_iff` |
| p. 8 | real-rate coefficient as in TANK | `ae_agg_euler_iff` (uses `eulerCoef`) |
| pp. 8–9 | TANK/RANK have `δ = 1` | `ae_delta_tank`, `ae_delta_eq_one_iff` |
| pp. 8–9 | compounding iff `χ > 1`, discounting iff `χ < 1` | `ae_one_lt_delta_iff`, `ae_delta_lt_one_iff` |
| p. 9 | zero liquidity/profits give `Γ = 1` | model assumption, not formalised |
| p. 9 | oscillating THANK `s = h = 0`, `λ = 1/2` | `mk_oscillating` |
| p. 10 | oscillating Euler, `δ = χ/(2-χ)` | `ae_oscillating_delta`, `ae_oscillating_euler`, `ae_oscillating_printed_false` |
| p. 10 | compounding/discounting without risk | `ae_oscillating_one_lt_iff` |
| p. 10 | PE curve (stated without derivation) | `ae_delta_mul`, `ae_pe_curve`, `ae_pe_equilibrium` |
| p. 10, Table 1 | `Ω_THANK`, `ω_THANK` | `ae_table1_Omega`, `ae_table1_solution`, `ae_table1_omega`, `ae_table1_cross` |
| p. 11 | equal to TANK for `p = 0` | `ae_table1_p_zero` |
| p. 11 | `δ` acts like persistence; THANK > TANK iff `δ > 1` | `ae_table1_Omega_gt_iff`, `ae_table1_omega_gt_iff` |
| p. 11 | amplification in two ways vs RANK | interpretive; covered by TANK `nkc_amplification_iff` and `ae_table1_Omega_gt_iff` |
| p. 11, Table 2 | KMV TANK row | `ae_table2_kmv_tank` |
| p. 11, Table 2 | KMV THANK row | not formalised: needs the shock persistence, not printed |
| p. 11, Table 2 | MNS THANK row | `ae_table2_mns_one`, `ae_table2_mns_twenty` (0.46 vs printed 0.4) |
| p. 11, Table 2 | HANK equilibrium objects (`Ω/Ω*`, `ω`) | quantitative-model outputs, not formalised |

## Cyclical risk (pp. 12–13) — `CyclicalRisk`

The modified Euler equation is stated without derivation (Bilbiie 2024; appendix not
available): `s̃`, `δ̃`, `η` are definitions.

| Source | Claim | Lean |
| --- | --- | --- |
| p. 12 | `1 - s̃`, `δ̃`, `η` | `sTilde`, `deltaTilde`, `eta`, `cr_one_sub_sTilde`, `cr_rpow_neg`, `cr_one_lt_G` |
| p. 12 | `δ̃ = δ + (Γ^{1/σ}-1)(δ-1)s̃` | `cr_deltaTilde_eq` |
| p. 12 | derivation of the cyclical-risk Euler equation | appendix not available, not formalised |
| p. 12 | `δ > 1` ⇒ `δ̃ > δ` | `cr_delta_lt_deltaTilde_iff` |
| pp. 12–13 | `s_Y > 0` ⇔ `η > 0`; `s_Y < 0` ⇔ `η < 0` | `cr_eta_coef_pos`, `cr_eta_eq_mul`, `cr_eta_pos_iff`, `cr_eta_neg_iff` |
| p. 13 | pure risk channel needs `Γ ≠ 1` | `cr_gamma_one` |
| p. 13 | operational at `χ = 1` | `cr_campbell_mankiw` |
| p. 13 | `η` ∝ prudence; kink vs prudence; Acharya–Dogra | interpretive, not formalised |

## Decompositions (pp. 14–16) — `CyclicalRisk`

| Source | Claim | Lean |
| --- | --- | --- |
| eq. (1), p. 14 | wedge decomposition | `eq_4_1` |
| pp. 14–15 | wedges are linear in endogenous variables | interpretive, not formalised |
| eq. (2), p. 15 | γ-form at `Γ = 1` | `eq_4_2`, `cr_eq2_tank` |
| eq. (2), p. 15 | third wedge `(Γ-1)s'(Y)E_t y_{t+1}` | appendix not available (Bilbiie 2024), not formalised |
| p. 16 | `χ = 1`: first two wedges vanish | `cr_ineq_one` |
| p. 16 | empirical evidence | not formalised |

## Master-equation detour (pp. 17–19)

Narrative (mean-field-game analogy), not formalised.

## Three-equation THANK (pp. 19–21) — `Determinacy`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 20 | one-equation THANK | `dt_one_equation` |
| p. 20 | determinacy iff coefficient below one | `dt_determinate_iff` |
| p. 20 | HANK Taylor principle | `dt_hank_taylor_iff` |
| p. 20 | TANK: Taylor principle | `dt_tank` |
| p. 20 | Taylor principle sufficient only if `δ ≤ 1` | `dt_taylor_sufficient_iff` |
| pp. 20–21 | `χ > 1` makes the requirement more stringent | `dt_threshold_gt_one_iff` |
| p. 21 | determinacy under a peg iff `δ + κa < 1` | `dt_peg_iff`, `dt_peg_discounting` |
| p. 21 | contradicts Sargent–Wallace (RANK peg indeterminate) | `dt_peg_rank` |
| p. 20 fn 7 | dynamic NKPC | appendix of Bilbiie 2018 not available, not formalised |
| p. 20 fn 8 | `δ̃ ≡ δ + η` | notation clash, see corrections |
| p. 21, Fig. 1 | determinacy threshold plots | figure, not formalised |

## Catch 22 (pp. 22–25) — `CatchTwentyTwo`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 23 | `c_t = v₀E_t c_{t+1} - a i*_t` | `v0`, `cz_euler` |
| p. 23 | `T`-step iteration | `cz_iterate` |
| p. 23 | `∂c_t/∂(-i*_{t+T}) = a v₀ᵀ` | `cz_response` |
| p. 23 | decreasing in `T` iff `v₀ < 1` | `cz_strictAnti_iff` |
| p. 23 | same as peg determinacy | `cz_v0_peg` |
| p. 23 | "sufficient conditions" `1-s > 0`, `χ < 1 - σκ(1-λ)/(1-s) < 1` | `cz_v0_eq`, `cz_v0_lt_one_iff` (exact iff), `cz_bound_lt_one` |
| pp. 23–24 | catch-22 | `cz_catch22`, `cz_cure_needs_procyclical` |
| p. 24 | procyclical inequality alone not sufficient | `cz_procyclical_not_sufficient` |
| p. 24 fn 9 | `κ ≠ 0` amplifies through inflation | `cz_v0_eq` (the `σκ(1-λ)` term) |
| p. 24 | MNS: `χ = 0`; fn 10 i.i.d. ⇒ `s = 1-λ` | `mk_iid`, `cz_mns` |
| p. 24 | MNS profit redistribution `τ^D > λ` ⇒ `χ < 1` | TANK `core_chi_lt_one_iff` |
| pp. 24–25 | cyclical-risk cure `η < 1 - δ̃ < 0` | `cz_risk_cure_iff`, `cz_risk_cure_needs_procyclical`, `cz_risk_cure_exists` |
| p. 25 | eq. (3) | `eq_4_3` |
| p. 25 | resolution iff `η` in the interval | `cz_eq3_conditions`, `cz_resolved_iff`, `cz_interval_signs`, `cz_interval_nonempty_iff` |
| p. 25 | "master equation representation 2 still holds with `c_t`" | appendix not available, not formalised |
| pp. 26–27, Fig. 2 | data | empirical, not formalised |

## Price-level targeting (pp. 27–28) — `PriceLevel`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 28 | second-order equation in prices | `pl_second_order`, `pl_second_order_div` |
| p. 28 | determinacy (book: `φ_p > 1` with `v₀ ≥ 1`) | `pl_char_values`, `pl_roots`, `pl_unique`, `pl_exists`, `pl_determinate`, `pl_plt_determinate` (every `φ_p > 0`) |
| p. 28 | a peg is indeterminate | `pl_peg_indeterminate` |
| p. 28 | solves the forward-guidance puzzle | `pl_quasi_difference`, `pl_fg_response`, `pl_fg_decay` |
| p. 28 fn 11 | also true for RANK | `pl_rank` with `pl_plt_determinate` |
| p. 28 | bygones are not bygones | interpretive, not formalised |

## Literature, Summary (pp. 28–30)

Narrative, not formalised.

## Beyond the text, deferred

* The derivation of the cyclical-risk Euler equation (`δ̃`, `η`) by log-linearising around
  `Γ > 1` (Bilbiie 2024 appendix).
* The general eq. (2) with the third wedge, and its timing variant.
* The THANK model with a dynamic NKPC (fn 7) and with positive liquidity.
* The family head's dynamic program (existence of `W`, envelope theorem).
