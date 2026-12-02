# Source map

Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable New Keynesian Framework*
(forthcoming, MIT Press), manuscript Chapter 5, "Introducing Liquidity – Analytics of
Precautionary Savings and iMPCs" (chapter PDF pp. 1–16; text pp. 2–14). Page numbers are those
of the chapter PDF. The chapter numbers equations (1)–(6) and has one unnumbered proposition
("Proposition :", p. 10), no exercises and no appendix.

**Notation.** `lam` is the book's `λ` (a reserved token in Lean); `xb`, `xbBig` are the roots
`x_b` and `(βx_b)⁻¹`; `theta` is `Θ`; `g = (1-λχ)/s`, `a = βx`, `q = βx²`; `v0` is the Ch 4 `v₀`.

**Expectations.** `E_t` is the `Cochrane.KeynesianStickyPrices.ExpectationSystem` of the Cochrane
`KeynesianStickyPrices` project, as in the Ch 2–4 projects (linear, monotone, constant-preserving
operators with the law of iterated expectations), so eqs. (3)–(5) and the debt-rule results hold
under perfect foresight and under uncertainty. The forward part of (4) is
`ForwardSolution.scalarSol` (unique by `ForwardSolution.scalar_existsUnique`). The iMPCs (the
oscillating consumption function and (6)) are partial derivatives of linear maps with all other
variables fixed; they are formalised as perfect-foresight responses to a unit income impulse
(sequences `ℤ → ℝ` or `ℕ → ℝ`).

**Reused.** From `BLBTHANK`: `lamStat`, `mk_balance` (bond flows), `delta`, `ae_delta_mul`,
`v0`, `pl_roots`, `pl_determinate`; for the oscillating case `mk_oscillating`,
`mk_s_zero_eq_half_iff`. From `BLBTANK`: `eulerCoef`. From Cochrane `KeynesianStickyPrices`:
`ExpectationSystem`, `BoundedProc`, `ForwardSolution.ScalarEq`, `scalarSol`, `scalarSol_apply`,
`scalar_existsUnique`. Lag-operator lemmas are proved locally (`dd_quasi`, `im_unique`).

## THANK with bonds (pp. 2–3) — `BondDemand`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 2 | government budget `B_{t+1} = R_tB_t - T_t` | steady state `T = (R-1)B` in `bd_ss_budgets`; log-linear `τ_t = β⁻¹b_t - b_{t+1}` in `dr_agg_euler` |
| p. 2 | household budgets with `Z^i_{t+1}` and `R_tB^i_t` | hypotheses of `bd_budgets` |
| p. 2 | bond-market clearing; `Z^H = 0` gives `B = (1-λ)Z^S` | hypotheses of `bd_bond_flows` |
| p. 3 | Ch 4 bond flows (printed `B^S = sZ^S + (1-s)λZ^H`; the `λ` is the Ch 4 error, harmless at `Z^H = 0`) | corrected flows as hypotheses of `bd_bond_flows` (Ch 4 `mk_bond_rescale_S`) |
| p. 3 | `B^S = s/(1-λ)B`, `B^H = (1-h)/(1-λ)B = (1-s)/λ B` | `bd_bond_flows` |
| p. 3 | `C^H = Ŷ^H + (1-s)/λ RB`, `C^S + B'/(1-λ) = Ŷ^S + s/(1-λ)RB` | `bd_budgets` |
| p. 3 | self-insurance Euler equation | taken as stated (derived in Ch 4, `BLBTHANK.FamilyHead`); used in `bd_euler_log`, `dd_euler_subst` |

## Demand for liquidity (pp. 4–6) — `BondDemand`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 4 | steady-state budgets with `T = (R-1)B` | `bdCoef`, `bd_ss_budgets`, `bd_resource` |
| p. 4 | Euler equation with `σ = 1`, first display | `bd_euler_log`, `bd_euler_subst` |
| p. 4 | goods-market clearing `Y = (1-λ)Y^S + λY^H` | hypothesis of `bd_euler_middle`; `bd_resource` |
| p. 4 | middle display (printed with `Y^S`) | `bd_euler_middle` (corrected), `bd_euler_middle_printed_ne` |
| p. 4 | `1 = βR[1 + (1-s)/(1-λ)(Y/C^H - 1)]` | `bd_euler_rearranged` |
| p. 5 | `Y^H/Y = 1/(λ + (1-λ)Γ) = 1/(1 + (1-λ)(Γ-1))` | `yHShare`, `bd_yH_share` |
| p. 5 | closed-form bond demand `B(R)` | `bdInvCH`, `bondDemand`, `bd_closed_form` |
| p. 5 | "increasing convex function in the real interest rate" | `bd_inv_eq`, `bd_invCH_strictMonoOn`, `bd_convexOn_inv_affine`, `bd_strictMonoOn`, `bd_convexOn` (on intervals of nonnegative demand, `1-s ≤ λ < s`) |
| p. 5 | Figure 1 | figure not formalised; its parameters satisfy the hypotheses on `[β⁻¹, 1.04]`: `bd_fig1_instance` |
| p. 5 | comparison with Aiyagari, Huggett, KMV, BLPT | narrative, not formalised |
| p. 6 | `B → B̄` as `R → β⁻¹` | `bondBar`, `bd_bar_eq`, `bd_tendsto` |
| p. 6 | `B̄ > 0` only with inequality `Γ > 1` | `bd_bar_zero`, `bd_bar_pos_iff_gamma` |
| p. 6 | eq. (1): positive demand iff `(1-s)/λ > 1-β` | `bd_denom_pos_iff`, `eq_5_1` (with `Γ > 1`) |
| p. 6 | `∑ βʲ(1-s) = (1-s)/(1-β) > λ` | `bd_series`, `bd_cond1_iff_series` |
| p. 6 | (1) is also needed for iMPCs and determinacy | `dd_xb_stable_iff`, `dr_saddle_iff` |

## iMPCs (pp. 7–8) — `DebtDynamics`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 7 | definition `M_{t,t+k} = ∂c_t/∂ŷ_{t+k}` | responses to a unit impulse (`os_impc`, `eq_5_6`) |
| p. 7 | Auclert et al. evidence, critique of TANK | narrative, not formalised |
| p. 7 | log-linear budgets around zero liquidity, `R = β⁻¹` | stated as hypotheses (`eq_5_2`, `dd_euler_subst`); the linearisation itself is not formalised |
| p. 8 | Euler equation with the budgets substituted | `dd_euler_subst` |

## Oscillating THANK (pp. 8–9, 12) — `Oscillating`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 8 | `s = 0` implies `λ = 1/2` | needs `h = 0`: Ch 4 `mk_s_zero_eq_half_iff`, `mk_oscillating` |
| p. 8 | `ŷ^S_t - 2b_{t+1} = E_tŷ^H_{t+1} + 2β⁻¹b_{t+1} - σ(i_t - E_tπ_{t+1})` | `os_euler` |
| p. 8 | liquidity demand `b_{t+1}` | `os_liquidity_demand` (corrected), `os_printed_false` |
| p. 8 | `ŷ^H = χŷ`, `ŷ^S = (1-λχ)/(1-λ)ŷ = (2-χ)ŷ` | `os_income_split` |
| p. 9 | eq. (2) `c_t = ŷ_t + β⁻¹b_t - b_{t+1}` | `eq_5_2` |
| p. 9 | three-term consumption function | `oscImpact`, `oscLag`, `oscLead`, `os_consumption_fn` |
| p. 9 | iMPC table, zero for `j ∉ {-1, 0, 1}` | `os_impc` |
| p. 9 | role of `χ` (news vs past and present income) | `os_chi_mono` |
| p. 9 | calibration `β = 0.95`, `χ = 1.47`, iMPCs 0.55 and 0.15 | `os_impact_le`, `os_calib_values`, `os_calib_impossible`, `os_calib_pair_impossible` (impossible) |
| p. 12 | sum of oscillating iMPCs `1 + (1-χ)(1-β)/(1+β)`; `> 1` iff `χ < 1` | `os_impc_sum`, `os_impc_sum_gt_one_iff` |
| p. 12 | link to the Auclert et al. determinacy result and the HANK Taylor principle | narrative, not formalised |

## The general THANK (pp. 9–12) — `DebtDynamics`, `IMPC`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 10 | eq. (3) and `Θ` | `theta`, `eq_5_3` (with the real-rate term), `dd_theta_alt` |
| p. 10 | partial derivatives `dŷ^H = χdŷ`, `dŷ^S = (1-λχ)/(1-λ)dŷ`; forcing | `dd_forcing` |
| p. 10, fn 3 | reduced form with `χ^tax` | narrative (the iMPCs hold taxes fixed), not formalised |
| p. 10 | roots `x_b`, `(βx_b)⁻¹` | `xb`, `xbBig`, `dd_disc_nonneg`, `dd_xb_roots`, `dd_xb_root`, `dd_xb_pos`, `dd_xbBig_eq` |
| p. 10 | `0 < x_b < 1` whenever `β > 1 - (1-s)/λ` | `dd_xb_stable_iff` (an iff), `dd_theta_sub`, `dd_xbBig_gt_one`, `dd_beta_xb_lt_one` |
| p. 10 | eq. (4), the backward–forward solution | `ddPath`, `dd_quasi`, `dd_unique`, `dd_exists`, `eq_5_4` |
| p. 10 | eq. (5), the consumption function | `eq_5_5` |
| pp. 10–11 | Proposition (unnumbered), part (i): eq. (6) | `impc`, `imW`, `imPath`, `im_w_rec`, `im_w_bounded`, `im_unique`, `im_b_before`, `im_b_after`, `eq_5_6`, `im_exists`, `eq_5_6_thank` |
| p. 11 | part (ii): increasing in `χ` for `t < T` | `dd_v_pos`, `im_chi_before` |
| p. 11 | part (ii): decreasing in `χ` for `t ≥ T > 0`, "keeping fixed `dc_0/dŷ_0`" | `im_chi_after` (`t > T`, no compensation needed); `t = T`: the compensating parameter is not specified, so not formalised; counterexample without compensation `im_chi_at_false`, `im_example_xb` |
| p. 11 | `χ = 1`, shock at `0` | `im_chi_one`, `im_chi_one_printed_ne`, `im_chi_one_printed_example` (printed `t = 0` value wrong) |
| p. 11 | Figure 2, calibration `λ = 0.33`, `s = 0.82`, `χ = 1.4`, Fagereng et al. data | numerical and data, not formalised |
| p. 12 | TANK iMPCs | `im_tank` |

## Debt quantity rule (pp. 13–14) — `DebtRule`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 13 | fixed nominal debt `b^N_{T+1} ≡ b_{T+1} = 0`; real debt falls when prices rise | read as `b_{t+1} = -νp_t`, `ν > 0` (hypothesis of `dr_price_eq`) |
| p. 13 | Ricardian taxes from the government budget | `τ_t = β⁻¹b_t - b_{t+1}`, uniform lump sum (hypothesis of `dr_agg_euler`) |
| p. 13 | aggregate Euler equation with debt | `drK1`, `drK2`, `drK3`, `dr_agg_euler` (derived), `dr_printed_rescaled`, `dr_printed_ne` |
| p. 13 | static Phillips curve; second-order equation for the price level | `dr_price_eq`, `dr_price_eq_div` |
| p. 14 | determinacy iff (1) | `dr_coef_sum`, `dr_char_one`, `dr_saddle_iff`, `dr_determinate` (derived; the book gives no derivation), `dr_indeterminate`, `dr_nu_zero` |
| p. 14 | "always achieves determinacy, even with countercyclical inequality" | `dr_instance` (with `dr_determinate`) |

## Not formalised

| Source | Item | Reason |
| --- | --- | --- |
| pp. 14–15 | Notes on the literature, Summary | narrative |
| pp. 14–15 | Hagedorn (2021): determinacy with a peg and nominal bonds in general incomplete-markets models | beyond the text, deferred |
| ToC | "a role for fiscal multipliers" (and "measurement and empirical evidence") | not in the manuscript |
| pp. 5, 12 | Figures 1 and 2 | figures |
