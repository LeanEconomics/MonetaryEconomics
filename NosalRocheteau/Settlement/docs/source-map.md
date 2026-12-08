# Source map: Nosal and Rocheteau (2011), Chapter 9, Money, Negotiable Debt, and Settlement

Every numbered equation and precise claim of Chapter 9 (pp. 229–250, with the appendix), with the
Lean statement. Book pages; Lean names relative to the namespace `NosalRocheteau.Settlement`.
Preferences come from the Chapter 1 core; buyers live one period and spend all their money, so the
Chapter 4 money-demand recursion is not used. The equilibria are stated for an abstract marginal
rate `R` and cost `c` and applied with `R = u'/c'`. Departures from the printed text are in
[corrections.md](corrections.md).

## §9.1–9.2 Frictionless settlement, (9.1)–(9.12), and appendix (9.31)–(9.38), pp. 229–237, 248–249 (Frictionless)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 234 | the marginal rate `u'/c'` and its comparison with `1` | `Frictionless.mrs`, `Frictionless.isMaxOn_iff_hasDerivAt_zero`, `Frictionless.deriv_u_lt_deriv_c`, `Frictionless.deriv_c_lt_deriv_u`, `Frictionless.mrs_eq_one_iff`, `Frictionless.mrs_lt_one_iff`, `Frictionless.one_lt_mrs_iff` |
| p. 234, eq. (9.1) | participation, sellers value money at `max(φ1, φ2) = φ2` | `Frictionless.seller_choice_iff`, `Frictionless.phi1_le_phi2_of_choice`, `Frictionless.eq_91_iff` |
| p. 234, eqs. (9.2)–(9.3) | the early buyer's offer `q^m = c⁻¹(φ2 m)`, unique | `Frictionless.early_offer_isMaxOn`, `Frictionless.early_offer_unique` |
| p. 234, eqs. (9.4)–(9.5) | the CM1 problem; FOC `u'/c' = φ1/φ2`; `q^m = q*` iff `φ1 = φ2`, else `q^m > q*` | `Frictionless.cm1_isMaxOn_iff`, `Frictionless.qm_eq_qstar_iff`, `Frictionless.qstar_lt_qm` |
| pp. 234–235, eqs. (9.6)–(9.7) | `m = c(q^m)/φ2`; `c(q^m) = 2Mφ2` | `Frictionless.eq_96`, `Frictionless.eq_97` |
| p. 235, eqs. (9.8)–(9.11) | the late buyer: FOC, `b = c(q^b)/φ1`, `q^b ≤ q*` | `Frictionless.late_constraint_iff`, `Frictionless.late_isMaxOn_iff`, `Frictionless.qb_eq_qstar_iff`, `Frictionless.qb_lt_qstar` |
| pp. 235–236, eq. (9.12) | CM2 clearing | `Frictionless.eq_912_of_choice` |
| p. 236 | equilibrium; the efficient allocation is one; `φ1 = φ2` ⇒ efficient | `Frictionless.FrictionlessEqm`, `Frictionless.FrictionlessUnique`, `Frictionless.eqm_congr`, `Frictionless.FrictionlessEqm.phi1_le_phi2`, `Frictionless.efficient_isEqm`, `Frictionless.eqm_of_phi_eq`, `Frictionless.eqm_unique_of`, `Frictionless.eqm_iff_of_unique` |
| pp. 248–249, eqs. (9.31)–(9.38) | `u = 2√q, c = q`: the closed form and uniqueness (`b = 2M`, `φ = 1/2M`, `q = 1`) | `Frictionless.sqrtLinear_mrs`, `Frictionless.sqrtLinear_eqm_iff`, `Frictionless.sqrt_eq_931_934`, `Frictionless.sqrt_eq_935_936`, `Frictionless.rpow_div_three_pow_three`, `Frictionless.sqrt_closed_form_iff`, `Frictionless.sqrt_eq_937_cube`, `Frictionless.sqrt_eq_937`, `Frictionless.sqrt_frictionlessUnique`, `Frictionless.sqrtLinear_frictionlessUnique`, `Frictionless.sqrtLinear_eqm_iff_efficient` |
| p. 236 | "for some specifications" the equilibrium is unique: for `c = q`, `u' = q^(−η)`, `η ≠ 2`; at `η = 2` a continuum | `Frictionless.crra_frictionlessUnique`, `Frictionless.powerPrefs_mrs`, `Frictionless.powerPrefs_c`, `Frictionless.powerPrefs_frictionlessUnique`, `Frictionless.powerPrefs_eqm_iff`, `Frictionless.crra_two_eqm`, `Frictionless.crra_two_not_unique`, `Frictionless.crra_two_eqm_infinite` |

## §9.3 Settlement frictions, (9.13)–(9.20), pp. 237–242 (Frictions)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 238, eq. (9.15), Table 9.1 | `ϖ` is the expectation over Table 9.1; `ϖ < 1/ρ` for `ρ < 1`; `ϖ = 1` iff `ρ = 1` or `ρ = (1−δ)α/(δ(1−α))` | `Frictions.varpi`, `Frictions.table91`, `Frictions.prob91`, `Frictions.prob91_sum`, `Frictions.varpi_eq_expectation`, `Frictions.varpi_one`, `Frictions.mul_varpi`, `Frictions.varpi_pos`, `Frictions.mul_varpi_sub_one`, `Frictions.varpi_lt_inv`, `Frictions.rhoAut`, `Frictions.varpi_eq_one_iff`, `Frictions.varpi_rhoAut` |
| pp. 238–239, eqs. (9.13)–(9.17) | the late buyer with creditor valuation `ϖφ1` | `Frictions.eq_916_of_problem`, `Frictions.eq_917_iff`, `Frictions.qb_eq_qstar_iff_frictions` |
| p. 239, eqs. (9.18)–(9.20) | CM2 and resale clearing; `ρ ≤ 1` (`ρ > 1` gives a negative payoff); `φ2 ≥ φ1/ρ` | `Frictions.resale_payoff_neg`, `Frictions.rho920`, `Frictions.rho920_le_one`, `Frictions.rho920_lt_one_iff`, `Frictions.rho920_pos`, `Frictions.eq_920_iff_clearing`, `Frictions.eq_919_of_choice`, `Frictions.FrictionsEqm`, `Frictions.frictionsEqm_congr`, `Frictions.FrictionsEqm.delta_nonneg`, `Frictions.FrictionsEqm.phi1_div_le`, `Frictions.FrictionsEqm.varpi_pos`, `Frictions.FrictionsEqm.b_pos`, `Frictions.FrictionsEqm.rho_le_one` |
| p. 240 | `ρ = 1` ⇒ the frictionless allocation, `Δ = 0`, which needs `α ≥ δ`; `α ≥ δ` ⇒ `ρ = 1` and the efficient equilibrium | `Frictions.frictionless_of_rho_eq_one`, `Frictions.delta_eq_zero_of_rho_eq_one`, `Frictions.delta_le_alpha_of_rho_eq_one`, `Frictions.rho_lt_one_of_alpha_lt_delta`, `Frictions.rho_eq_one_of_delta_le_alpha`, `Frictions.rho_eq_one_iff`, `Frictions.efficient_isFrictionsEqm`, `Frictions.frictionsEqm_iff_of_le` |
| p. 241 | `ρ < 1`: `q^b < q* < q^m` (no uniqueness needed); under uniqueness (H) `Δ > 0` and `φ2 = φ1/ρ`, and not without it | `Frictions.R_qm_lt_one_lt_R_qb`, `Frictions.qb_lt_qstar_lt_qm`, `Frictions.delta_pos_of_rho_lt_one`, `Frictions.phi2_eq_of_rho_lt_one`, `Frictions.delta_pos_needs_uniqueness` |
| new (not in the book) | `u = 2√q, c = q`: for `α < δ` exactly one equilibrium, with `ρ < 1` the unique root of a polynomial in `(0,1)`; for `α ≥ δ` only the efficient one | `Frictions.wpoly`, `Frictions.gpoly`, `Frictions.mul_varpi_eq_wpoly`, `Frictions.wpoly_sub_one`, `Frictions.gpoly_zero`, `Frictions.gpoly_one`, `Frictions.gpoly_strictMonoOn`, `Frictions.gpoly_continuous`, `Frictions.existsUnique_gpoly_root`, `Frictions.sqrt_eqm_of_root`, `Frictions.sqrt_values_of_phi2_eq`, `Frictions.sqrtLinear_existsUnique_of_lt`, `Frictions.sqrtLinear_eqm_iff_of_le` |

## §9.4 Default, (9.21)–(9.30), and appendix pp. 249–250 (Default)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 243, eq. (9.24) | `ρ*` by Bayes' rule on three outcomes | `Default.rhoStar`, `Default.outcomeProb`, `Default.outcomeProb_sum`, `Default.prob_noEarly`, `Default.rhoStar_eq_cond`, `Default.one_sub_mul_pos`, `Default.rhoStar_pos`, `Default.rhoStar_le_one`, `Default.rhoStar_one`, `Default.one_sub_mul_rhoStar` |
| pp. 243–244, eqs. (9.25)–(9.26), Table 9.2 | `ϖ` as an expectation; (9.25) ⇔ (9.26) | `Default.varpi925`, `Default.table92`, `Default.varpi925_eq_expectation`, `Default.bracket926`, `Default.varpi925_eq_926`, `Default.bracket926_eq_varpi`, `Default.varpi925_at_rhoStar` |
| p. 242, eqs. (9.21)–(9.23) | the late buyer's FOC; `ϖ = ϱ` without frictions | `Default.eq_923_of_problem`, `Default.eq_923_no_friction` |
| p. 245, eqs. (9.29)–(9.30) | the resale price | `Default.rho929`, `Default.eq_929_iff_930` |
| pp. 245, 249–250 | invariance: `(b, ρ, ϖ) ↦ (ϱb, ρ/ρ*, ϖ/ϱ)` is a bijection of equilibrium sets; the real allocation does not depend on `ϱ` | `Default.DefaultEqm`, `Default.invariance_iff`, `Default.invariance_bijOn`, `Default.allocation_indep`, `Default.allocation_indep_of_two` |
| p. 245 | no shortage iff `α ≥ δ` for every `ϱ`; with a shortage `q^b < q* < q^m`; with `α ≥ δ` efficient, `b = 2M/ϱ` | `Default.noShortage_iff`, `Default.liquidity_demand_eq`, `Default.default_rho_eq_rhoStar_iff`, `Default.default_qb_lt_qstar_lt_qm`, `Default.default_eqm_iff_of_le` |
| p. 250 | the re-expressed (9.28) as printed and corrected | `Default.printed928`, `Default.corrected928`, `Default.corrected928_iff`, `Default.printed928_ne_corrected`, `Default.printed_appendix_excludes_eqm` |

## §9.5 Monetary policy, pp. 246–247 (Policy)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 246–247 | the resale price with central-bank purchases `c_b` | `Policy.rhoCB`, `Policy.rhoCB_zero`, `Policy.rhoCB_eq`, `Policy.rhoCB_lt_one_iff`, `Policy.rhoCB_le_one` |
| pp. 246–247 | `(δ−α)M ≤ c_b ≤ δ(1−α)M` restores `ρ = 1`, `b = 2M` and efficiency; the money stock is unchanged (iff `ρ = 1`) | `Policy.PolicyEqm`, `Policy.policyEqm_zero_iff`, `Policy.PolicyEqm.delta_nonneg`, `Policy.policy_frictionless_of_rho_eq_one`, `Policy.policy_efficient_isEqm`, `Policy.policy_rho_eq_one`, `Policy.policyEqm_iff_of_window`, `Policy.endStock`, `Policy.endStock_eq_iff`, `Policy.policy_endStock` |
| p. 246 | below the window `ρ < 1` and inefficient; above it no equilibrium | `Policy.policy_rho_lt_one_of_lt`, `Policy.policy_inefficient_of_lt`, `Policy.policy_no_eqm_above` |

## Supporting definitions and lemmas

Auxiliary declarations used in the proofs above (positivity, continuity, measurability,
structure fields, intermediate identities); each carries a docstring with its book reference.

| Module | Lean |
| --- | --- |
| Frictionless | `Frictionless.FrictionlessEqm.mk`, `Frictionless.FrictionlessEqm.phi1_pos`, `Frictionless.FrictionlessEqm.phi2_pos`, `Frictionless.FrictionlessEqm.qm_pos`, `Frictionless.FrictionlessEqm.qb_pos`, `Frictionless.FrictionlessEqm.eq_95`, `Frictionless.FrictionlessEqm.eq_97`, `Frictionless.FrictionlessEqm.eq_910`, `Frictionless.FrictionlessEqm.eq_911`, `Frictionless.FrictionlessEqm.eq_912` |
| Frictions | `Frictions.FrictionsEqm.mk`, `Frictions.FrictionsEqm.phi1_pos`, `Frictions.FrictionsEqm.phi2_pos`, `Frictions.FrictionsEqm.rho_pos`, `Frictions.FrictionsEqm.qm_pos`, `Frictions.FrictionsEqm.qb_pos`, `Frictions.FrictionsEqm.eq_95`, `Frictions.FrictionsEqm.eq_97`, `Frictions.FrictionsEqm.eq_915`, `Frictions.FrictionsEqm.eq_916`, `Frictions.FrictionsEqm.eq_917`, `Frictions.FrictionsEqm.eq_918`, `Frictions.FrictionsEqm.eq_919`, `Frictions.FrictionsEqm.eq_920` |
| Default | `Default.DefaultEqm.mk`, `Default.DefaultEqm.phi1_pos`, `Default.DefaultEqm.phi2_pos`, `Default.DefaultEqm.rho_pos`, `Default.DefaultEqm.qm_pos`, `Default.DefaultEqm.qb_pos`, `Default.DefaultEqm.eq_95`, `Default.DefaultEqm.eq_97`, `Default.DefaultEqm.eq_922`, `Default.DefaultEqm.eq_923`, `Default.DefaultEqm.eq_926`, `Default.DefaultEqm.eq_927`, `Default.DefaultEqm.eq_928`, `Default.DefaultEqm.eq_930` |
| Policy | `Policy.PolicyEqm.mk`, `Policy.PolicyEqm.phi1_pos`, `Policy.PolicyEqm.phi2_pos`, `Policy.PolicyEqm.rho_pos`, `Policy.PolicyEqm.qm_pos`, `Policy.PolicyEqm.qb_pos`, `Policy.PolicyEqm.eq_95`, `Policy.PolicyEqm.eq_97`, `Policy.PolicyEqm.eq_915`, `Policy.PolicyEqm.eq_916`, `Policy.PolicyEqm.eq_917`, `Policy.PolicyEqm.eq_918`, `Policy.PolicyEqm.eq_919`, `Policy.PolicyEqm.eq_920cb`, `Policy.PolicyEqm.cb_nonneg`, `Policy.PolicyEqm.cb_le` |

## Not formalised

The Fedwire and tri-party repo motivation, Figs. 9.1–9.2, the real-bills remark, the
clearinghouse (p. 247: it relies on enforcing repayment the next period, outside the model), the
remark that early producers would not issue debt, and Further readings. Existence of a `ρ < 1`
equilibrium is proved for `u = 2√q, c = q` only; uniqueness of the frictionless equilibrium for
CRRA `u` with `η ≥ 1` is proved at the level of the equilibrium conditions (`u(0)` is not finite
there, so there is no `DMPrefs` instance).
