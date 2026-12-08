# Source map: Nosal and Rocheteau (2011), Chapter 1, and the shared core

Every numbered equation and precise claim of Chapter 1 (pp. 13–19), and the core results that
Chapters 2–4 state and the later projects import, with the Lean statement. Book pages; Lean names
relative to the namespace `NosalRocheteau.Environment`. Departures from the printed text are in
[corrections.md](corrections.md).

## §1.1 Preferences and the efficient quantity, (1.1)–(1.2), pp. 14–17 (Prefs, Examples)

| Book | Claim | Lean |
| --- | --- | --- |
| Nosal and Rocheteau (2011), (1.1)–(1.2), p. 16, assumption (A) | DM preferences: `u(0) = c(0) = 0`, `u` increasing and strictly concave, `c` increasing and convex, Inada, a crossing `q̄`; derivatives and the book's `c'' > 0`, `c'(0) = 0` as mixins | `Prefs.DMPrefs`, `Prefs.DMPrefs.Smooth`, `Prefs.DMPrefs.BookCost` |
| p. 16 | "`u` bounded below" is implied by `u(0) = 0` and monotonicity | `Prefs.DMPrefs.u_nonneg`, `Prefs.DMPrefs.u_pos`, `Prefs.DMPrefs.c_pos`, `Prefs.DMPrefs.c_nonneg` |
| p. 16 | the crossing `q̄ > 0` with `c(q̄) = u(q̄)` exists and is unique | `Prefs.DMPrefs.qbar`, `Prefs.DMPrefs.qbar_pos`, `Prefs.DMPrefs.c_qbar`, `Prefs.DMPrefs.qbar_existsUnique`, `Prefs.DMPrefs.qbar_unique` |
| p. 17, Fig. 1.2 | the surplus `u − c` is strictly concave, positive on `(0, q̄)`, negative beyond, increasing up to `q*`, decreasing after | `Prefs.DMPrefs.surplus`, `Prefs.DMPrefs.surplus_strictConcaveOn`, `Prefs.DMPrefs.surplus_continuousOn`, `Prefs.DMPrefs.surplus_zero`, `Prefs.DMPrefs.surplus_qbar`, `Prefs.DMPrefs.surplus_pos`, `Prefs.DMPrefs.surplus_neg`, `Prefs.DMPrefs.c_lt_u_iff`, `Prefs.DMPrefs.surplus_strictMonoOn`, `Prefs.DMPrefs.surplus_strictAntiOn` |
| p. 17 | **`q*` maximises `u − c`; it exists, is unique and lies in `(0, q̄)`** | `Prefs.DMPrefs.exists_isMaxOn_surplus`, `Prefs.DMPrefs.qstar`, `Prefs.DMPrefs.qstar_pos`, `Prefs.DMPrefs.qstar_lt_qbar`, `Prefs.DMPrefs.qstar_isMaxOn`, `Prefs.DMPrefs.surplus_lt_qstar`, `Prefs.DMPrefs.qstar_unique`, `Prefs.DMPrefs.qstar_existsUnique`, `Prefs.DMPrefs.surplus_qstar_pos` |
| p. 17 | `u'(q*) = c'(q*)`, and this characterises `q*` | `Prefs.DMPrefs.Smooth.deriv_u_qstar`, `Prefs.DMPrefs.Smooth.deriv_eq_iff`, `Prefs.DMPrefs.Smooth.deriv_u_pos`, `Prefs.DMPrefs.Smooth.deriv_c_pos`, `Prefs.DMPrefs.Smooth.deriv_c_mono` |
| used in Ch 2, 3, 5, 6 | `c/u` is strictly increasing; for every `k > 0` some `q > 0` has `c(q) < k·u(q)` | `Prefs.convex_div_le_div`, `Prefs.strictConcave_div_lt_div`, `Prefs.DMPrefs.c_div_le_div`, `Prefs.DMPrefs.u_div_lt_div`, `Prefs.DMPrefs.c_div_u_strictMonoOn`, `Prefs.DMPrefs.c_div_u_continuousOn`, `Prefs.DMPrefs.eventually_c_lt_mul_u`, `Prefs.DMPrefs.exists_c_lt_mul_u`, `Prefs.DMPrefs.c_eq_mul_u_iff`, `Prefs.DMPrefs.c_le_mul_u_iff`, `Prefs.DMPrefs.c_lt_mul_u_iff`, `Prefs.DMPrefs.BookCost.c_div_lt_div` |
| Ch 2, pp. 36–38; Ch 3, p. 59 | the root `q̂(k)` of `c = k·u`: existence iff, uniqueness, strictly increasing in `k`, `{c ≤ k·u} = [0, q̂(k)]`, `q* ≤ q̂(k)` iff `c(q*) ≤ k·u(q*)` | `Prefs.DMPrefs.exists_root_iff`, `Prefs.DMPrefs.exists_root_of_le_one`, `Prefs.DMPrefs.root_unique`, `Prefs.DMPrefs.qhat`, `Prefs.DMPrefs.qhat_spec`, `Prefs.DMPrefs.eq_qhat`, `Prefs.DMPrefs.qhat_one`, `Prefs.DMPrefs.c_le_mul_u_iff_le_qhat`, `Prefs.DMPrefs.c_lt_mul_u_iff_lt_qhat`, `Prefs.DMPrefs.setOf_c_le_mul_u`, `Prefs.DMPrefs.qhat_strictMono`, `Prefs.DMPrefs.qhat_le_qbar`, `Prefs.DMPrefs.qstar_le_qhat_iff`, `Prefs.DMPrefs.c_lt_mul_u_of_not_exists` |
| Ch 3 (3.20), (3.26); Ch 4 (4.9)–(4.14) | **`c⁻¹` on `[0, ∞)` and the strict concavity of `u∘c⁻¹`**, with its Inada limit and derivative | `Prefs.DMPrefs.exists_le_c`, `Prefs.DMPrefs.exists_c_eq`, `Prefs.DMPrefs.cinv`, `Prefs.DMPrefs.cinv_nonneg`, `Prefs.DMPrefs.c_cinv`, `Prefs.DMPrefs.cinv_c`, `Prefs.DMPrefs.cinv_zero`, `Prefs.DMPrefs.cinv_lt_iff`, `Prefs.DMPrefs.lt_cinv_iff`, `Prefs.DMPrefs.cinv_strictMonoOn`, `Prefs.DMPrefs.cinv_pos`, `Prefs.DMPrefs.cinv_concaveOn`, `Prefs.DMPrefs.u_cinv_strictConcaveOn`, `Prefs.DMPrefs.u_cinv_strictMonoOn`, `Prefs.DMPrefs.cinv_continuousAt`, `Prefs.DMPrefs.tendsto_cinv_nhdsGT`, `Prefs.DMPrefs.cinv_continuousOn`, `Prefs.DMPrefs.tendsto_u_div_c`, `Prefs.DMPrefs.tendsto_u_cinv_div`, `Prefs.DMPrefs.Smooth.hasDerivAt_cinv`, `Prefs.DMPrefs.Smooth.hasDerivAt_u_cinv`, `Prefs.DMPrefs.Smooth.tendsto_deriv_u_cinv`, `Prefs.DMPrefs.secant_tendsto_of_deriv_tendsto`, `Prefs.DMPrefs.BookCost.cinv_strictConcaveOn` |
| p. 16 | CM utility `v` with `v'(x*) = 1`; with `v(x) = x` agents are indifferent | `Prefs.CMUtility`, `Prefs.CMUtility.isMaxOn_xstar`, `Prefs.CMUtility.xstar_unique`, `Prefs.linear_cm_utility_indifferent` |
| general tools | strict concavity and argmax monotonicity | `Prefs.lt_of_isMaxOn_strictConcave`, `Prefs.strictMonoOn_of_isMaxOn_strictConcave`, `Prefs.strictAntiOn_of_isMaxOn_strictConcave` |
| p. 16, and the book's examples throughout | functional forms as instances: `u = 2√q, c = q` (`q* = 1`, `q̄ = 4`), `u = q^(1−a)/(1−a)`, `c = q^(1+b)/(1+b)`; CM utility `2√x` | `Examples.strictConcaveOn_const_mul`, `Examples.convexOn_const_mul`, `Examples.strictConvexOn_const_mul`, `Examples.tendsto_sqrt_nhdsGT`, `Examples.sqrtLinear`, `Examples.sqrtLinear_qstar`, `Examples.sqrtLinear_qbar`, `Examples.sqrtLinear_smooth`, `Examples.sqrtLinear_not_slope_zero`, `Examples.powerPrefs`, `Examples.powerPrefs_hasDerivAt_u`, `Examples.powerPrefs_hasDerivAt_c`, `Examples.powerPrefs_smooth`, `Examples.powerPrefs_qstar`, `Examples.powerPrefs_bookCost`, `Examples.sqrtCM` |
| p. 16 (corrected) | the printed example `(q+b)^(1−a) − b^(1−a)` and its corrected form | `Examples.printedU`, `Examples.correctedU`, `Examples.printed_not_strictMono`, `Examples.correctedU_two_one`, `Examples.corrected_strictMono_a2`, `Examples.corrected_not_inada_a2`, `Examples.corrected_not_inada_half`, `Examples.correctedU_b_zero` |

## §1.1 The firm reinterpretation, p. 18 (Firm)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 18 | `c(q) = f(1) − f(1−q)`: `c(0) = 0`, `c' > 0`, `c'' > 0`, `c'(0) = 0`, zero profit, when `f` is strictly increasing and strictly concave; instance `f = 2√x − x`; counterexample with only the stated conditions | `Firm.FirmTech`, `Firm.firmCost`, `Firm.zero_profit_iff`, `Firm.FirmTech.firmCost_zero`, `Firm.FirmTech.firmCost_strictMonoOn`, `Firm.FirmTech.firmCost_strictConvexOn`, `Firm.FirmTech.firmCost_hasDerivAt_zero`, `Firm.FirmTech.firmCost_pos`, `Firm.sqrtFirm`, `Firm.badF`, `Firm.counterexample_not_monotone` |

## Discounting and stationary values, p. 15, and Ch 2–3 (Env)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 15 | `β = 1/(1+r)`, `r = β⁻¹ − 1 > 0`, `β/(1−β) = 1/r` | `Env.EnvParams`, `Env.rate`, `Env.rate_pos`, `Env.beta_eq_inv`, `Env.beta_div_one_sub`, `Env.one_sub_div_beta`, `Env.EnvParams.r`, `Env.EnvParams.r_pos` |
| Ch 2 (2.24), Ch 3 (3.7) | `σ/(r+σ) ∈ (0, 1)`, increasing in `σ`, decreasing in `r`, `→ 1` as `r → 0⁺`; the incentive condition `y ≤ σ s/(r+σ)` | `Env.sigma_div_pos`, `Env.sigma_div_lt_one`, `Env.sigma_div_strictMonoOn`, `Env.sigma_div_strictAntiOn`, `Env.tendsto_sigma_div`, `Env.sigma_div_eq_beta`, `Env.le_beta_value_iff`, `Env.EnvParams.kPR`, `Env.EnvParams.kPR_mem_Ioo` |
| Ch 2 (2.1)–(2.2), Ch 3 (3.1)–(3.2) | `V = s + βV` iff `V = s/(1−β)`; the unique bounded solution of the recursion | `Env.stationary_value_iff`, `Env.const_solves_recursion`, `Env.bounded_recursion_eq` |
| Ch 2 appendix (2.50)–(2.53), p. 45 | the partnership value pair: determinant `Δ = (1−β)[1 − (1−σ)(1−λ)β] ∈ (0, 1)` and the closed forms | `Env.partnership_det`, `Env.partnership_det_pos`, `Env.partnership_det_lt_one`, `Env.partnership_values_iff` |

## Allocation sets, Ch 2 (2.5), (2.24), (2.46) and Ch 3 (3.8) (Allocations)

| Book | Claim | Lean |
| --- | --- | --- |
| Ch 2–3 | `{(q, y) : q ≥ 0, c(q) ≤ y ≤ k·u(q)}`: monotone in `k`; contains `(0, 0)`; contains a point with `q = q*` iff `c(q*) ≤ k·u(q*)`; equals autarky for `k ≤ 0` and strictly contains it iff `k > 0`; a Pareto improvement for `0 < k ≤ 1`; its quantities are `[0, q̂(k)]` | `Allocations.allocSet`, `Allocations.allocSet_mono`, `Allocations.zero_mem_allocSet`, `Allocations.exists_qstar_mem_iff`, `Allocations.qstar_mem_allocSet_one`, `Allocations.allocSet_eq_singleton`, `Allocations.singleton_ssubset_allocSet_iff`, `Allocations.exists_pareto_improving`, `Allocations.fst_image_allocSet` |

## The centralised market, Ch 3 (3.9)–(3.12) and Ch 4 (4.1)–(4.4) (CentralMarket)

| Book | Claim | Lean |
| --- | --- | --- |
| Ch 3 (3.9)–(3.12), pp. 50–51; Ch 4 (4.1)–(4.4), pp. 62–64 | **`W(m) = φm + W(0)`, and the optimal holdings do not depend on `m`** (degenerate distribution), for any holdings set | `CentralMarket.cmValues`, `CentralMarket.W`, `CentralMarket.contObj`, `CentralMarket.cmValues_eq`, `CentralMarket.W_eq`, `CentralMarket.W_affine`, `CentralMarket.W_money_linear`, `CentralMarket.cmArgmax`, `CentralMarket.cmArgmax_eq`, `CentralMarket.cmArgmax_indep` |
| Ch 10–11 | several assets: `W(a) = Σ φ_j a_j + W(0)` | `CentralMarket.W_assets_linear` |
| Ch 3 (ℕ), Ch 4 (ℝ₊) | the supremum over holdings is attained | `CentralMarket.bddAbove_contObj`, `CentralMarket.exists_isMaxOn_nat`, `CentralMarket.exists_isMaxOn_Ici` |
| Ch 3–4 (unstated) | with `x, y ≥ 0` nothing changes; with work bounded by `ȳ` linearity needs affordable optimal holdings, and fails otherwise | `CentralMarket.cmValuesNonneg`, `CentralMarket.cmValuesNonneg_eq`, `CentralMarket.cmValuesLab`, `CentralMarket.Wlab`, `CentralMarket.cmValuesLab_eq`, `CentralMarket.Wlab_eq`, `CentralMarket.Wlab_eq_of_interior`, `CentralMarket.Wlab_not_affine` |

## The decentralised market, Ch 3 (3.13)–(3.23) (DecentralMarket)

| Book | Claim | Lean |
| --- | --- | --- |
| Ch 3 (3.13)–(3.23), pp. 51–53 | buyer and seller values given terms of trade; linear under CM linearity (3.20); the seller's participation and the buyer's objective | `DecentralMarket.Vb`, `DecentralMarket.Vb_linear`, `DecentralMarket.Vs`, `DecentralMarket.Vs_linear`, `DecentralMarket.seller_pc_iff`, `DecentralMarket.buyer_objective_eq`, `DecentralMarket.Vb_sub_W` |

## Bargaining without a liquidity constraint, Ch 2 (2.6)–(2.8) and appendix (Bargaining)

| Book | Claim | Lean |
| --- | --- | --- |
| Ch 2 (2.6)–(2.8), p. 26; appendix p. 45 | **the generalised Nash solution: `q = q*`, payment `(1−θ)u(q*) + θc(q*)`, unique for every `θ ∈ [0, 1]`**; the payment is decreasing in `θ` with range `[c(q*), u(q*)]` | `Bargaining.nashConst`, `Bargaining.nashConst_pos`, `Bargaining.split_le_and_eq_iff`, `Bargaining.nashProduct`, `Bargaining.IRFeasible`, `Bargaining.nashPayment`, `Bargaining.nashPayment_eq`, `Bargaining.nashPayment_feasible`, `Bargaining.nashProduct_eq_split`, `Bargaining.nashProduct_solution`, `Bargaining.nashProduct_le`, `Bargaining.nashProduct_eq_max_iff`, `Bargaining.nash_existsUnique`, `Bargaining.nashPayment_strictAnti`, `Bargaining.nashPayment_image` |
| Ch 2 (2.26)–(2.28), Ch 3 (3.16)–(3.18) | buyer take-it-or-leave-it: `q = q*`, payment `c(q*)` | `Bargaining.tioli_le`, `Bargaining.tioli_eq_iff`, `Bargaining.nashPayment_one` |
| Ch 4 §4.2.3 | the proportional solution gives the same allocation | `Bargaining.propConstraint`, `Bargaining.propConstraint_iff`, `Bargaining.propConstraint_buyer_surplus`, `Bargaining.proportional_iff` |

## Discrete concavity, Ch 3 (3.27)–(3.28), p. 57 (DiscreteConcave)

| Book | Claim | Lean |
| --- | --- | --- |
| Ch 3 (3.27)–(3.28), p. 57 | a local maximum of a concave sequence is global; a concave function's integer maximisers lie in `{⌊m*⌋, ⌊m*⌋ + 1}` and one exists | `DiscreteConcave.DiscConcave`, `DiscreteConcave.incr_antitone`, `DiscreteConcave.le_of_local_max`, `DiscreteConcave.isMax_iff`, `DiscreteConcave.discConcave_of_concaveOn`, `DiscreteConcave.nat_maximiser_mem`, `DiscreteConcave.exists_nat_maximiser` |
