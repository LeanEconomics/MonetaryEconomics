# Source map: Nosal and Rocheteau (2011), Chapter 3, The Role of Money

Every numbered equation and precise claim of Chapter 3 (pp. 47–60), with the Lean statement. Book
pages; Lean names relative to the namespace `NosalRocheteau.RoleOfMoney`. Results from the
Chapter 1 core (`NREnvironment`) and from Chapter 2 (`NRPureCredit`) are reused, not restated.
Departures from the printed text are in [corrections.md](corrections.md).

## §3.1 Money is memory, (3.1)–(3.8), pp. 48–52 (Mechanism, MoneyIsMemory)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 49 | transfers feasible ⇔ no negative holdings; transfers in ℤ; holdings restored | `Mechanism.TransferFeasible`, `Mechanism.transferFeasible_iff`, `Mechanism.transferFeasible_one_one`, `Mechanism.transferFeasible_zero`, `Mechanism.transferFeasible_neg`, `Mechanism.holdings_restored` |
| p. 50, eq. (3.1) | `V^b(m) = σ(u(q)−y)/(1−β)` for `m ≥ 1`, `V^b(0) = 0`, unique | `Mechanism.BuyerBellman`, `Mechanism.vb`, `Mechanism.stationary_iff`, `Mechanism.buyerBellman_iff` |
| p. 50, eq. (3.2) | `V^s(m) = σ(y−c(q))/(1−β)`, unique (seller continuation corrected) | `Mechanism.SellerBellman`, `Mechanism.PrintedSellerBellman`, `Mechanism.vsVal`, `Mechanism.sellerBellman_iff`, `Mechanism.printed_eq_3_2_fails` |
| p. 51, eqs. (3.3)–(3.6) | the constraints; participation implies `c(q) ≤ y ≤ u(q)` | `Mechanism.IC`, `Mechanism.IC_iff_of_bellman`, `Mechanism.eq_3_3_iff`, `Mechanism.eq_3_4_iff`, `Mechanism.c_le_le_u_of_pc` |
| p. 51, eq. (3.6) | (3.6) ⇔ `y ≥ 0`, implied by (3.4) | `Mechanism.eq_3_6_iff`, `Mechanism.eq_3_6_of_eq_3_4` |
| p. 51, eq. (3.7) | (3.5) ⇔ `y ≤ σu(q)/(r+σ)`; (3.5) ⇒ (3.3) | `Mechanism.eq_3_7`, `Mechanism.eq_3_3_of_eq_3_5` |
| p. 51, eq. (3.8) | `A^M = {c(q) ≤ y ≤ σu(q)/(r+σ)}` | `Mechanism.AM`, `Mechanism.AM_eq_allocSet`, `Mechanism.mem_AM_iff` |
| p. 51 | without money the incentive-feasible set is `{(0,0)}` | `Mechanism.NoMoneyIF`, `Mechanism.noMoneySet`, `Mechanism.noMoneySet_eq` |
| p. 51 | money is essential: `A^M ⊋ {(0,0)}`, with an allocation strictly Pareto-better than autarky | `Mechanism.money_essential` |
| p. 51 | `A^M = A^PR` (money is memory) | `MoneyIsMemory.AM_eq_APR`, `MoneyIsMemory.vb_one_eq`, `MoneyIsMemory.vsVal_eq` |
| p. 52 | full equivalence of the constraints (3.3)–(3.6) and (2.3), (2.4), (2.21); also against (2.19)–(2.21) | `MoneyIsMemory.IC_iff_PR_constraints`, `MoneyIsMemory.constraints_identical`, `MoneyIsMemory.mem_AM_iff_PR_autarky`, `MoneyIsMemory.mem_AM_iff_PR_commitment` |
| instances | `u = 2√q, c = q`: `k = 2/3` contains `q*`, `k = 1/3` does not | `Mechanism.envPatient`, `Mechanism.envImpatient`, `Mechanism.envPatient_kPR`, `Mechanism.envImpatient_kPR`, `Mechanism.qstar_mem_AM_envPatient`, `Mechanism.qstar_not_mem_AM_envImpatient` |

## §3.2 Decentralising, (3.9)–(3.26), pp. 52–57 (Decentralised)

| Book | Claim | Lean |
| --- | --- | --- |
| pp. 53–55, eqs. (3.9)–(3.12) | `W` linear on integer holdings, choice independent of `m`, attained | `Decentralised.natH`, `Decentralised.natH_nonempty`, `Decentralised.W_linear_nat`, `Decentralised.cmArgmax_indep_nat`, `Decentralised.exists_cm_choice_nat` |
| p. 55, eqs. (3.13)–(3.18) | original bargaining problem ⇔ reduced problem; participation binds | `Decentralised.Feasible`, `Decentralised.IsOffer`, `Decentralised.RFeasible`, `Decentralised.IsROffer`, `Decentralised.feasible_iff`, `Decentralised.pc_binds`, `Decentralised.isOffer_iff` |
| p. 55 | `d ≥ 0` when `φ > 0`; terms of trade depend only on `m_b`; offers characterised | `Decentralised.d_nonneg`, `Decentralised.isOffer_neg_phi_zero`, `Decentralised.canon`, `Decentralised.value_canon`, `Decentralised.rfeasible_canon`, `Decentralised.eq_canon_of_rfeasible`, `Decentralised.isROffer_value`, `Decentralised.isROffer_iff`, `Decentralised.isROffer_indep_ms`, `Decentralised.exists_isROffer`, `Decentralised.isROffer_surplus` |
| pp. 55–56, eqs. (3.19)–(3.20) | `V^b(m) = σ max_{d≤m}[u∘c⁻¹(φd) − φd] + φm + W^b(0)` | `Decentralised.hval`, `Decentralised.S`, `Decentralised.hval_le_S`, `Decentralised.exists_hval_eq_S`, `Decentralised.S_mono`, `Decentralised.S_le_surplus`, `Decentralised.hval_phi_zero`, `Decentralised.S_phi_zero`, `Decentralised.eq_3_20` |
| p. 56, eqs. (3.21)–(3.23) | `V^s(m_s) = φm_s + W^s(0)` (finitely supported distribution of buyers) | `Decentralised.VsDist`, `Decentralised.eq_3_22`, `Decentralised.eq_3_23` |
| p. 57, eq. (3.24) | sellers hold `m' = 0`, uniquely when `φ > 0`; `V^s(0) = W^s(0) = 0` | `Decentralised.seller_contObj`, `Decentralised.seller_isMaxOn_iff`, `Decentralised.seller_isMaxOn_phi_zero`, `Decentralised.seller_bddAbove`, `Decentralised.seller_values_zero`, `Decentralised.seller_values_exist` |
| p. 57, eqs. (3.25)–(3.26) | buyer's problem; spend all (`d = m`); (3.25) ⇔ (3.26) | `Decentralised.obj`, `Decentralised.G`, `Decentralised.beta_mul_r`, `Decentralised.G_nat`, `Decentralised.G_zero`, `Decentralised.buyer_contObj`, `Decentralised.buyer_isMaxOn_iff`, `Decentralised.spend_all`, `Decentralised.S_eq_hval_of_max`, `Decentralised.obj_isMax_iff_G`, `Decentralised.buyer_bddAbove`, `Decentralised.buyer_cmArgmax` |
| p. 57 | `G` strictly concave; unique real maximiser `m* > 0`; integer maximisers in `{⌊m*⌋, ⌊m*⌋+1}`, one attained | `Decentralised.G_strictConcaveOn`, `Decentralised.G_concaveOn`, `Decentralised.G_discConcave`, `Decentralised.exists_G_pos`, `Decentralised.existsUnique_mstar`, `Decentralised.mstar_pos`, `Decentralised.nat_maximiser_mem_floor`, `Decentralised.exists_obj_max` |
| p. 57 | `W^b(0)` in closed form; the value functions exist | `Decentralised.Wb_zero_eq`, `Decentralised.buyer_values_exist` |

## Equilibrium, (3.27)–(3.29), pp. 57–59 (Equilibrium)

| Book | Claim | Lean |
| --- | --- | --- |
| p. 58, eqs. (3.27)–(3.28) | stationary equilibrium (choice over all of ℕ) ⇔ the two inequalities | `Equilibrium.IsStationaryEq`, `Equilibrium.IsBookEq`, `Equilibrium.isStationaryEq_iff`, `Equilibrium.book_conditions_insufficient` |
| p. 58 | `φ = 0` is an equilibrium | `Equilibrium.isStationaryEq_zero` |
| p. 58, Fig. 3.3 | buyers hold the unit and spend it, sellers hold none: the market clears | `Equilibrium.obj_max_of_eq`, `Equilibrium.buyer_spends_unit`, `Equilibrium.market_clears` |
| pp. 58–59 | equilibrium allocation `(c⁻¹(φ), φ) ∈ A^M` | `Equilibrium.eq_allocation_mem_AM` |
| p. 59, eq. (3.29) | `q*` is an equilibrium ⇔ `c(q*) ≤ σu(q*)/(r+σ)` ⇔ `q* ∈ A^M`; (3.27) automatic | `Equilibrium.eq_3_27_at_qstar`, `Equilibrium.cinv_c_qstar`, `Equilibrium.qstar_eq_iff`, `Equilibrium.qstar_eq_iff_mem_AM` |
| p. 59 | otherwise `φ = c(q̂)` is an equilibrium giving the largest incentive-feasible `q`; every equilibrium trades at most `q̂` | `Equilibrium.best_IF_decentralised`, `Equilibrium.eq_quantity_le_qhat` |
| instances | `k = 2/3`: `φ = 1` gives `q*`; `k = 1/3`: `q̂ = 4/9`, `φ = 4/9` is an equilibrium and `φ = 1` is not | `Equilibrium.envPatient_qstar_eq`, `Equilibrium.envImpatient_eq` |

## Not formalised

Figures 3.1–3.4, the quotations, the record-keeping interpretation prose (p. 52) and §3.3 Further
readings. The distribution of buyers' money in (3.21) is finitely supported (it is degenerate in
equilibrium); value functions are characterised as solutions of their Bellman equations, with
existence proved.
