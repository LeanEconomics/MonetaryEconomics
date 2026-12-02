# Source map

Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable New Keynesian Framework*
(forthcoming, MIT Press), manuscript Chapter 3, "A Benchmark Two-Agent (TANK) Model: Both
Keynesian and General-Equilibrium" (chapter PDF pp. 1–28). Page numbers are those of the chapter
PDF. The chapter numbers two equations, (1) and (2), and has no propositions or exercises.

**Notation.** `lam` is the book's `λ` (a reserved token in Lean), `ϕ` the inverse Frisch
elasticity, `φ` the Taylor coefficient, `τD` the profit tax `τ^D`.

**Expectations.** `E_t` is the `Cochrane.KeynesianStickyPrices.ExpectationSystem` of the Cochrane
`KeynesianStickyPrices` project, as in the Ch 2 project `BLBRANKCross`: linear, monotone,
constant-preserving operators on random variables `Ω → ℝ` with the law of iterated expectations,
so every process-level result holds under perfect foresight and under uncertainty. Persistence
`p` enters either through AR(1) processes (`ExpectationSystem.IsAR1 p`, `E_t u_{t+1} = p u_t`;
`nkc_pe_ar1`, `sp_solution`) or, in the static NK-cross algebra, as the book's guess
`E_t c_{t+1} = p c_t` (`nkc_pe_guess`, `fm_multiplier_guess`). Determinacy uses
`ForwardSolution.scalar_determinate_iff` and `scalar_existsUnique`.

**Shared core (`Core`, used by Ch 4, 5, 6, 8).** Definitions `chi`, `zeta`, `saverCoef`,
`ineqCoef`, `eulerCoef`, `peSlope` (`ω`), `peShift` (`Ω_D`), `totalEffect` (`Ω`); theorems
`core_*`.

## The model (pp. 2–4) — `Core`, `AggregateDemand`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 2 | H budget `C^H = W N^H + T^H` | log-linear form taken from Table 1 (hypothesis `hb` of `ad_cH_eq_chi`) |
| p. 3 | S budget, `T^H = τ^D D/λ`, optimal subsidy ⇒ `D = 0`, `C^H = C^S` | steady-state facts; not formalised (no nonlinear model); the log-linear consequences are hypotheses |
| p. 3 | `d_t = -w_t` | taken from Table 1 (hypothesis `hd`) |
| p. 3 | profits are "procyclical" | corrected: `ad_profits_countercyclical` (corrections 1) |
| pp. 3–4 | `σ⁻¹`, `ϕ` definitions; `ϕ n^j = w - σ⁻¹ c^j` | taken from Table 1 |
| p. 4 | aggregate labour supply `ϕ n = w - σ⁻¹ c` | `ad_agg_labour` |
| p. 4 | `w = (ϕ + σ⁻¹) c` | `ad_wage` |
| p. 4 | Table 1 (log-linearisation of each condition) | log-linear column taken as the model; the log-linearisation itself not formalised |

## Deriving aggregate demand (pp. 5–8) — `AggregateDemand`, `Core`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 5 | `(1 + (ϕσ)⁻¹) c^H = (1 - τ^D/λ + ϕ⁻¹) w` | `ad_hand_to_mouth_budget` |
| p. 5 | `c^H = y^H = χ y`, `χ = 1 + ϕ(1 - τ^D/λ)` | `chi`, `ad_cH_eq_chi` (also for `ϕ = 0`) |
| p. 6 | `c^S = (1-λχ)/(1-λ) y` | `saverCoef`, `core_saver_split`, `ad_cS_eq` |
| p. 6 | S elasticity below one when `χ > 1` | `ad_saverCoef_lt_one_iff` (iff) |
| p. 6, eq. (1) | `γ^y = y^S - y^H = (1-χ)/(1-λ) y` | `ineqCoef`, `eq_3_1` |
| p. 6 | `χ > 1` countercyclical, `χ < 1` procyclical inequality | `ad_countercyclical_iff`, `ad_procyclical_iff` |
| p. 6 | `χ` may be below one (or negative) | `ad_chi_neg_example` |
| p. 7 | `χ > 1` iff `τ^D < λ`; `χ < 1` iff `τ^D > λ` (`ϕ > 0`) | `core_one_lt_chi_iff`, `core_chi_lt_one_iff` |
| p. 7 | a higher `τ^D` mitigates H demand | `ad_chi_strictAnti` |
| pp. 7–8 | Campbell–Mankiw `χ = 1` iff `τ^D = λ` or `ϕ = 0` | `core_chi_eq_one_iff`, `ad_campbell_mankiw` |
| pp. 7–8 | `λχ = λ(1+ϕ) - ϕτ^D` (used for fixed-`τ^D` statics) | `core_lam_mul_chi` |
| pp. 6–8 | intuition paragraphs | narrative |

## The aggregate Euler equation (pp. 8–10) — `Core`, `AggregateEuler`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 8 | `c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t` | `eulerCoef`, `core_agg_euler_iff`, `ae_aggregate_euler` |
| p. 8, fn 4 | `λχ < 1` ⇔ rate cuts raise consumption | `core_eulerCoef_pos_iff` |
| p. 8 | RANK case | `core_eulerCoef_zero`, `core_rank` |
| p. 9 | multiplier `1/(1-λχ)` with "MPC" `λχ` | `ae_hasSum_keynesian` |
| p. 9 | master-equation analogy with MFGs | narrative |
| p. 9, eq. (2) | `c_t = E_t c_{t+1} - σ r_t - λ(γ_t - E_t γ_{t+1})` | `eq_3_2` (no conditions) |
| p. 9 | (2) is "the same aggregate Euler equation" | `ae_eq2_iff_euler` |
| p. 9 | wedge `λ̃(γ_t - E_t γ_{t+1})` | notation slip, coefficient is `λ`: `eq_3_2` (corrections 5) |
| pp. 9–10 | amplification iff inequality countercyclical | `ae_amplification_iff` |

## The New Keynesian cross (pp. 10–13) — `Core`, `KeynesianCross`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 10–11 | genealogy (Galí, referee, Preston) | narrative |
| p. 11 | saver consumption function = RANK's | Ch 2 `RANKCross.cf_consumption_function` (taken as `hS`) |
| p. 11 | PE curve `c = [1-β(1-λχ)]ŷ - (1-λ)βσ r + β(1-λχ)E c'` | `core_pe_curve`, `nkc_pe_curve` |
| p. 11, fn 6 | "full derivation in the Appendix" | appendix not available; derivation done in `core_pe_curve` |
| pp. 11–12 | with persistence `p`: `c = ω ŷ - Ω_D r` | `peSlope`, `peShift`, `nkc_pe_guess`, `nkc_pe_ar1` |
| p. 11 | `Ω = σ/(1-p) · (1-λ)/(1-λχ)` | `totalEffect`, `core_totalEffect_eq_kc`, `core_totalEffect_eq_div`, `nkc_equilibrium`, `nkc_hasSum_rounds` |
| pp. 11–12 | TANK cross = RANK cross at `β(1-λχ)`, `σ(1-λ)/(1-λχ)` | `core_peSlope_eq_kc`, `core_peShift_eq_kc`, `core_totalEffect_eq_kc` |
| p. 11 | `Ω` increasing in `λ` when `χ > 1` (fixed `χ`) | `nkc_totalEffect_sub_fixed_chi`, `nkc_totalEffect_lt_iff_fixed_chi`, `nkc_totalEffect_hasDerivAt_fixed_chi` |
| p. 11 | (fixed `τ^D` instead) `sign ∂Ω/∂λ = sign(1-τ^D)` | `nkc_totalEffect_fixed_tau`, `nkc_fixed_tau_hasDerivAt`, `nkc_fixed_tau_sign`, `nkc_fixed_tau_lt_iff`, `nkc_fixed_tau_example` (corrections 4) |
| p. 11 | amplification iff `χ > 1`, dampening iff `χ < 1` | `nkc_amplification_iff`, `nkc_dampening_iff` |
| p. 12 | `ω` slope of PE, share of income-driven change | `nkc_shares` (`ω = Ω_I/Ω`, `Ω_D/Ω = 1-ω`) |
| p. 12 | for `p = 0`, `ω` "literally identical" to `λχ` | corrected: `nkc_omega_iid`, `nkc_omega_iid_eq_iff`, `nkc_omega_iid_tendsto` (corrections 2) |
| p. 12 | `Ω_D` is the shift | `peShift`, `nkc_pe_guess` |
| p. 12 | indirect share increasing in `λ` "regardless of `χ`" | corrected: `nkc_peSlope_sub`, `nkc_peSlope_lt_iff`, `nkc_indirect_share_fixed_chi`, `nkc_indirect_share_counterexample`, `nkc_indirect_share_fixed_tau` (corrections 3) |
| p. 12 | TANK always more GE than RANK | `nkc_more_ge_than_rank` (iff `χ > 0`) |
| pp. 12–13 | direct effect weakened; amplification needs indirect to override, i.e. `χ > 1` | `nkc_direct_lt_rank_iff`, `nkc_amplification_iff` |

## Inverted Keynesian logic (pp. 13–14) — `Core`, `StickyPrices`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 13 | `λ < χ⁻¹` gives the usual AD logic | `core_eulerCoef_pos_iff`, `sp_inverted_lam_iff` |
| p. 13 | `λ > χ⁻¹`: higher real rate raises consumption | `core_eulerCoef_neg_iff` |
| p. 13 | determinacy needs an inverted Taylor rule | `sp_determinate_iff`, `sp_inverted_taylor_principle`, `sp_inverted_needs_passive` (derived from the model of pp. 18–19) |
| pp. 13–14 | Bilbiie–Straub estimates, Great Inflation, Volcker | estimation and narrative: not formalised |

## Fiscal multipliers (pp. 14–17) — `FiscalMultipliers`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 14 | `λt^H = αt`, `t^H = (α/λ)t = g - (1-α/λ)g` | `fm_tax_split` |
| p. 14 | `α < λ` progressive, `α > λ` regressive | definitions (used in `fm_transfer_pos_iff`) |
| p. 15 | `w = (ϕ+σ⁻¹)c + ϕg` | `fm_wage` |
| p. 15 | `c^H = χc + χζg - ζt^H`, `ζ = 1/(1+(ϕσ)⁻¹)` | `zeta`, `core_zeta_eq`, `fm_cH` |
| p. 15 | `c^H = χŷ + ζ(χ - α/λ)g` | `fm_cH_disposable` |
| p. 16 | fiscal PE curve | `fm_pe_curve` |
| p. 16 | fiscal aggregate Euler-IS | `fm_euler_is` |
| p. 16 | `M = 1 + λζ/(1-λχ)(χ - α/λ)` | `multiplier`, `fiscalTerm`, `fm_multiplier_eq`, `fm_multiplier_solves`, `fm_multiplier_guess` |
| p. 16, fn 7 | persistence irrelevant | `fm_multiplier_solves` (every `g`), `fm_multiplier_guess` (every `p ≠ 1`) |
| p. 16 | RANK `M = 1`; consumption multiplier `> 0` iff `χ > α/λ` | `fm_cons_multiplier_pos_iff`; RANK `M = 1` is Ch 2 `kc_fiscal_multiplier` |
| p. 16 | decomposition `M = 1 + λζ/(1-λχ)[(χ-1) + (1-α/λ)]` | `fm_decomposition` |
| p. 17 | `Ω_Uniform` (`α = λ`), `> 1` iff `χ > 1`, vanishes at CM | `multUniform`, `fm_uniform_eq`, `fm_uniform_gt_one_iff`, `fm_uniform_cm` |
| p. 17 | `Ω_Transfer > 0` iff `α < λ`; present at CM | `multTransfer`, `fm_transfer_pos_iff`, `fm_transfer_eq`, `fm_transfer_cm` |
| p. 17 | `Ω_Transfer` increasing in `λ` provided `α < λ` (even if `χ < 1`) | corrected: `fm_transfer_hasDerivAt`, `fm_transfer_lt_iff`, `fm_transfer_increasing_dampening`, `fm_transfer_counterexample` (corrections 6) |
| p. 17 | `χ` raises the PE slope | `fm_pe_slope_strictMono_chi` |
| p. 17 | `χ` raises the PE shift "provided `χ > 1`"; lower `α` raises it "provided `α < λ`" | corrected: `fm_pe_shift_strictMono_chi`, `fm_pe_shift_strictAnti_alpha` (corrections 7) |

## Adding the Phillips curve (pp. 18–19) — `StickyPrices`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 18 | Euler-IS with `π = κc + κζg`, `r = (φ-1)Eπ' - ε` | `stickyCoef`, `sp_euler_is` |
| p. 18 | the scalar forward equation and its determinacy | `sp_scalarEq_iff`, `sp_determinate_iff`, `sp_abs_lt_one_iff`, `sp_taylor_principle` |
| p. 18 | active rule raises the real rate and lowers the multiplier; RANK `M < 1` | `sp_rank_multiplier`, `sp_reduces_iff` (iff `α < 1`, corrections 8) |
| p. 18 | `M` may exceed one for `χ` large / `α` small | `sp_positive_iff` |
| p. 19 | closed-form solution for persistence `p` | `spDen`, `spEps`, `spG`, `sp_solution`, `sp_solution_unique` |
| p. 19 | positive multiplier needs `χ - α/λ` high | `sp_positive_iff` |

## Forward guidance (p. 19) — `ForwardGuidance`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 19 | unit coefficient on `E_t c_{t+1}` | `ae_aggregate_euler`, `tfg_iterate` |
| p. 19 | announced cuts: the puzzle persists | `tfg_response`, `tfg_peg_euler`, `tfg_peg_coef`, `tfg_puzzle` (reusing Ch 2 `fg_*`) |
| p. 19 | (qualification) inverted region | `tfg_inverted_decay` (corrections 9) |

## Literature and summary (pp. 19–23)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 19–22 | TANK archaeology | narrative; not formalised |
| pp. 22–23 | summary: multipliers above one, higher indirect share regardless of amplification | restates `fm_cons_multiplier_pos_iff`, `nkc_indirect_share_fixed_chi` (needs `χ > 0`), `nkc_indirect_share_fixed_tau` |
| p. 23, fn 10 | later chapters solve the FG puzzle | forward reference |

## Not in the chapter

| Item | Status |
| --- | --- |
| Paradox of thrift | listed in the task, but not in the Ch 3 text (no occurrence); nothing to formalise |
| Bilbiie–Straub estimation (pp. 13–14) | estimation: not formalised |
| Log-linearisation of Table 1, steady state `D = 0` | derivation from the nonlinear model not formalised; log-linear equations taken as given |
