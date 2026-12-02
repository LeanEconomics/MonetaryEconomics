# RANK as a Keynesian cross in Lean

This is the `Bilbiie/RANKCross/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable
New Keynesian Framework* (forthcoming, MIT Press; manuscript), Chapter 2, "The
Representative-Agent New Keynesian Model: A Keynesian-Cross Reinterpretation" (pp. 2–16). The
library contains **58 theorems**. Rational expectations are the `ExpectationSystem` of the
Cochrane `KeynesianStickyPrices` project (linear, monotone, constant-preserving operators `E_t`
with the law of iterated expectations), so every result holds under perfect foresight and under
uncertainty. The project depends on Cochrane's `KeynesianStickyPrices` only.

Headline results, in the namespace `Bilbiie.RANKCross`:
* **The consumption function.** The log-linear Euler equation and the log-linear intertemporal
  budget constraint imply `c_t = -σβ ∑ βⁱ E_t r_{t+i} + (1-β) ∑ βⁱ E_t y_{t+i}`
  (`cf_consumption_function`); it is the unique bounded solution of its recursive form
  (`cf_recursive_unique`); the MPC out of transitory income is `1-β` (`cf_mpc_transitory`); the
  IBC itself follows from the flow budget constraint and the limit condition under uncertainty
  (`cf_ibc_le`, `cf_ibc_eq`).
* **The PE curve.** For AR(1) income and rates with persistence `p`, consumption is
  `(1-β)/(1-βp) y_t - σβ/(1-βp) r_t` and the guess `E_t c_{t+1} = p c_t` holds
  (`cf_pe_curve_ar1`).
* **The NK cross.** `Ω = Ω_D/(1-ω) = σ/(1-p)`, the rounds `ωⁿΩ_D` sum to `Ω`, and
  `ω = Ω_I/Ω` (`kc_Omega_eq`, `kc_hasSum_rounds`, `kc_omega_eq_share`); the printed
  `ω ≡ Ω_I/Ω_D` is false (`kc_printed_share_false`); the i.i.d. case is "all shift, no slope"
  (`kc_iid`).
* **Fiscal multipliers.** With a given real rate the equilibrium consumption set does not depend
  on balanced-budget spending and `M = 1` (`kc_fiscal_equilibrium_iff`,
  `kc_fiscal_multiplier`); with a static Phillips curve and a Taylor rule `0 < M < 1`
  (`kc_fiscal_multiplier_sticky`).
* **Forward guidance puzzle.** `c_t = v₀ᵀ E_t c_{t+T} - σ ∑ v₀ʲ E_t i_{t+j}` (`fg_iterate`); a
  cut at `t+T` raises `c_t` by `σ v₀ᵀ ε` (`fg_response`), increasing in `T` iff `κσ > 0`
  (`fg_effect_strictMono_iff`); a unit-coefficient Taylor rule is not the peg
  (`fg_unit_rule_response`, `fg_peg_ne_unit_rule`).
* **Supply shocks.** Under fixed prices and a money rule, hours are countercyclical and the output
  gap moves inversely with TFP (`ss_hours_strictAntiOn`, `ss_gap_strictAnti`); log utility fixes
  flexible-price hours (`ss_flex_labour_indep`).

The chapter has no liquidity-trap or neo-Fisherian content (the Notes on the Literature defer
liquidity traps to a later chapter). See [docs/source-map.md](docs/source-map.md) and
[docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ConsumptionFunction](BLBRANKCross/ConsumptionFunction.lean) | 17 | pp. 2–5: real-rate control, the log SDF, Euler equations, the IBC from the flow budget constraint, the consumption function and its recursive form, the MPC, the PE curve under AR(1) shocks |
| [KeynesianCross](BLBRANKCross/KeynesianCross.lean) | 20 | pp. 5–10: `ω`, `Ω_D`, `Ω`, `Ω_I`, the multiplier series, the corrected share `ω = Ω_I/Ω`, the i.i.d. case, fiscal multipliers |
| [ForwardGuidance](BLBRANKCross/ForwardGuidance.lean) | 12 | pp. 10–12: `v₀`, the `T`-step iteration, the forward-guidance effect and its monotonicity, the unit-coefficient rule versus the peg, peg indeterminacy |
| [SupplyShocks](BLBRANKCross/SupplyShocks.lean) | 9 | pp. 12–13: fixed flexible-price hours under log utility, the money-rule economy, countercyclical hours and the output gap |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
