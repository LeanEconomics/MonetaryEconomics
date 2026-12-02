# Corrections and departures

Bilbiie, *Heterogeneous Agent Macroeconomics*, manuscript Chapter 2. Page numbers are those of
the chapter PDF; each item was checked on the page image.

1. **`δβ` for `σβ` in the consumption function (p. 5).** The book prints
   `c_t = -δβ ∑ βⁱ E_t r_{t+i} + (1-β) ∑ βⁱ E_t y_{t+i}` and the recursive form
   `c_t = (1-β) y_t - δβ r_t + β E_t c_{t+1}`. Substituting the Euler equation
   `c_t = E_t c_{t+1} - σ r_t` (same page) into the IBC gives the coefficient `σβ`, as the PE
   curve on the same page has. Proved with `σβ`: `cf_consumption_function`,
   `cf_consumption_recursive`. The same slip on p. 11 ("the elasticity of intertemporal
   substitution δ") should read `σ`. The clash matters because `δ` is later the THANK
   discounting coefficient.

2. **`ω ≡ Ω_I/Ω_D` should be `ω = Ω_I/Ω` (p. 7).** The text's own words ("ω represents the
   indirect effect's share in the total equilibrium effect") and the algebra give
   `Ω_I = ω Ω`, so `ω = Ω_I/Ω` (`kc_OmegaI_eq`, `kc_omega_eq_share`). The printed ratio is
   `Ω_I/Ω_D = ω/(1-ω)` (`kc_OmegaI_div_OmegaD`), which equals `ω` only if `ω = 0`; for every
   `0 < β < 1`, `p < 1`, `σ ≠ 0` the printed identity fails (`kc_printed_share_false`).
   Counterexample: `β = 1/2`, `p = 0`, `σ = 1` give `ω = 1/2` but `Ω_I/Ω_D = 1`
   (`kc_printed_share_counterexample`).

3. **A peg is not "a Taylor rule with a unit coefficient on expected inflation" (p. 11).** The
   equation used, `c_t = v₀ E_t c_{t+1} - σ i_t`, treats `i_t` as exogenous (a peg). A rule
   `i_t = E_t π_{t+1} + ν_t` instead fixes the real rate at `ν_t` and gives
   `c_t = E_t c_{t+1} - σ ν_t`, coefficient one on `E_t c_{t+1}` (`fg_unit_rule_euler`); under it
   an announced cut `ε` at `t+T` raises `c_t` by `σ ε` at every horizon
   (`fg_unit_rule_response`), whereas under the peg the effect is `σ v₀ᵀ ε` (`fg_response`).
   These differ whenever `κσ > 0`, `T ≥ 1` (`fg_peg_ne_unit_rule`). The parenthesis should be
   dropped (the unit-coefficient rule is the fixed-real-rate case `κ = 0` of the formulas, p. 2).

4. **`v₀ > 1` stated as sufficient (p. 11).** The book says that when `v₀ > 1` the effect
   `v₀ʲ` is strictly increasing in `j`. Proved as an iff: for `σ, ε > 0`, `κ ≥ 0`, the effect
   `σ v₀ᵀ ε` is strictly increasing in `T` iff `κσ > 0` (`fg_effect_strictMono_iff`).

5. **The IBC (pp. 3–4) is stated at date 0 in present-value form.** The book's
   `E_t ∑ Q_{t,t+i} C_{t+i} ≤ E_t ∑ Q_{t,t+i} Y_{t+i}` is proved as
   `∑ E_0[D_t c_t] ≤ D_0 b_0 + ∑ E_0[D_t y_t]` with `D_t = Q_{0,t}` (the sum of expectations,
   date 0), from the flow constraint priced by the SDF and a nonnegative limit of discounted
   wealth (`cf_ibc_le`), with equality under the transversality condition (`cf_ibc_eq`). The
   book's display has no initial wealth (`b_0 = 0`).

6. **The log-linear IBC is taken as stated (p. 5).** Its derivation is "in the Appendix", which
   is not available; `∑ βⁱ E_t c_{t+i} = ∑ βⁱ E_t y_{t+i}` is a hypothesis of
   `cf_consumption_function`.

7. **The persistence guess is derived (p. 5).** The book posits `E_t c_{t+1} = p c_t`; it holds
   for the consumption function when income and the real rate are AR(1) with persistence
   `p ≤ 1` (`cf_pe_curve_ar1`).

8. **The fiscal multiplier with a given real rate (p. 10).** "The derivative of the PE curve with
   respect to government spending is zero" is proved as: the set of equilibrium consumption
   paths does not depend on balanced-budget spending (`kc_fiscal_equilibrium_iff`); with the
   persistence substitution, `c = -σ r/(1-p)` and `y = g - σ r/(1-p)`, so `M = 1`
   (`kc_fiscal_multiplier`, `kc_fiscal_multiplier_one`). Under a fixed real rate alone the
   Euler equation `c_t = E_t c_{t+1} - σ r_t` has a unit root, so `c` is not pinned down without
   such a selection.

9. **"With an NKPC the multiplier becomes smaller than one" (p. 10)** is stated without a model.
   It is proved in a specification of ours, the static Phillips curve `π = κ y` with the rule
   `i = φ π` and persistence `p`: `M = (1-p)/(1-p+σκ(φ-p)) ∈ (0, 1)` when `σκ > 0`, `φ > p`,
   `p < 1` (`kc_fiscal_multiplier_sticky`).

10. **Notation for `Ω_I` (p. 7).** `Ω_I ≡ dc_t/d(-r_t)|_{r_t = r̄}` (a derivative with respect
    to `-r` holding `r` fixed) is read as the effect through income, `ω Ω` (`kc_OmegaI_eq`).

11. **Typos.** p. 1 fn 1 "Bsed" → "Based" (author's typo list); p. 4 "labour an shares" → "and";
    p. 7 "represents he indirect" → "the"; p. 7 "Figure XX" → Figure 1; p. 10 "rate cute" →
    "rate cut", "change sin consumption" → "changes in"; p. 11 "When v₀ > 1." stray full stop.
