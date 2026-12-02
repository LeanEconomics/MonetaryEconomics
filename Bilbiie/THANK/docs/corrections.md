# Corrections and departures

Bilbiie, *Heterogeneous Agent Macroeconomics*, manuscript Chapter 4. Page numbers are those of
the chapter PDF; items 1, 2, 3, 4 and 6 were checked on the page images (pp. 4, 5, 7, 10), the
others on the text layer, which is reliable for words.

## Errors and imprecisions

1. **Rescaled saver bond flow (p. 4, twice).** The book: `B^S_{t+1} = sZ^S_{t+1} +
   (1-s)λZ^H_{t+1}` (also in the family problem). Dividing `(1-λ)B^S = s(1-λ)Z^S + (1-h)λZ^H`
   by `1-λ` and using `λ(1-h) = (1-λ)(1-s)` gives `B^S = sZ^S + (1-s)Z^H`
   (`mk_balance`, `mk_bond_rescale_S`). Counterexample: `s = h = 1/2` (`λ = 1/2`), `Z^S = 0`,
   `Z^H = 1`: the flow gives `B^S = 1/2`, the printed formula `1/4` (`mk_bond_printed_false`).

2. **H complementary slackness (p. 5).** The book: `0 = Z^H_{t+1}[U'(C^S_t) - βE_t{R_{t+1}
   [(1-h)U'(C^S_{t+1}) + hU'(C^H_{t+1})]}]`. The marginal cost of H saving is `U'(C^H_t)`
   (`fh_kt_htm`). Counterexample: log utility, `λ = s = h = β = 1/2`, linear continuation value,
   `X^S = 1/2`, `X^H = 2`: `Z^S = 0` and `Z^H = 1` are optimal, but the printed condition is
   `1·(2 - 1) ≠ 0` (`fh_printed_htm_false`).

3. **The derivative of the conditional variance (p. 7).** Printed:
   `d(var)/dY = (1-s)/Y {(-s_Y/(1-s))(2s-1)(ln Γ)² + (Γ_Y Y/Γ) s ln(Γ)²}`. The true derivative is
   `s_Y(1-2s)(ln Γ)² + s(1-s)·2 ln Γ·Γ_Y/Γ` (`rk_hasDerivAt`), i.e.
   `(1-s)/Y {(-s_Y Y/(1-s))(2s-1)(ln Γ)² + (Γ_Y Y/Γ) s·2 ln Γ}` (`rk_bracket`). Two defects:
   (a) the inequality term must be `2 ln Γ = ln(Γ²)` (`rk_two_log`); read as `(ln Γ)²`, the
   notation of the first term, it is wrong: with `s ≡ 1/2`, `Γ(Y) = Y`, at `Y = e` the derivative
   is `1/(2e)` and the printed formula gives `1/(4e)` (`rk_printed_ineq_false`); (b) the
   pure-risk term misses a factor `Y` (the elasticity `s_Y Y/(1-s)` of p. 12): with
   `s(Y) = Y/8`, `Γ ≡ e`, at `Y = 2` the derivative is `1/16`, the printed formula `1/32`
   (`rk_printed_risk_false`). The survey found (a) but not (b).

4. **"When inequality is acyclical `Γ_Y = 1`" (p. 7).** Acyclical inequality is `Γ_Y = 0`, which
   leaves only the pure-risk term (`rk_acyclical`); at `Γ_Y = 1` the inequality term does not
   vanish (`rk_gammaY_one_false`).

5. **"No income risk when `s = 0` … stationary mass `λ = 1/2`" (p. 7; also p. 9, "When `s = 0`
   and `λ`, the", where `= 1/2` is lost).** At `s = 0`, `λ = 1/(2-h)`, which is `1/2` iff
   `h = 0` (`mk_s_zero`, `mk_s_zero_eq_half_iff`); oscillating THANK is `s = h = 0`
   (`mk_oscillating`).

6. **Oscillating-THANK Euler equation (p. 10).** Printed `c_t = χ/(1-χ) E_t c_{t+1} -
   σ/(2-χ)`. The coefficient is `χ/(2-χ)` (as the next display says) and `r_t` is missing:
   `c_t = χ/(2-χ) E_t c_{t+1} - σ/(2-χ) r_t` (`ae_oscillating_euler`); `χ/(1-χ) ≠ χ/(2-χ)` for
   `χ ∉ {0, 1, 2}` (`ae_oscillating_printed_false`).

7. **Table 2 (p. 11).** The caption defines `Ω^F_1` twice; the second is `Ω^F_20`. Also "The
   vterm" (p. 12). MNS row: under the reading `Ω^F_T/Ω* = (1-λ)/(1-λχ)·δ^T` (the
   fixed-real-rate response of p. 23 relative to RANK's `σ`), the printed implied parameters
   `χ = 0.3`, `λ = 0.21`, `1-s = 0.04` give `0.818` at `T = 1` (printed 0.8,
   `ae_table2_mns_one`) but `0.460` at `T = 20` (printed 0.4, `ae_table2_mns_twenty`): the
   calibration does not reproduce the second target under this reading (the book does not state
   its mapping; low confidence that 0.4 is a slip rather than a different mapping). KMV TANK row:
   `(1-λ)/(1-λχ) = 1.5005` (`ae_table2_kmv_tank`), as printed. The KMV THANK row cannot be
   checked without the shock persistence.

8. **"Sufficient countercyclical inequality" (p. 24).** The cure of the forward-guidance puzzle
   needs procyclical inequality: `v₀ < 1` implies `χ < 1 - σκ(1-λ)/(1-s) ≤ 1`
   (`cz_cure_needs_procyclical`); countercyclical inequality `χ ≥ 1` never cures it
   (`cz_catch22`). The sentence should read "sufficiently procyclical inequality".

9. **The forward-guidance cure condition is necessary and sufficient (p. 23).** The book calls
   `1-s > 0` and `χ < 1 - σκ(1-λ)/(1-s)` "sufficient conditions"; for `s ≤ 1`, `λ < 1`,
   `λχ < 1`, `σκ ≥ 0` they are equivalent to `v₀ < 1` (`cz_v0_lt_one_iff`), and `v₀ < 1` is
   equivalent to the response falling with the horizon (`cz_strictAnti_iff`).

10. **Price-level targeting is determinate for every `φ_p > 0` (p. 28).** The book: "With
    `v₀ ≥ 1`, `φ_p > 1` is sufficient". The characteristic polynomial of the second-order
    equation is positive at `0` (`v₀⁻¹`) and negative at `1` (`-v₀⁻¹aφ_pκ`)
    (`pl_char_values`), so its roots straddle one (`pl_roots`) and the equilibrium is determinate
    for every `φ_p > 0` and every `v₀ > 0` (`pl_plt_determinate`).

11. **Eq. (3) (p. 25): `⟹` is `⟺`.** Given `1 - η > 0`, the two conditions are equivalent to
    `η` lying in the interval (`cz_resolved_iff`, with `cz_eq3_conditions`).

12. **Notation.** `θ` for `σ` on pp. 20–23 (never defined). Fn 8 (p. 20): "`δ̃ ≡ δ + η`" clashes
    with `δ̃` of p. 12, where the coefficient is `δ̃ + η`. P. 13: "the η in the TANK model" means
    THANK. P. 14: eq. (1) is printed with `δ` where the general model has `δ̃` (`eq_4_1` is stated
    for any coefficient). P. 15: "when transition probabilities are constant, `s'(Y)`" means
    `s'(Y) = 0`; p. 16: "not on average `Γ - 1`" means `Γ ≠ 1`. P. 20: "Determinacy requires that
    the coefficient … is less than one" — in absolute value (`dt_determinate_iff`); the HANK
    Taylor principle is the exact condition for `δ + κa ≥ 0` (`dt_hank_taylor_iff`).

13. **Typos (no formal content).** p. 3 "maxmizing", "allhouseholds", "2 the households",
    "be be used"; p. 5 "due, for example, due to"; p. 7 "cyclicaility", "aggragte", "in come";
    p. 12 "the vary"; p. 14 "do not fave"; p. 15 "consmption", "serves at", "approximatix";
    p. 16 "measurment"; p. 20 "dampnening", "dterminacy"; p. 21 "household swill",
    "contradicts the contradicts", "Figure XX"; p. 24 "tot he"; p. 25 "becoming constraint",
    "Withi"; p. 26 "timeinequality", "i line"; p. 28 "has is", "convering"; fn 1 "Bsed".

## Departures (formalisation choices)

* **Cyclical-risk Euler (pp. 12–13).** Stated without derivation (Bilbiie 2024, appendix not
  available): `s̃`, `δ̃`, `η` are definitions (`sTilde`, `deltaTilde`, `eta`) in `G = Γ^{1/σ}`,
  and their identities and signs are proved. Eq. (2) is derived at `Γ = 1` only (`eq_4_2`).
* **Conditional variance (pp. 6–7).** Derived from the two-point distribution (the appendix of
  Bilbiie 2018 is not available).
* **Family head (pp. 4–5).** The Kuhn–Tucker conditions are derived for each saving choice given
  a differentiable expected continuation value `W̄` whose marginal values are the envelope
  expressions (hypotheses); the dynamic program itself is not formalised.
* **Log-linearisation (p. 8).** Done as the first-order condition of the Euler residual along a
  one-dimensional perturbation around the symmetric steady state (`rk_euler_loglin_iff`).
* **PE curve (p. 10).** Derived from a THANK saver consumption function with the self-insurance
  continuation `s c^S_{t+1} + (1-s) c^H_{t+1}` (`ae_pe_curve`); the book gives no derivation.
* **Price-level targeting (p. 28).** Prices are indexed so that `p 0` is the initial
  (predetermined) price level; a rule shock `u` is added (the book has `u = 0`) for the
  forward-guidance statement, which is proved for the quasi-difference `p_t - μ₁p_{t-1}`
  (`pl_fg_response`, `pl_fg_decay`).
* **Cyclical-risk cure (pp. 24–25).** "The coefficient on expected consumption is less than one"
  is formalised at fixed prices (`δ̃ + η < 1`, `cz_risk_cure_iff`); with a Phillips curve add `κa`.
