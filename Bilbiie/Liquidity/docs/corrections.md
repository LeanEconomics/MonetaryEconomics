# Corrections and departures

Bilbiie, *Heterogeneous Agent Macroeconomics*, manuscript Chapter 5. Page numbers are those of
the chapter PDF; items 1, 4, 6 and 11 were checked on the page images (pp. 4, 5, 8, 9, 11, 13),
the others on the text layer and by algebra.

## Errors and imprecisions

1. **Middle display of the steady-state Euler equation (p. 4).** The book:
   `1 = βR[s + (1-s)/(1-λ)·(Y^S - λ[((1-s)/λ - 1)R + 1]B - λY^H)/(Y^H + [((1-s)/λ - 1)R + 1]B)]`.
   Goods-market clearing `(1-λ)Y^S = Y - λY^H` puts `Y`, not `Y^S`, in the numerator
   (`bd_euler_middle`); the next display (`bd_euler_rearranged`) is right. With `Y^S` the bracket
   differs from the true one whenever `s ≠ 1`, `0 < λ < 1`, `C^H ≠ 0` and `Y^S ≠ Y^H`
   (`bd_euler_middle_printed_ne`). Not in the survey.

2. **"Increasing convex function in the real interest rate" (p. 5).** No domain is given, and the
   formula has a pole at `R = 1/(1 - (1-s)/λ)` and is negative at low `R` (`B(1) ≈ -0.22` for the
   Figure 1 parameters). Proved: `B` is strictly increasing and convex on every interval
   `[R₀, R₁]` with `R₀ > 0`, nonnegative demand at `R₀`, `1 - (1 - (1-s)/λ)R₁ > 0` and
   `(1-λ) - (s-λ)βR₁ > 0`, when `1-s ≤ λ < s < 1` (`bd_strictMonoOn`, `bd_convexOn`); the Figure 1
   parameters satisfy these on `[β⁻¹, 1.04]` (`bd_fig1_instance`).

3. **Positive liquidity demand iff (1) (p. 6).** True at `R = β⁻¹` only with steady-state
   inequality `Γ > 1` (`eq_5_1`); under (1), `B̄ > 0` iff `Γ > 1` (`bd_bar_pos_iff_gamma`), and
   `B̄ = 0` at `Γ = 1` (`bd_bar_zero`).

4. **Oscillating liquidity demand (p. 8).** Printed:
   `b_{t+1} = (ŷ^S_t - E_tŷ^H_{t+1})/(2(1+β⁻¹)) + σ(i_t - E_tπ_{t+1})/(1(1+β⁻¹))`. Solving
   `ŷ^S_t - 2b_{t+1} = E_tŷ^H_{t+1} + 2β⁻¹b_{t+1} - σr_t` gives `2(1+β⁻¹)` in both denominators
   (`os_liquidity_demand`); the printed value differs whenever `σr_t ≠ 0` (`os_printed_false`).

5. **`s = 0` implies `λ = 1/2` (p. 8).** Only with `h = 0` (the Ch 4 `mk_s_zero_eq_half_iff`), as
   already noted for Ch 4.

6. **Calibration of oscillating THANK (p. 9).** "Setting `β = 0.95` and `χ = 1.47` allows us to
   match … impact iMPC of 0.55, as well as `∂c_{T+1}/∂ŷ_T = 0.15`." The printed formulas give
   `3853/7800 ≈ 0.494` and `53/390 ≈ 0.136` (`os_calib_values`). For `χ ≥ 0` and `0 < β ≤ 1` the
   impact iMPC is at most `1/(1+β)` (`os_impact_le`), `≈ 0.513` at `β = 0.95`, so no `χ ≥ 0`
   gives 0.55 (`os_calib_impossible`), and no `χ` at all gives both 0.55 and 0.15
   (`os_calib_pair_impossible`).

7. **Eq. (3) (p. 10).** Printed without the real-rate term: it is the equation at `r_t = 0` (the
   partial equilibrium of the iMPCs). `eq_5_3` carries `-σ(1-λ)/s·r_t`.

8. **Stability (p. 10).** "with `0 < x_b < 1` as required by stability whenever
   `β > 1 - (1-s)/λ`": proved as an iff for `0 < s < 1`, `0 < λ < 1`, `β > 0`
   (`dd_xb_stable_iff`); the roots are always real (`dd_disc_nonneg`).

9. **The proposition (p. 10).** Printed "Proposition :" with no number and no header; it is
   formalised as `eq_5_6` (part (i)) and `im_chi_before`, `im_chi_after` (part (ii)). Formula (6)
   is correct as printed (`eq_5_6`, `eq_5_6_thank`).

10. **Part (ii) of the proposition (p. 11).** "increasing with `χ` when `t < T` and decreasing
    with `χ` when `t ≥ T > 0` (keeping fixed the time-0 contemporaneous MPC `dc_0/dŷ_0`)". For
    `t < T` and for `t > T` the monotonicity holds without any compensation (`im_chi_before`,
    `im_chi_after`, using `(1-s) - λ(1-βx_b) > 0` under (1), `dd_v_pos`). At `t = T` it fails
    without compensation: at `β = s = 1/2`, `λ = 2/5` (`x_b = 1/2`, `im_example_xb`) and `T = 1`,
    `dc_1/dŷ_1` is `29/80` at `χ = 1` and `31/80` at `χ = 3/2` (`im_chi_at_false`). The book
    does not say which parameter adjusts to keep `dc_0/dŷ_0` fixed, so the compensated claim at
    `t = T` is not formalised.

11. **The `χ = 1` iMPCs (p. 11).** Printed:
    `∂c_0/∂ŷ_0 = 1 - (1-λ)/s + (1-λ)/s·(1-βx_b)(1-x_b)/(1-βx_b²)`. (6) at `t = T = 0`, `δ = 1`
    gives `1 - (1-λ)/s·βx_b` (`im_chi_one`); the two differ by
    `(1-λ)/s·(1-βx_b)²x_b/(1-βx_b²) ≠ 0` (`im_chi_one_printed_ne`). Example: `β = s = 1/2`,
    `λ = 2/5`: printed `11/35`, true `7/10` (`im_chi_one_printed_example`). The `t ≥ 1` values
    `(1-λ)/s(1-βx_b)x_b^t` are right (`im_chi_one`).

12. **Figure reference (p. 11).** "Figure 1 plots the iMPCs for THANK" refers to Figure 2.

13. **Aggregate Euler equation with debt (p. 13).** Not derived in the book. Derived here with
    uniform lump-sum taxes `τ_t = β⁻¹b_t - b_{t+1}` and the p. 7 budgets (`dr_agg_euler`):
    the coefficients are `β⁻¹(1-λ-s)/(1-λχ)` on `b_t`, `[λ + β⁻¹(1-λ-s)²/λ]/(1-λχ)` on
    `b_{t+1}` and `(1-λ-s)/(1-λχ)` on `E_tb_{t+2}`. The printed equation is exactly this one
    for gross-of-interest debt `b̂_t = β⁻¹b_t` (`dr_printed_rescaled`); in the p. 7 notation its
    `b_t` coefficient is wrong whenever `λ + s ≠ 1` and `β ≠ 1` (`dr_printed_ne`). This confirms
    the survey's moderate-confidence item.

14. **Determinacy under the debt quantity rule (pp. 13–14).** Asserted without derivation
    ("can be shown to be the same as … (1)"); the rule is printed `b^N_{T+1} ≡ b_{T+1} = 0`.
    Derived here under the reading `b_{t+1} = -νp_t` (`ν > 0` the debt ratio at which the rule
    is linearised), a peg and the static Phillips curve: the price level obeys
    `A₂E_tp_{t+1} - A₁p_t + A₀p_{t-1} = 0` (`dr_price_eq`) whose characteristic polynomial at one
    is `-κν(1-s)(β - 1 + (1-s)/λ)/((1-λχ)βA₂)` (`dr_coef_sum`, `dr_char_one`). With `A₂ > 0` and
    `A₀ > 0` (true for small `ν` whenever `v₀ > 0`) the roots form a saddle iff (1)
    (`dr_saddle_iff`), and the price level is then determinate (`dr_determinate`), also with
    countercyclical inequality (`dr_instance`: `χ = 3/2`, `v₀ = 17/10`). Without the debt rule
    one is a root (`dr_nu_zero`). The sign conditions are needed: without them the root count
    can change, so "the condition for determinacy is (1)" is not unconditional.

15. **Figure 1 caption (p. 5).** The caption names the inequality parameter `μ`; the text calls
    it `Γ`. (The survey also notes, with low confidence, that the plotted curve lies above the
    formula's values; figures are not formalised.)

16. **Eq. (4) and (5) (p. 10).** Printed without expectations; formalised with `E_t` (the
    perfect-foresight case is `E_t` = identity).

## Typos (not formalised)

* fn 1: "Bsed" for "Based" (the author's typo list).
* p. 6: "detemrinacy"; p. 8: "ocillating"; p. 5: "Ths"; Figure 1: "Stead-state"; p. 14:
  "qith"; p. 9: "increases,households".
