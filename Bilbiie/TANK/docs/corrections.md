# Corrections and departures

Bilbiie, *Heterogeneous Agent Macroeconomics*, manuscript Chapter 3. Page numbers are those of
the chapter PDF; items 2, 3, 5, 6 and 7 were checked on the page images (pp. 9, 12, 17), the
others on the text layer, which is reliable for words.

## Errors and imprecisions

1. **Profits are countercyclical, not procyclical (p. 3).** The book: "As real wages are
   procyclical in the model, profits will be procyclical". With `d = -w` and
   `w = (ϕ+σ⁻¹)c`, `d = -(ϕ+σ⁻¹)c`, whose coefficient is negative for `ϕ ≥ 0`, `σ > 0`:
   profits fall when consumption rises (`ad_profits_countercyclical`). (Author's typos list:
   confirmed.)

2. **`ω` is not "literally identical" to `λχ` (p. 12).** For `p = 0`,
   `ω = 1 - β(1-λχ) = λχ + (1-β)(1-λχ)` (`nkc_omega_iid`). It equals `λχ` iff `β = 1` or
   `λχ = 1` (`nkc_omega_iid_eq_iff`), so for every `β < 1`, `λχ < 1` it strictly exceeds
   `λχ`. What is true is the limit `ω → λχ` as `β → 1` (`nkc_omega_iid_tendsto`).

3. **"Increasing in `λ` regardless of the value of `χ`" (p. 12).** `ω` depends on `(λ, χ)` only
   through `λχ` and is strictly increasing in it (`nkc_peSlope_sub`, `nkc_peSlope_lt_iff`,
   for `β(1-p) > 0`). Holding `χ` fixed, `ω` rises with `λ` iff `χ > 0`
   (`nkc_indirect_share_fixed_chi`; likewise `ω_TANK > ω_RANK` iff `χ > 0`,
   `nkc_more_ge_than_rank`); `χ ≤ 0` is possible (`ad_chi_neg_example`). Counterexample:
   `β = 1/2`, `p = 0`, fixed `χ = -1` (attained by `ϕ = 2`, `τ^D = 1`, `λ = 1/2`): `ω = 1/2`
   at `λ = 0` and `ω = 1/4` at `λ = 1/2` (`nkc_indirect_share_counterexample`). Holding the
   primitive `τ^D` fixed instead, `λχ = λ(1+ϕ) - ϕτ^D` (`core_lam_mul_chi`) and `ω` rises with
   `λ` for every `ϕ ≥ 0` (`nkc_indirect_share_fixed_tau`), so the claim is true at fixed `τ^D`.
   The summary (pp. 22–23) repeats "regardless"; same qualification.

4. **Which primitive is held fixed in `∂Ω/∂λ` (p. 11).** "This effect is increasing in `λ`
   when `χ > 1`" is the fixed-`χ` statement: `∂Ω/∂λ = σ(χ-1)/((1-p)(1-λχ)²)`
   (`nkc_totalEffect_hasDerivAt_fixed_chi`, `nkc_totalEffect_lt_iff_fixed_chi`). Holding `τ^D`
   fixed, `∂Ω/∂λ = σϕ(1-τ^D)/((1-p)(1+ϕτ^D-λ(1+ϕ))²)` (`nkc_fixed_tau_hasDerivAt`), so
   `sign(∂Ω/∂λ) = sign(1-τ^D)` (`nkc_fixed_tau_sign`, `nkc_fixed_tau_lt_iff`): `Ω` can rise
   with `λ` while `χ < 1` (dampening relative to RANK). Instance: `ϕ = 1`, `τ^D = 9/10`,
   `χ(3/5) = 1/2`, `χ(7/10) = 5/7`, yet `Ω(3/5) < Ω(7/10)` (`nkc_fixed_tau_example`). The
   level comparison "amplification iff `χ > 1`" is correct (`nkc_amplification_iff`). Not an
   error, but a statement that depends on the primitive held fixed.

5. **`λ̃` for `λ` (p. 9).** Eq. (2) prints the wedge `λ(γ_t - E_t γ_{t+1})`; the next sentence
   calls it `λ̃(γ_t - E_t γ_{t+1})`. The coefficient is `λ` (`eq_3_2`, which holds with no
   condition on `λ`, `χ` or on what determines `γ`); `λ̃` is a Ch 4 object.

6. **`Ω_Transfer` "still increasing in `λ` provided that taxation is progressive (`α < λ`)"
   (p. 17).** With `χ`, `α` fixed, `Ω_Transfer = ζ(λ-α)/(1-λχ)` (`fm_transfer_eq`) and
   `∂Ω_Transfer/∂λ = ζ(1-αχ)/(1-λχ)²` (`fm_transfer_hasDerivAt`): the sign is that of
   `ζ(1-αχ)` (`fm_transfer_lt_iff`), unrelated to `α < λ`. In the dampening case with
   `0 ≤ χ < 1` and `α < 1` (e.g. `α < λ < 1`) it is increasing
   (`fm_transfer_increasing_dampening`), but not for every `χ < 1`: with `ζ = 1/2`, `χ = -1`,
   `α = -2` (progressive at both points), `Ω_Transfer` falls from `9/10` at `λ = 1/4` to `5/6`
   at `λ = 1/2` (`fm_transfer_counterexample`).

7. **PE-curve shift claims (p. 17).** "χ also increases the shift of the PE curve provided that
   χ > 1" and "a decrease in α increases the shift of the PE curve provided that the transfer
   is progressive (α < λ)": the shift per unit of spending of persistence `p`,
   `βλζ(χ - α/λ)(1-p)`, is strictly increasing in `χ` for every `χ`
   (`fm_pe_shift_strictMono_chi`) and strictly decreasing in `α` for every `α`
   (`fm_pe_shift_strictAnti_alpha`), whenever `βλζ(1-p) > 0`. The provisos are the conditions
   for the shift to exceed its RANK/uniform-tax value, not for the monotonicity.

8. **"In the TANK model, this reduces the multiplier" (p. 18), made precise.** With persistent
   spending and an active rule (`p(1-λ)σκ(φ-1) > 0`), `D > 0`, `λχ < 1`, `ζ > 0`, the sticky-price
   consumption multiplier is below its fixed-rate value `ζ(λχ-α)/(1-λχ)` iff `α < 1`
   (`sp_reduces_iff`): the difference is `p(1-λ)σκ(φ-1)ζ(1-α)/((1-λχ)D)`. For the usual tax
   shares `α < 1` the book's statement holds.

9. **Forward guidance "still a puzzle" (p. 19).** True in the maintained region `λχ < 1`
   (`tfg_puzzle`: the effect `a(1+κa)ᵀε` grows with `T` iff `κa > 0`). With inverted logic
   (`λχ > 1`) and `-1 < κa < 0` the size of the effect falls with the horizon
   (`tfg_inverted_decay`). A qualification, not an error.

## Departures (not errors)

10. **`ϕ = 0` (p. 5).** The book divides by `ϕ` to derive `c^H = χy`; `ad_cH_eq_chi` needs only
    `ϕ + σ⁻¹ ≠ 0` and so covers the Campbell–Mankiw case `ϕ = 0` of p. 8. Likewise
    `ζ` is defined as `ϕ/(ϕ + σ⁻¹)` (`zeta`), equal to the book's `1/(1+(ϕσ)⁻¹)` for `ϕσ ≠ 0`
    (`core_zeta_eq`).
11. **`λ(χ - α/λ)` written `λχ - α`** in `fiscalTerm`, `spG` (equal for `λ ≠ 0`,
    `fm_multiplier_eq`), so that the RANK case `λ = 0` is defined.
12. **Inverted Taylor principle (p. 13).** Stated in the book without derivation (citing
    Bilbiie 2008); derived here from the model of pp. 18–19 by the Cochrane project's scalar
    determinacy theorem (`sp_determinate_iff`, `sp_inverted_taylor_principle`). With a static
    Phillips curve, determinacy also bounds `φ` on the other side: `1 < φ < 1 + 2/(aκ)` when
    `λχ < 1` (`sp_taylor_principle`), `1 + 2/(aκ) < φ < 1` when `λχ > 1`.
13. **Missing appendix (p. 11, fn 6).** The PE-curve derivation "in the Appendix" is done in
    `core_pe_curve` from the saver consumption function, aggregation, and hand-to-mouth
    consumption today and in expectation tomorrow.
14. **Not formalised:** Table 1's log-linearisation and the steady state (`D = 0`), the
    Bilbiie–Straub estimation and Great-Inflation narrative (pp. 13–14), the literature notes
    (pp. 19–22). The task's "paradox of thrift" does not occur in the Ch 3 text.

## Typos (text layer)

- Footnote 1 (p. 1): "Bsed" → "Based" (author's list: confirmed).
- p. 5 heading "Deriving AggregateD Demand"; "the budget constrained for households" →
  "constraint".
- p. 7 "would cause them to incur a fall profit income" → "a fall in profit income".
- p. 8 "consumption demand form H households" → "from".
- p. 12 "Notice tht since" → "that"; "we can see the the indirect" → "the" (author's list:
  both confirmed).
- p. 13 "the income of hand-to -mouth"; "As shown y the Euler equation,this" → "by …, this";
  "a rise in the real interest leads" → "interest rate"; "lateer" → "later"; "ore reasonable"
  → "more reasonable".
- p. 14 "fiscal multiplies" → "multipliers"; "lower case variable denote" → "variables".
- p. 15 "Replacing the the labour" → "the".
- p. 16 "consumption is uncharged" → "unchanged"; "The first potion" → "portion".
- p. 17 "χ > 1. hence," → "Hence"; "χ > 1.The degree" (space); "A decreases in α" → "decrease".
- p. 18 "expected inflation.As" (space); "consumption demand , causing" (space).
- p. 20 "was is fact" → "was in fact"; "oeprational" → "operational"; "renderd" → "rendered";
  "deficit-fianancing" → "deficit-financing"; "ful lshare" → "full share".
- p. 21 "environement" → "environment"; "liqudity" → "liquidity"; fn 9 "Pariticipation" →
  "Participation".
- p. 22 "deliverig" → "delivering".
- p. 25 reference "Andr Meier, Gernot J. Mller" → "André Meier, Gernot J. Müller" (encoding).
