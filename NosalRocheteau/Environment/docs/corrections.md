# Corrections to the source

Places where Chapter 1 of Nosal and Rocheteau (2011), *Money, Payments, and Liquidity*, or the core
results Chapters 2–4 use, is false, imprecise, or relies on an unstated hypothesis, and where the
Lean statement departs from the printed one. Each was found in the chapter survey
(`notes-NosalRocheteau/survey_ch01.md`) and confirmed by formalisation. Lean names are relative to
the namespace `NosalRocheteau.Environment`.

## Claims that are false as printed

| Where | Book says | Finding |
| --- | --- | --- |
| p. 16, example utility | `u(q) = (q + b)^{1−a} − b^{1−a}` | The factor `1/(1 − a)` is missing: for `a > 1` the printed form is decreasing (`a = 2`, `b = 1`: `u(1) = −1/2 < u(0)`; `Examples.printed_not_strictMono`). The corrected form `((q+b)^{1−a} − b^{1−a})/(1−a)` is increasing (`Examples.correctedU_two_one`, `Examples.corrected_strictMono_a2`). |
| p. 16, "with `b > 0` but small" | the example satisfies the standing assumptions | With `b > 0`, `u'(0) = b^{−a}` is finite, against the book's own `u'(0) = ∞` (`Examples.corrected_not_inada_a2`, `Examples.corrected_not_inada_half`); only `b = 0`, `a ∈ (0, 1)` satisfies them (`Examples.correctedU_b_zero`, `Examples.powerPrefs`). |
| p. 18, firm reinterpretation | `c(q) = f(1) − f(1 − q)` with `f(0) = 0`, `f'(0) = ∞`, `f'(1) = 0` has the properties of a cost function | Not without `f` strictly increasing and strictly concave on `[0, 1]`: `f(x) = √x − 9x/2 + 2x²` meets the stated conditions but `c(3/4) = −1 < c(0)` (`Firm.counterexample_not_monotone`). With the added hypotheses: `Firm.FirmTech.firmCost_strictMonoOn`, `Firm.FirmTech.firmCost_strictConvexOn`. |

## Hypotheses the book leaves implicit

| Where | Missing | Lean |
| --- | --- | --- |
| Ch 3 (3.9)–(3.12), Ch 4 (4.1)–(4.4), CM linearity | That work in the CM is unbounded above. Nonnegativity of `x`, `y` changes nothing with linear utility (`CentralMarket.cmValuesNonneg_eq`); with `0 ≤ y ≤ ȳ`, `W(m) = φm + W(0)` needs the optimal holdings to be affordable (`CentralMarket.Wlab_eq`, `CentralMarket.Wlab_eq_of_interior`), and fails otherwise (`H = {0, 1}`, `φ = 1`, `βV(m') = 10m'`, `ȳ = 1/2`: `CentralMarket.Wlab_not_affine`). | `CentralMarket.W_money_linear` |
| Ch 3 (3.9)–(3.12) | Attainment of the supremum over money holdings. | `CentralMarket.exists_isMaxOn_nat`, `CentralMarket.exists_isMaxOn_Ici` |

## Statements made more precise

| Where | Book says | Finding |
| --- | --- | --- |
| p. 16 | "we assume that the utility for the buyer in the DM is bounded below"; "without loss of generality `u(0) = 0`" (twice) | Redundant: `u ≥ 0` on `[0, ∞)` follows from `u(0) = 0` and monotonicity (`Prefs.DMPrefs.u_nonneg`). |
| p. 16 and the examples of Ch 4, 9 | standing assumptions `c'' > 0`, `c'(0) = 0`, together with examples `c(q) = q` | Inconsistent: `c(q) = q` violates both (`Examples.sqrtLinear_not_slope_zero`). No result needs them, so they are the separate mixin `Prefs.DMPrefs.BookCost`, and the base structure `Prefs.DMPrefs` asks only for convexity of `c`. |
| Ch 2 appendix, p. 45 | the Nash solution from logarithmic first-order conditions | These cover only `θ ∈ (0, 1)`. The solution `q = q*`, payment `(1−θ)u(q*) + θc(q*)` holds and is unique for every `θ ∈ [0, 1]`, by surplus splitting (`Bargaining.split_le_and_eq_iff`, `Bargaining.nashProduct_eq_max_iff`, `Bargaining.nash_existsUnique`). |
| Ch 3 (3.27)–(3.28), p. 57 | only the comparisons with one unit more and one unit less | Sufficient over all of ℕ because the objective is concave (`DiscreteConcave.isMax_iff`, `DiscreteConcave.discConcave_of_concaveOn`). |
| p. 17 | the example "approaches CRRA as `b → 0`" | Not formalised: for `a > 1` the normalised form diverges (`b^{1−a}/(a−1) → ∞`), so the statement holds only up to an additive constant. |
