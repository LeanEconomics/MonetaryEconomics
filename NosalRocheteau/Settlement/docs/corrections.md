# Corrections to the source

Places where Chapter 9 of Nosal and Rocheteau (2011), *Money, Payments, and Liquidity*, is false,
imprecise, or relies on an unstated hypothesis, and where the Lean statement departs from the
printed one. Each was found in the chapter survey (`notes-NosalRocheteau/survey_ch09.md`) or
during formalisation, and confirmed by formalisation. Lean names are relative to the namespace
`NosalRocheteau.Settlement`.

## Claims that are false as printed

| Where | Book says | Finding |
| --- | --- | --- |
| p. 250, appendix, re-expressed (9.28) | "`Δ = 0` if `φ2 > ρ̃φ1`; `Δ ∈ [0, 2M]` if `φ2 = ρ̃φ1`" | The conditions are `φ2 > φ1/ρ̃` and `φ2 = φ1/ρ̃` ((9.28) uses `(ρ*/ρ)φ1 = φ1/ρ̃`); as printed the identity with (9.19) fails and a genuine equilibrium for `u = 2√q, c = q` violates it. Corrected: `Default.corrected928_iff`; counterexamples `Default.printed928_ne_corrected`, `Default.printed_appendix_excludes_eqm`. |

## Gaps and missing hypotheses

| Where | Issue | Lean |
| --- | --- | --- |
| pp. 236, 241 | Uniqueness of the frictionless equilibrium is shown only for `u = 2√q, c = q`, but the `Δ > 0` argument of §9.3 uses it. It is an explicit hypothesis (H); it holds for `c = q`, `u' = q^(−η)`, `η ≠ 2`; at `η = 2` there is a continuum, and without (H) there is an equilibrium with `ρ = 1/3 < 1` and `Δ = 0`. | `Frictionless.crra_frictionlessUnique`, `Frictionless.crra_two_eqm_infinite`, `Frictions.delta_pos_needs_uniqueness` |
| p. 241 | `q^b < q* < q^m` is derived via (H); it holds in every equilibrium with `ρ < 1`. | `Frictions.qb_lt_qstar_lt_qm` |
| §9.3 | "Two types of equilibria": existence of a `ρ < 1` equilibrium when `α < δ` is never shown. Proved for `u = 2√q, c = q`, with uniqueness. | `Frictions.sqrtLinear_existsUnique_of_lt` |
| p. 245 | The list of equilibrium conditions omits the definition of `ϖ`; (9.26) is included, as in the appendix. | `Default.DefaultEqm` |
| p. 241 | `ϖ = 1` also at `ρ = (1−δ)α/(δ(1−α))`, the root the book uses on p. 241. | `Frictions.varpi_eq_one_iff`, `Frictions.varpi_rhoAut` |
