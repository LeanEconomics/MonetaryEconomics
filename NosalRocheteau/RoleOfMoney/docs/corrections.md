# Corrections to the source

Places where Chapter 3 of Nosal and Rocheteau (2011), *Money, Payments, and Liquidity*, is false,
imprecise, or relies on an unstated hypothesis, and where the Lean statement departs from the
printed one. Each was found in the chapter survey (`notes-NosalRocheteau/survey_ch03.md`) or
during formalisation, and confirmed by formalisation. Lean names are relative to the namespace
`NosalRocheteau.RoleOfMoney`.

## Claims that are false as printed

| Where | Book says | Finding |
| --- | --- | --- |
| p. 50, eq. (3.2) | the seller's continuation is `βV^b(m + d^am − d^pm)` | It is `βV^s(…)`. Corrected: `Mechanism.SellerBellman`, `Mechanism.sellerBellman_iff`; the printed equation fails: `Mechanism.printed_eq_3_2_fails`. |
| p. 49 | transfers `d^am` are in ℕ | The feasibility constraint `−m_s ≤ d^am` allows negative transfers: `d^am, d^pm ∈ ℤ`. `Mechanism.TransferFeasible`, `Mechanism.transferFeasible_neg`. |
| p. 55 | a solution of the bargaining problem cannot have `d < 0` | True only for `φ > 0`; at `φ = 0`, `(q, d) = (0, −1)` solves. Proved: `Decentralised.d_nonneg`; counterexample `Decentralised.isOffer_neg_phi_zero`. |
| p. 57, eq. (3.24) | sellers clearly choose `m' = 0` | Unique only for `φ > 0`; at `φ = 0` every `m'` is optimal. `Decentralised.seller_isMaxOn_iff`, `Decentralised.seller_isMaxOn_phi_zero`. |

## Missing hypotheses and gaps in the proofs

| Where | Issue | Lean |
| --- | --- | --- |
| p. 58 | Equilibrium is defined by (3.27)–(3.28) only (one unit against two and against none). They imply optimality over all of ℕ only because the objective is concave, which the book leaves implicit; for a non-concave objective they do not. | `Equilibrium.isStationaryEq_iff`; counterexample `Equilibrium.book_conditions_insufficient` |
| p. 59 | "Clear from figure 3.4": with `G(0) = G(1) = 0`, strict concavity gives `G(2) < 0`. | `Equilibrium.best_IF_decentralised` |

## Cosmetic

* p. 51: (3.5) is described as the buyer producing `y` "in the DM"; production of `y` is at night.
