# Proposal: Nosal and Rocheteau, *Money, Payments, and Liquidity*, in Lean

**Source.** Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*, MIT Press, 2011
(382 pp.), `~/Dropbox/Papers_and_Textbooks/Various Textbooks/ToFormalize/Nosal & Rocheteau - Money
Payments and Liquidity.pdf`. PDF page = book page + 13. Introduction and 12 chapters; appendices to
Ch 2, 4, 5, 7, 8, 9, 11. Citations give book page and equation number.

**Character.** New Monetarist theory in one environment (Ch 1): alternating decentralised pairwise
meetings (DM) with bargaining and a centralised competitive market (CM) with quasi-linear
preferences. **No labelled propositions**: results are prose claims ("one can show that…") around
numbered equations (k.n), so every target below is a prose claim turned into a precise statement.
The mathematics is one-dimensional calculus with concave/convex primitives (`u`, `c`, `c⁻¹`, Inada
limits), KKT problems with a kink at `q*`, bargaining solutions with a liquidity constraint,
existence and uniqueness of steady states by monotonicity and the intermediate value theorem,
implicit-function comparative statics, scalar difference equations (cycles, sunspots), one
signalling game with the intuitive criterion (Ch 7), and a finite continuous-time Markov valuation
(Ch 12). No measure theory beyond integrals against a distribution `F` (Ch 5, 8, 12).

**Surveys.** On 2026-12-08 four agents read every chapter against the page images. Notes:
`../notes-NosalRocheteau/survey_chNN.md`, `summary.tsv`, check scripts in `scratch/`, the brief.
They estimate **≈ 500 new theorems** (expect 1000–1400 by the earlier ratios) and found **≈ 25
printed errors and ≈ 15 claims false or missing a hypothesis**, each checked on the page image and
by algebra or a script (§3).

**Target.** `LeanEconomics/MonetaryEconomics`, a new folder `NosalRocheteau/` next to `Gali/`,
`Woodford/`, `Cochrane/`, `Bilbiie/` (decision 1).

Status: decisions settled by the user 2026-12-08 ("Yes, as proposed": every §4 item as proposed); Phase 0 done 2026-12-08 (branch `nr-scaffold`, worktree `~/.cache/lean-builds/worktrees/MonetaryEconomics-nr`). Projects done: 1 (Environment, 181 theorems), 4 (MoneyInEquilibrium, 586 theorems), 2 (PureCredit, 214 theorems, 2026-12-09), 3 (RoleOfMoney, 99 theorems, 2026-12-09), 5 (PropertiesOfMoney, 344 theorems, 2026-12-09), 6 (OptimumQuantity, 247 theorems, 2026-12-09), 7 (InformationInflation, 390 theorems, 2026-12-09), 8 (MoneyCredit, 288 theorems, 2026-12-09), 9 (Settlement, 136 theorems, 2026-12-09), 10 (CompetingMedia, 242 theorems, 2026-12-09), 11 (AssetPrices, 343 theorems, 2026-12-09), 12 (OTCMarkets, 202 theorems, 2026-12-09). ALL TWELVE PROJECTS DONE (2026-12-09).

---

## 1. Layout and conventions

As for the earlier books: one Lean 4 / Mathlib v4.34.0 project per chapter, each with a README
library map, `docs/source-map.md`, `docs/corrections.md`, `proof-manifest.json`, the
`scripts/verify.py` audit, one CI line and a root README row. Every numbered equation and precise
prose claim is in the source map, formalised or listed with the reason; corrections get the
corrected statement and, where the printed one is false, a Lean counterexample; no hypothesis
structure without a proved instance. Depend, do not copy, within the book (Lake path requires on
the two core projects, as Bilbiie depends on its Ch 3 core); copy, never import, from other
repositories. ONE shared Mathlib; commits only after `verify.py` passes; never pushed by the
assistant; one Lean process at a time.

---

## 2. Projects

| Ch | Project | Content | Est. | Difficulty | Main reuse | Main obstacle |
| ---: | --- | --- | ---: | --- | --- | --- |
| 0 | — | Introduction: double coincidence, history; narrative | 0 | — | — | README paragraph only |
| 1 | `Environment` | **Core A.** Preferences with assumption (A) (`u, c` on `[0,∞)`, `u(0)=c(0)=0`, Inada as limits, smoothness as a separate mixin); `q*`, `q̂(k)`, `c/u` increasing, `u∘c⁻¹` strictly concave; β, σ, r and `σ/(r+σ)` algebra; stationary values; allocation sets `{c(q) ≤ y ≤ k·u(q)}`; CM linearity `W(m) = φm + W(0)`; firm reinterpretation | 20 | low–medium | Mathlib convexity (`StrictConvexOn.secant_strict_mono`, `OrderIso.concaveOn_symm`) | domain encoding and boundary conditions, inherited by every chapter |
| 2 | `PureCredit` | Credit with commitment, default, public record keeping, reputation: incentive-feasible sets `A^C, A^P, A^PR, A^R`, efficiency conditions, Nash split, threshold `β̄(σ)`, borrowing limit, `W*(σ)` non-monotone, optimal σ binds | 40 | low–medium (optimal σ medium) | core A; optional bridge to the O&R weighted Nash solution | game level: one-shot-deviation inequalities as definitions (decision 6) |
| 3 | `RoleOfMoney` | Money is memory: indivisible money, `A^M ⊋ {(0,0)}`, `A^M = A^PR`; buyer spends all; `g(m)` strictly concave on ℕ, maximisers in `{⌊m*⌋, ⌊m*⌋+1}`; stationary equilibrium iff (3.27)–(3.28); `q*` iff (3.29) | 25 | medium | core A, Ch 2 `A^PR` | CM supremum over ℕ with attainment; discrete concavity |
| 4 | `MoneyInEquilibrium` | **Core B.** Divisible money: one interface "real balances `z` ↦ terms of trade `(q(z), d(z))`, buyer surplus `S_b(z)`" for take-it-or-leave-it, generalised Nash and proportional bargaining; money demand `max −iz + σS_b(z)` (existence, FOC `u'/c' = 1 + i/σ`, uniqueness, comparative statics, inverse `i(z)`); **one portfolio lemma** `max −Σc_kx_k + σS(Σg_kx_k)`, `x ≥ 0` (lowest `c_k/g_k` held, ties indeterminate) used in Ch 6, 10, 11; steady state; nonstationary paths, 2-cycles, sunspots (with the regularity hypothesis the book omits); Walrasian and competitive posting give the TIOLI `q`; bargaining set; Shi's large household | 70 | medium (sunspot persistence, local stability medium-hard) | thin: O&R `asymNash` (axioms), AKMM/Money OLG paths (pattern) | calculus with `c⁻¹` and the kink `min(q*, c⁻¹(φM))`; equilibria as bounded sequences |
| 5 | `PropertiesOfMoney` | Divisibility (currency shortage, indivisible money and lotteries, the reservation equation (5.8)–(5.9)), portability, recognizability; Shi–Trejos–Wright: unique steady state, comparative statics, ODE (5.45) | 60 | medium | core B; LS `SearchUnemployment` reservation pattern | integrals against `F` (`∫_x^∞(ε − x)dF = ∫_x^∞(1 − F)`); ε-indexed `q*_ε` |
| 6 | `OptimumQuantity` | Friedman rule: optimality, interest on currency, first best, necessity, feasibility; trading frictions and Hosios; distributional effects; welfare cost of inflation | 60 | medium (implicit differentiation medium-hard) | core B; AKMM `hosios_cd_partials`, LS `mp_hosios` (copy) | argmax comparative statics for the non-concave Nash objective; implicit differentiation in `(q, n)` |
| 7 | `InformationInflation` | Stochastic money growth (uninformed, informed agents); bargaining under asymmetric information as a signalling game refined by the intuitive criterion; equilibrium; the inflation–output trade-off (Fig. 7.6 shapes); alternative information structure | 45 | **high** (§7.1, §7.5, appendix medium) | core B; MWG `Refinements` (signalling, intuitive criterion) and `HiddenInfo` (two-type screening) as patterns | signalling game with a continuum of offers; "≈ near î = 0" and "α → 0+" claims as limits and one-sided derivatives |
| 8 | `MoneyCredit` | Dichotomy between money and credit; costly record keeping (threshold `ε_c`, FOC (8.19) under `F`); strategic complementarities (three equilibria); reallocation of liquidity; short- and long-term partnerships (Ch 2.4 `A^R`) | 35 | medium | core B, Ch 2 | Leibniz FOC under `F`; counting equilibria from reaction functions |
| 9 | `Settlement` | Money, negotiable debt and settlement: frictionless settlement, liquidity, default risk, monetary policy; default/no-default equivalence; **existence of a ρ < 1 equilibrium for α < δ** (not shown in the book) | 22 | easy–medium | core B (TIOLI only), Ch 2.2 | complementarity market clearing (`Δ`, `ρ = min(1, …)`); the uniqueness hypothesis the book uses only for `u = 2√q` |
| 10 | `CompetingMedia` | Money and capital (linear, concave storage; capital and inflation); dual currencies and exchange-rate indeterminacy; money and nominal bonds, rate-of-return dominance, illiquid bonds; recognizability (three regimes); pairwise trade | 45 | medium | core B portfolio lemma; AKMM `KarekenWallace` (statement shape) | the kinked `q(Ω)` inside KKT problems; §10.4 three-regime analysis |
| 11 | `AssetPrices` | Monetary approach to asset prices, monetary policy and asset prices (three cases), risk and liquidity, liquidity structure of yields (11.33), endogenous recognizability and multiple monetary equilibria | 50 | medium (§11.5 medium-hard) | core B (TIOLI and proportional); LS `AssetPricingTheory` Lucas-tree benchmark | concavity of `S(Ω)` through `ω⁻¹` under proportional bargaining; §11.5 fixed point with a discrete seller choice |
| 12 | `OTCMarkets` | Duffie–Gârleanu–Pedersen / Lagos–Rocheteau OTC market: finite continuous-time Markov valuation `v = (δI − Q)⁻¹h`, flow balances, Nash fees, asset prices, bid–ask spreads, trading delays, free entry; limits as σ → ∞ | 40 | medium | Sargent–Stachurski continuous-time `constant_discounting` and intensity matrices, Pissarides/Miao Nash split (copy what is needed) | limits through the argmax and the price; mean-preserving-spread monotonicity; existence by IVT |

Totals: ≈ 510 new theorems by survey estimate, in 12 projects; core A (Ch 1) and core B (Ch 4)
imported by the others. Ch 12 uses almost none of core B.

---

## 3. What the surveys found

**Printed errors** (checked on the page image; corrected statement + Lean proof in each
`corrections.md`):
- p. 16: example `u = (q+b)^{1−a} − b^{1−a}` lacks `1/(1−a)` (decreasing for `a > 1`), and `b > 0`
  gives finite `u'(0)`, against the book's own assumption.
- p. 42: `−c(y) + y ≥ 0` for `−c(q) + y ≥ 0`; `A^R` "empty" when λ = 1 or σ = 1 is `{(0,0)}`
  (as p. 44 says); p. 44 definition of σ* misses `c(q*) > β(1−λ)u(q*)`.
- (3.2) p. 50: seller's continuation `βV^b` should be `βV^s`; p. 49 `d^am ∈ ℕ` should be ℤ.
- Ch 4: p. 81 "(4.16)" should be (4.17); p. 75 state `s` → `e`; p. 93 `φ^s` → `φ^ss`; (4.19)
  p. 71 and (5.26) p. 113 "a < 1" must be `0 < a < 1`; p. 74 `φ_H ≈ 0.95` is 0.9388.
- Ch 6: p. 131 `i = (1+r)γ` → `(1+r)γ − 1`; (6.17) p. 134 σ misplaced, `u'/c' = 1 +
  [γ − β(1+i_m)]/[σβ(1+i_m)]`; p. 134 `1 + r` → `1 + r/σ`; p. 156 lower limit `z_0` → `z_{1.1}`;
  p. 153 `dq̃/dγ`, `dW/dγ` divide by `c'(0) = 0` (restated as `W(γ) > W(1)` for γ slightly above 1).
- Ch 7: (7.25), (7.29) pp. 176–177 left side `dS_H/dq_H` → `dS_H/dq_L`; appendix p. 190 the buyer
  lowers `d`, not the seller lowering `q`; wrong cross-reference to (7.6).
- App. p. 250: `φ₂ > ρ̃φ₁` → `φ₂ > φ₁/ρ̃` (as printed the match with (9.19) fails).
- Ch 11: (11.36) "> 0" → "> 1"; p. 311 `q₁ᵘ = ω⁻¹[ω(q*) − (p*+κ)A]`; p. 315 the interval for `a`.
- p. 323 state space `{1,…,I}`.

**Claims false as stated or missing a hypothesis** (proved corrected, with counterexamples):
p. 18 firm reinterpretation needs `f` strictly concave and increasing; p. 55 `d ≥ 0` needs φ > 0;
p. 76 persistence of sunspot equilibria "by continuity" needs a regularity assumption; p. 276
"`d_b = 0` only if ω = φ" fails at κ = 0; p. 316 uniqueness for `p > p*` fails at ν = 1 (singular
Hessian); pp. 332–333 free-entry existence for θ > 0 needs `σ'(0) = ∞` (counterexample
`σ(υ) = 2√(1+υ) − 2`), which also affects "an odd number of equilibria"; Ch 8 `ε_c` may exceed the
support and (8.19) needs `F` atomless at `ε_c`; Ch 9 uniqueness of the frictionless equilibrium is
shown only for `u = 2√q, c = q` but used in general (true for CRRA with η ≠ 2, a continuum at η = 2);
Ch 2 appendix FOCs cover only interior θ; Ch 3 sufficiency over ℕ needs the concavity the book
leaves implicit; Ch 7 uniqueness of the (7.6) root and concavity of (7.27) are true but unproved.

**New targets the book leaves open:** existence of a ρ < 1 settlement equilibrium for α < δ (Ch 9);
"fees → 0 as σ → 0" as the double limit it is (Ch 12).

---

## 4. Decisions (settled by the user, 2026-12-08, as proposed)

1. **Repository and folder:** `LeanEconomics/MonetaryEconomics`, folder `NosalRocheteau/`.
   *Proposed: yes.* It is a monetary-theory book; LeanMonetaryEconomics already has the
   neighbouring material, and the DynamicProgramming items it could use are small (copy them).
2. **Names:** library `NR<Project>` (e.g. `NRMoneyInEquilibrium`), namespace
   `NosalRocheteau.<Project>`, projects as in §2. No Ch 0 project; a README paragraph.
3. **Two core projects:** `Environment` (Ch 1, core A) and `MoneyInEquilibrium` (Ch 4, core B,
   including the bargaining interface, money demand and the general portfolio lemma); every later
   project depends on them by Lake path requires. *Proposed: yes* (all four surveys ask for it).
4. **Primitive encoding:** `u c : ℝ → ℝ` with assumptions on `Set.Ici 0`; Inada conditions as
   `Tendsto` limits; differentiability as a separate mixin so the derivative-free results (Ch 1–3)
   do not carry it. *Proposed: yes.*
5. **Book examples:** where the book uses a functional form (`u = 2√q`, `c = q`, CRRA), the general
   statement is proved under the standing assumptions and the example is a proved instance; book
   numbers (e.g. `φ_H`, Fig. 7.6 shapes) are certified by interval bounds. *Proposed: yes.*
6. **Game-theoretic level:** Ch 2 and Ch 8.5 use the book's one-shot-deviation incentive
   inequalities as the definitions of incentive-feasible allocations (not full subgame-perfect
   equilibrium of a random-matching game); Ch 7 formalises the signalling game itself (continuum of
   offers, perfect Bayesian equilibrium, intuitive criterion), adapting the MWG patterns.
   *Proposed: yes.*
7. **Errors:** recorded in `docs/corrections.md` with Lean proofs; nothing is sent to the authors by
   the assistant.
8. **Order:** Ch 1, 4 (the cores), then 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, one at a time.
9. **Base branch:** a new worktree of MonetaryEconomics from `origin/main` (5367db1), independent
   of the unpushed `ito-b2b5-ports` work; branches `nr-chNN-<name>` stacked from `nr-scaffold`.
10. **Citations:** "Nosal and Rocheteau (2011), p. x, eq. (k.n)" (book pages).

---

## 5. Plan

**Phase 0.** Worktree on `nr-scaffold` from decision 9; the `NosalRocheteau/` folder, this
proposal and a root README section; tooling in `~/.cache/lean-builds/nr-work` adapted from
`bil-work` (texts extracted, page renderer, `newproject.sh`, `commit-chapter.py`); a co-import test
with the Galí, Woodford, Cochrane and Bilbiie projects.

**Then, one chapter at a time:** declare dependencies and co-import test; chapter agents (chains
within a chapter as before); `verify.py`; drop unused dependencies and re-verify; commit on a
stacked branch with README row, CI line and proposal status. Finally a sequential rebuild of all
projects.
