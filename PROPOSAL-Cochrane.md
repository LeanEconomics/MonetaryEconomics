# Proposal: Cochrane, *The Fiscal Theory of the Price Level*, in Lean

**Source.** John H. Cochrane, *The Fiscal Theory of the Price Level*, Princeton UP
(the PDF here is the pre-publication version dated 2021-12-29, © 2021, 667 pages), at
`~/Dropbox/Papers_and_Textbooks/Various Textbooks/Cochrane - The Fiscal Theory of Price Level.pdf`.
Book page = PDF page − 26. Text dump: `../notes/text/cochrane_full.txt` (never committed).

- Main text: 25 chapters in five parts, book pp. 1–532 (PDF 27–558).
- Online Appendix (Part VI, PDF 579–667, book pp. 553–641): four chapters,
  A1 *Algebra and extensions*, A2 *How not to test fiscal theory*, A3 *Pruning multiple
  monetary equilibria*, A4 *Money in continuous time*.
- **No labelled propositions, theorems, lemmas or exercises.** The formal content is about
  600 numbered equations and the claims made about them (existence/uniqueness of the price
  level, present-value identities, impulse responses, determinacy/selection arguments,
  observational-equivalence results), in discrete and in continuous time.

Numbered equations per chapter (max index): Ch1 68, Ch2 58, Ch3 55, Ch4 18, **Ch5 125**,
Ch6 18, Ch7 24, Ch8 7, Ch9 29, Ch10 7, Ch11 2, Ch12–15 ≈0, Ch16 34, Ch17 33, Ch18 3,
Ch19 41, Ch20 12, Ch21 0, Ch22 11, Ch23–25 ≈6; plus the online appendix (A1 is dense).

**Target.** A new top-level folder `Cochrane/` in the MonetaryEconomics repository, alongside
`Gali/` and `Woodford/`, same conventions as those two books.

Status: draft for discussion, 2026-10-20. Nothing built.

---

## 1. Conventions (unchanged from Galí/Woodford)

- One independent Lake project per chapter (or small group of chapters), Lean 4 v4.34.0 +
  Mathlib v4.34.0, `.lake` linked into `~/.cache/lean-builds`.
- Each project: README with library map, `docs/source-map.md`, `docs/corrections.md`,
  `proof-manifest.json`, `scripts/verify.py` (build, fresh audit, axiom audit), CI matrix entry.
- Copy rule: each project self-contained; shared lemmas copied, never Lake path deps.
  The core modules (`Determinacy`, `Expectations`/`ExpectationSystem`, `ExpectationsFiniteTree`,
  `ForwardSolution`) are copied in, plus — where needed — the general Blanchard–Kahn theorem
  (Woodford Ch4 `GeneralBK*`) and the money-rule / Taylor-rule determinacy tools.
- The standard: everything IN FULL — genuine infinite horizons (`tsum` with proved
  summability, transversality as an explicit limit), necessity and sufficiency, existence and
  uniqueness, linearisations as exact derivatives at the steady state, every model stated
  for an arbitrary `ExpectationSystem` (perfect foresight and genuine uncertainty), book
  errors corrected with Lean counterexamples, no silent weakening.
- **Continuous time** (§3.6, §5.7, A4, parts of Ch16–20): formalised exactly, with
  `HasDerivAt` ODEs and closed-form solutions (Mathlib's `Real.exp`, Grönwall / linear ODE
  uniqueness), deterministic paths; the stochastic continuous-time remarks are out of scope
  unless the book makes a precise claim.

## 2. Scope decisions to make

1. **Empirical chapters (Ch4 U.S. data/VARs, Ch21 Covid).** Proposal: formalise the
   identities and model claims (linearised present-value identity, unexpected-inflation
   decomposition, what a VAR/AR surplus process implies, the "s-shaped surplus" results);
   data, estimates and figures are out of scope.
2. **Verbal chapters (Ch11–15 doctrines/histories/philosophy, Ch18, Ch23–25 literature).**
   Proposal: no project of their own; every precise, model-backed claim they make is
   inventoried in the survey and formalised in the chapter project that owns the model
   (e.g. Ch12 pegs/Taylor rules → the Ch16 project; Ch11 open-market operations → Ch2/Ch7).
3. **Online appendix.** Proposal: in scope — A1 and A3/A4 are where many derivations live;
   A1 goes with the chapters it supports, A3 with Ch16/19, A4 with Ch19, A2 with Ch4/Ch22.

## 3. Proposed projects (14)

| # | Folder | Chapters | Content |
|---|---|---|---|
| C1 | `Cochrane/TwoPeriodModel` | 1 (+A1) | the last day; two-period FTPL; monetary vs fiscal policy; debt sales; price-level target; active/passive with a debt rule |
| C2 | `Cochrane/IntertemporalModel` | 2 (+A1) | the infinite-horizon valuation equation; equilibrium formation; interest-rate pegs and rules under FTPL; central bank vs treasury; flat supply curve; fiscal stimulus |
| C3 | `Cochrane/Generality` | 3 (+A1, A4 part) | long-term debt; ratios to GDP; risk and stochastic discount factors; money; linearisations (exact derivatives); continuous time |
| C4 | `Cochrane/DebtDeficitsInflation` | 4 (+A2 part) | linearised present-value identities; unexpected-inflation decomposition; surplus-process theory (s-shape, AR/VAR implications); no data |
| C5 | `Cochrane/StickyPriceFiscal` | 5 | fiscal theory in the NK model (largest: 125 eqs): long-term debt, higher/lower inflation, surplus processes, responses and rules, continuous time |
| C6 | `Cochrane/FiscalConstraints` | 6 | present-value Laffer curve; discount rates; crashes; r < g (existence/uniqueness of the PV with r<g, bubbles) |
| C7 | `Cochrane/LongTermDebtDynamics` | 7 | forward guidance and bond-price targets; bond quantities; the general formula; constraints on policy; QE |
| C8 | `Cochrane/AssetsRulesBalanceSheets` | 8–10 | indexed/foreign debt, pegs, default, CB independence; inflation targets, fiscal rules, spread targeting, indexed-debt price-level target; three pots of assets |
| C9 | `Cochrane/NewKeynesianSelection` | 16, 12 (+A3 part) | NK equilibrium selection: hyperinflation equilibria, identification and observational equivalence of Taylor rules, lower bound, selection patches |
| C10 | `Cochrane/KeynesianStickyPrices` | 17–18 | new vs old Keynesian; responses to rate changes; RE responses with rules; full model; optimal policy and selection; adaptive expectations |
| C11 | `Cochrane/Monetarism` | 19 (+A3, A4) | regimes; interest-elastic money demand and multiple equilibria; MIU; pruning equilibria; cash-in-advance; unpleasant arithmetic; seigniorage and hyperinflation |
| C12 | `Cochrane/ZeroBound` | 20–21 | the zero-bound experiment and puzzles (fiscal vs NK/monetarist predictions); Covid inflation as model claims only |
| C13 | `Cochrane/ObservationalEquivalence` | 22 (+A2 part) | equivalence of fiscal and NK regimes; regime tests; "chicken" and inconsistent regimes |
| C14 | `Cochrane/Doctrines` (optional) | 11, 13–15, 23–25 | only if the survey finds enough precise claims not owned by C1–C13 |

Order: C1 → C2 → C3 first (they define the core FTPL objects others copy), then C4–C7 and
C9–C13 in parallel waves of up to 6 chains, C8 and (if any) C14 last.

## 4. Relation to the existing projects

Natural cross-checks (stated in docs, linked where both sides are in one project via copies):
Woodford Ch2 (price-level determination, the FTPL and Props 2.x), Woodford Ch4 Prop 4.11
(Ricardian vs non-Ricardian, now with the general BK theorem), Galí Ch3 money rules (just
proved determinate), Galí Ch5/Woodford Ch7–8 optimal-policy material versus Cochrane
Ch16–17's equilibrium-selection critique. Cochrane's observational-equivalence results
(Ch16.5–16.6, Ch22) are the formal counterpart of the identification critique of Taylor
rules, and will be stated as precise non-identification theorems.

## 5. Workflow

1. **Phase 0 — surveys (5 agents, read-only):** Ch1–3+A1; Ch4–5+A2; Ch6–10; Ch11–19+A3–A4;
   Ch20–25. Each inventories every numbered equation and precise claim with a proposed Lean
   statement and difficulty tag, checks the algebra numerically (python scripts in
   `notes/survey_scratch/`), lists suspected printed errors, and proposes modules.
   Output: `notes/survey_cochrane_*.md`. This proposal is then revised with the survey numbers.
2. **Repository setup:** `Cochrane/` folder, root README section, CI matrix entries,
   branch `c1-…` stacked on the current branch (or on `master` — your call).
3. **Per chapter:** 4–6 chains → send-backs for gaps → dedupe + Links → manifest →
   `verify.py` green → docs (README, source map, corrections, name check) → commit that
   chapter's paths only → memory update. Never push.

## 6. Open questions for you

1. Folder name `Cochrane/` inside the existing MonetaryEconomics repo (as you said) — and
   should the repo README now describe three books?
2. Scope decisions 1–3 above (empirical chapters, verbal chapters, online appendix).
3. Grouping: 13–14 projects as above, or strictly one project per chapter (25 + appendix)?
4. Branch base for the new work: stack on `w9-post-book`, or start from `master`?
5. Proceed with Phase 0 surveys now (in parallel with the Prop 4.10 agent still running)?
