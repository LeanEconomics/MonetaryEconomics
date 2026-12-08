# Proposal: Galí and Woodford in Lean

**Sources.**
- Jordi Galí, *Monetary Policy, Inflation, and the Business Cycle: An Introduction
  to the New Keynesian Framework and Its Applications*, 2nd ed., Princeton UP,
  2015. 9 chapters, 270 pages. No labelled propositions: the content is
  derivations (numbered equations) plus end-of-chapter exercises (Ch 2–8).
- Michael Woodford, *Interest and Prices: Foundations of a Theory of Monetary
  Policy*, Princeton UP, 2003. 8 chapters plus Appendices A–G (proofs), 746
  pages. 84 numbered Propositions, Assumptions 3.1 and 8.1–8.7, Lemmas G.1–G.2.
  No exercises.

Both PDFs are in `~/Dropbox/Papers_and_Textbooks/Various Textbooks/`. Page
offsets: Galí book page = PDF page − 15, Woodford book page = PDF page − 18.
Per-chapter text dumps and the six chapter surveys this proposal is built from
live in `../notes/` (outside the repository; the book text is never committed):

| Survey | Scope |
| --- | --- |
| `notes/survey_gali_ch1-5.md` | Galí Ch 1–5, plus the 1st-edition solutions folder |
| `notes/survey_gali_ch6-9.md` | Galí Ch 6–9 |
| `notes/survey_woodford_ch1-2.md` | Woodford Ch 1–2, App A |
| `notes/survey_woodford_ch3-4.md` | Woodford Ch 3–4, App B–C |
| `notes/survey_woodford_ch5-6.md` | Woodford Ch 5–6, App D–E |
| `notes/survey_woodford_ch7-8.md` | Woodford Ch 7–8, App F–G |

Each survey inventories every claim, proposition and exercise with a proposed
Lean statement and difficulty tag, lists suspected and confirmed printed errors
(with python check scripts in `notes/survey_scratch/`), and proposes modules.

**Target.** `LeanEconomics/MonetaryEconomics`, cloned to
`~/Dropbox/Matlab_Codes/MyProjects/LeanEconomicsProject/LeanMonetaryEconomics/MonetaryEconomics/`.
It currently holds only the Apache 2.0 `LICENSE` (commit 8ea9cef on `main`).

Status: draft for discussion, 2026-10-14. Nothing is built yet.

---

## 1. Repository layout

The layout copies `LeanEconomics/DynamicProgramming`, which copied
`InternationalEconomics`: one independent Lake project per chapter, each with a
statement of what is proved, a source map, a corrections file and a
reproducible `scripts/verify.py` audit; GitHub Actions runs every project as a
matrix.

```
MonetaryEconomics/
├── README.md                     index: project | book & chapter | checked results | start here
├── LICENSE
├── .gitignore  .gitattributes
├── .github/workflows/check.yml   matrix over all chapter projects
├── Gali/                         Galí, 7 chapter projects (section 3)
└── Woodford/                     Woodford, 8 chapter projects (section 3)
```

Each chapter folder is the standard project (README with library map,
CONTRIBUTING, LICENSE, THIRD_PARTY_NOTICES, lakefile.toml, lean-toolchain,
lake-manifest.json, proof-manifest.json, root import file, modules,
`docs/source-map.md`, `docs/corrections.md`, `scripts/verify.py` copied
unchanged, `verification/`). `.lake` symlinks into
`~/.cache/lean-builds/MonetaryEconomics-<Book>-<Project>`, and its `packages/`
links to the shared Mathlib checkout, so Dropbox never watches a Mathlib copy.

---

## 2. Conventions

1. **Expectations: one abstract operator, two instances.** All six surveys
   independently arrived at the same design. A structure `ExpectationSystem`
   on real processes indexed by time: `E t` linear, fixes date-`t` (adapted)
   variables, tower property `E t ∘ E (t+1) = E t`, monotone, constants, pull-out
   of adapted factors, sup-norm contraction on bounded processes. Instances:
   perfect foresight (`E t = id` on deterministic paths) and Mathlib `condExp`
   on a filtration (bounded processes). AR(1) shocks and martingale-difference
   sunspots are predicates on the system. Every closed-form solution,
   determinacy result and sunspot construction in both books uses only these
   properties, so they are proved once against the structure and hold in both
   instances. Genuine probability (Gaussian or lognormal shocks, variances) is
   used only where a result is about moments: Galí Ex 2.5, 3.1, 4.5, 5.5; the
   Woodford variance-frontier results; imperfect information (Woodford §8.3.4).
   Second moments of linear processes are stated as identities on
   impulse-response coefficient sequences (`∑ ψ_j²`), which is what the books
   compute.
2. **Log-linearisation as exact derivatives.** As in
   InternationalEconomics/StickyPriceModels: the nonlinear equilibrium
   conditions are stated exactly, and each log-linear equation is proved to be
   the derivative (`HasDerivAt`/`HasFDerivAt`) of the nonlinear map at the
   steady state. The linear model is then studied exactly.
3. **Second-order welfare approximations in two layers** (Woodford Ch 6, Galí
   Ch 4 App 4.1, Ch 5–8). (A) Exact algebra: the second-order Taylor
   coefficients of period utility equal the quadratic loss, with
   "policy-independent terms" an explicit function of the shocks only.
   (B) Analytic bridge: along a one-parameter perturbation of size `ε`, welfare
   = loss·ε² + O(ε³) (`Asymptotics.IsBigO`), built from Mathlib's
   one-dimensional Taylor theorem along a curve. The ranking theorem then reads
   "if policy A has the smaller loss, A is strictly better for all small
   enough ε > 0". This is the precise content of Woodford Ch 6 §1's validity
   condition.
4. **Determinacy.** A determinacy layer with the root-location criteria the
   books actually use: the 2×2 criterion `|det| > 1 ∧ |tr| < 1 + det`
   (Woodford Prop C.1; Galí's A_T, A_O, A_F matrices), the 3×3 Schur–Cohn
   criterion with Woodford's product identity (Prop C.2), the quadratic
   `βλ² − (1+β+c)λ + 1` root lemmas behind every Ch 5 and Ch 7 policy, and
   the scalar forward solution of `z_t = a E_t z_{t+1} + u_t` (existence and
   uniqueness among bounded processes for `|a| < 1`, a continuum of solutions
   for `|a| > 1`). The link from eigenvalue counts to existence and uniqueness
   of bounded solutions (Blanchard–Kahn) is proved for the shapes the books
   use: 2×2 all non-predetermined, and 3×3 with one predetermined variable in
   the diagonalisable case. A general Blanchard–Kahn theorem is not attempted
   (decision 6).
5. **Optimal policy without infinite-dimensional Lagrange multipliers.**
   Commitment and discretion problems are linear-quadratic. The formal results
   are Lagrangian *sufficiency* for a convex quadratic objective over bounded
   (or β-square-summable) processes, proved directly by completing the square,
   plus the explicit solutions. Necessity via multipliers on ℓ² would need the
   closed-range theorem and is not used.
6. **CES and Calvo aggregation.** Finite-goods Dixit–Stiglitz via Hölder
   (`Real.inner_le_Lp_mul_Lq`), with the measure version on `[0,1]` where the
   book uses the continuum. The Calvo price index recursion is exact for the
   price-distribution measure `ν_t = θ ν_{t−1} + (1−θ) δ_{P*}`.
7. **Corrections.** Every printed claim found false or imprecise gets a
   corrected theorem, and where the printed version is false, a Lean
   counterexample to it, recorded in `docs/corrections.md` (book page, printed
   claim, what is proved instead, Lean name).
8. **Calibrated numbers.** Table entries and quoted numbers that follow from
   closed forms are checked by `norm_num` or interval bounds. Simulated tables
   (impulse-response figures, simulated standard deviations) are not
   formalised and are listed in the source map as "computational".
9. **Exercises.** Every provable Galí exercise is in. The solutions folder
   (`Gali2008_Solutions`) is for the 1st edition, its numbering is shifted for
   Ch 2 and Ch 4, and several solutions are wrong (3.4(d), 4.1, 5.1, 3.2) or
   blank. It is a hint only; nothing is ported from it.
10. **Style.** Apache headers on every Lean file, Mathlib's header linter on,
    `autoImplicit = false`, namespaces `Gali.<Project>` and
    `Woodford.<Project>`, citations in docstrings as `Galí (2015), eq. (28),
    p. 64` and `Woodford (2003), Prop. 4.3, p. 256`.

---

## 3. Chapter projects

Theorem estimates are the surveys' and are low: InternationalEconomics and
DynamicProgramming both came in at 1.5–3× their survey estimates.

### 3.1 Galí (`Gali/`)

| # | Project | Chapter | Pages | Estimate | Substance |
| --- | --- | --- | ---: | ---: | --- |
| — | — | 1 Introduction | 1–16 | 0 | Narrative only; no project |
| G2 | `ClassicalMonetaryModel` | 2 A Classical Monetary Model | 17–51 | 75 | Household and firm FOCs, neutrality, sunspot indeterminacy under exogenous rates, the Taylor principle, money-supply rules, MIU separable and nonseparable, the Friedman rule; Ex 2.1–2.9 |
| G3 | `BasicNewKeynesianModel` | 3 The Basic NK Model | 52–97 | 120 | CES demand, exact Calvo index, reset-price FOC, NKPC and DIS, Bullard–Mitra determinacy (28), MSV responses to monetary/discount/technology shocks, money rule, price dispersion; Ex 3.1–3.9 |
| G4 | `MonetaryPolicyDesign` | 4 Policy Design in the Basic NK Model | 98–125 | 70 | Efficient allocation and subsidy, second-order welfare loss (App 4.1), optimal policy implementation, A_O/A_T/A_F determinacy (17)–(18) with the corrected A_F, Lemma 2, price-level rules; Ex 4.1–4.6 |
| G5 | `DiscretionCommitment` | 5 Discretion versus Commitment | 126–162 | 95 | Cost-push tradeoff, discretion and commitment closed forms, the stable root δ ∈ (0,1), stabilisation bias, ZLB under discretion and commitment, the corrected (26)–(27); Ex 5.1–5.6 |
| G6 | `StickyWagesPrices` | 6 Sticky Wages and Prices | 163–198 | 100 | Calvo wage recursion, wage NKPC, 4×4 determinacy (p. 174, with the det identity and special cases), welfare with d_w and d_p, the pathwise optimality replacement for p. 184; Ex 6.1–6.x |
| G7 | `Unemployment` | 7 Unemployment in the NK Model | 199–222 | 40 | Unemployment from the wage markup, policy with unemployment in the loss; Ex 7.1 |
| G8 | `OpenEconomy` | 8 Monetary Policy in the Open Economy | 223–260 | 90 | Small open economy: CES home/foreign aggregation and its η → 1 limit, terms of trade, complete-markets risk sharing (finite state tree), the open-economy NKPC and DIS, regimes (DITR, CITR, PEG), welfare (App 8.1, sign-corrected); Ex 8.1–8.2 |
| — | — | 9 Lessons, Extensions | 261–270 | 0 | Discursive; no project |

Galí total ≈ 590 by the surveys' estimates.

### 3.2 Woodford (`Woodford/`)

Each project includes its appendix (A for Ch 2, …, G for Ch 8).

| # | Project | Chapter | Pages | Estimate | Substance |
| --- | --- | --- | ---: | ---: | --- |
| W1 | `ReturnOfMonetaryRules` | 1 The Return of Monetary Rules | 1–60 | 11 | Channel system (3.1)–(3.2), fn 30 Wicksell-rule equivalence, the neo-Wicksellian forward solution (4.9)–(4.12) (decision 2: separate or folded into W2) |
| W2 | `PriceLevelDetermination` | 2 Price-Level Determination under Interest-Rate Rules, App A | 61–138, 627–655 | 150 | Props 2.1–2.15, intertemporal budget and transversality, Wicksellian determinacy, exogenous rates, the Taylor principle, inertial rules, money growth targeting, nonseparable utility, global multiplicity and deflation traps |
| W3 | `NominalRigidities` | 3 Optimizing Models with Nominal Rigidities, App B | 139–236, 656–669 | 115 | Props 3.1–3.9: Dixit–Stiglitz, strategic complementarity, Kimball demand, Calvo and the NKPC, persistence and the contract multiplier, two-sector model, delayed price changes and indexation, staggered wages |
| W4 | `NeoWicksellianFramework` | 4 A Neo-Wicksellian Framework, App C | 237–319, 670–686 | 90 (+ shared determinacy layer ≈ 70) | Props 4.1–4.11: the natural rate, determinacy under Taylor rules (C.1–C.2 Schur–Cohn), E-stability under learning, inflation targeting rules, optimizing IS-LM and real-balance effects, fiscal requirements |
| W5 | `PolicyResponseDynamics` | 5 Dynamics of the Response to Policy, App D | 320–380, 687–691 | 110 | Props 5.1–5.2: predetermined expenditure, habit persistence, the Rotemberg–Woodford model, investment with sticky prices, capital and the natural rate |
| W6 | `InflationStabilizationWelfare` | 6 Inflation Stabilization and Welfare, App E | 381–463, 692–708 | 150 | Props 6.1–6.15: the second-order welfare approximation (both layers), price dispersion, the case for price stability, transactions frictions, the ZLB, asymmetric sectors, sticky wages, tax wedges |
| W7 | `GainsFromCommitment` | 7 Gains from Commitment to a Policy Rule, App F | 464–533, 709–715 | 165 | Props 7.1–7.17: inflation bias, optimal responses to cost-push and natural-rate shocks, optimal noninertial plan, optimal Taylor rule, timeless perspective, robustly optimal target criteria |
| W8 | `OptimalPolicyRules` | 8 Optimal Monetary Policy Rules, App G | 534–626, 716–746 | 195 (+60–100 if 8.1–8.4 general) | Props 8.1–8.11: the general LQ framework, optimal targeting rules under inflation inertia, sticky wages, habit persistence, predetermined decisions; optimal interest-rate rules; the Taylor rule and inflation-forecast targeting |

Woodford total ≈ 1,050 by the surveys' estimates (more if decision 6 is taken
in full).

### 3.3 Printed errors found by the surveys

The surveys found about 150 printed errors and imprecisions across the two
books. They are recorded per chapter in the survey files, each marked
CONFIRMED (algebra plus numerical check) or SUSPECTED, and will go into each
project's `docs/corrections.md`. The substantive ones, where a printed result
is false as stated or needs a hypothesis it does not state:

| Where | Printed claim | Finding |
| --- | --- | --- |
| Galí p. 62 (20) | ψ_y > 0 | ψ_y < 0 |
| Galí p. 72 | technology raises output when (28) holds | needs φ_π > ρ_a; counterexample satisfying (28) in which output falls |
| Galí p. 71 | natural rate rises after the discount-rate shock | it falls |
| Galí p. 108 | A_F matrix | (2,2) entry should be β + κ(1−φ_π)/σ; (17)–(18) are right only for the corrected matrix |
| Galí p. 111 | output-gap weight rises with α | false at the baseline calibration |
| Galí pp. 143 (26)–(27), 157 | deterministic term; wage-markup shock | δ^{t+1}Λ/ϑ; u = +λ(μ_w,t − μ_w) |
| Galí p. 184 | composite inflation = gap = 0 is optimal | the argument only checks necessary conditions; replaced by a pathwise proof |
| Galí p. 236 | high openness makes a ToT depreciation improve the trade balance | false: σ = 1, η = 0.9 gives the wrong sign for every υ |
| Galí p. 241 | Λ_v rises with openness when ση > 1 | false; needs (1−βρ_v)(1−ρ_v) + λ(φ_π−ρ_v) > 0 |
| Galí App 8.1 pp. 255–256 | 𝕎 = −((1−υ)/2)… | sign: + |
| Woodford Prop 2.9 | variance claims | false when var(π) > var(r̂); needs var(π) ≤ var(r̂) |
| Woodford A.17 | Schmitt-Grohé–Uribe argument | needs β + θΠ*(1−φ_π) > 0; counterexample |
| Woodford Prop 3.1 | unique root from single-peakedness | needs a stronger Assumption 3.1 |
| Woodford Prop 5.1 | a > 0, b > 0 | needs αβμ₂ < 1; both negative at the book's calibration with adjustment cost 0.1 |
| Woodford p. 367 | interest sensitivity σ + h | σ + kh (gives 3.73, the book's "a bit less than 4") |
| Woodford Prop 6.6 (2.27) | relative loss weights | off by the factor 1 − βη; only the corrected form gives the book's λ = κ/θ |
| Woodford Props 7.9–7.10 | gap → 0 | need E_t u_T → 0; constant shock gives −ū/κ |
| Woodford after Prop 7.12 | (3.10) implies φ_π > 1 | it implies the Taylor principle; φ_π = 0.983 at ρ = 0.18 |
| Woodford Ch 7–8 | λ_i from Table 6.1 (0.077) | the quoted numbers need λ_i = 0.236 |

Results the books leave unproved and that the surveys found short proofs for:
Woodford Prop 4.7 (deferred to Giannoni 2000; three-line root-location proof),
Prop 8.7 (the missing case closes by Vieta), Prop 2.6 (no proof printed).
Open conjectures supported numerically, which would be new results: Woodford
Prop 4.6 conditions are also sufficient; Galí p. 75 fn 14, money-supply rules
always give a determinate equilibrium (cubic stability test).

---

## 4. Mathlib supplies and what must be built

| Needed | Mathlib (v4.34.0) | Plan |
| --- | --- | --- |
| Conditional expectation, filtrations, martingales | `condExp`, `Filtration`, `Martingale` | Instance of the expectation structure |
| Geometric and Neumann series | `tsum_geometric_of_lt_one`, `NormedRing.tsum_geometric_of_norm_lt_one` | Use directly (forward solutions) |
| Bounded sequences | `lp ∞`, `BoundedContinuousFunction` | Use for bounded processes |
| One-variable Taylor with remainder | `taylor_mean_remainder_lagrange`, `taylor_mean_remainder_bound` | Welfare layer (B) along a curve |
| Implicit function theorem | `HasStrictFDerivAt.implicitFunction` | Steady-state comparative statics; Woodford A.3 local existence (stretch) |
| Hölder | `Real.inner_le_Lp_mul_Lq`, `integral_mul_le_Lp_mul_Lq_of_nonneg` | CES demand |
| Gaussian law, mgf | `gaussianReal`, `mgf_gaussianReal` | Lognormal exercises |
| Matrix charpoly, det, adjugate | `Matrix.charpoly`, `Matrix.adjugate` | Determinacy, Woodford (1.22) |
| Jury / Schur–Cohn root location (2×2, 3×3) | absent | **Build** (Woodford C.1, C.2) |
| Blanchard–Kahn for small systems | absent | **Build** for 2×2 and 3×3 with one predetermined variable |
| Multivariate Taylor with explicit remainder | absent | Avoided by working along one-parameter curves |
| KKT, infinite-dimensional Lagrangians | absent | Avoided: sufficiency by completing the square |
| Kronecker spectrum | absent | Build (Woodford Ch 4 learning) |
| Matrix pencils, generalised eigenvectors | absent | Build only if decision 6 includes Woodford 8.1–8.4 |

---

## 5. Phasing and branches

Each phase is one branch, stacked on the previous one, green on `verify.py`
before it is committed. The user pushes; nothing is pushed from this machine.

| Phase | Content | Branch |
| --- | --- | --- |
| 0 | Root scaffold: README index, CI matrix, `.gitignore`, `.gitattributes`, the first project skeleton building a trivial root file | `scaffold` |
| 1 | Galí Ch 3 `BasicNewKeynesianModel` together with the shared layers it first needs (expectations, forward solution, 2×2 determinacy, CES, Calvo, log-linear derivative wrappers) | `g3-basic-new-keynesian` |
| 2 | Galí Ch 2 `ClassicalMonetaryModel` | `g2-classical-monetary-model` |
| 3–7 | Galí Ch 4–8 | `g4-…` … `g8-open-economy` |
| 8–15 | Woodford Ch 1–8 in book order | `w1-…` … `w8-optimal-policy-rules` |

Galí Ch 3 goes first because it is the model every other Galí chapter extends
and it forces the shared layers into existence on the simplest case (the
Galí Ch 1–5 survey recommends this order). Ch 2 follows; then book order.
Woodford comes after Galí: its Ch 4 and Ch 6–8 are the general versions of
Galí Ch 3–5, so the Galí projects are a tested base to copy from.

---

## 6. Decisions (resolved 2026-10-14)

1. **Shared code.** Copy rule: every chapter project is self-contained; the
   expectations, forward-solution, determinacy, CES and Calvo layers are
   restated in each project that uses them. No Lake path dependencies.
2. **Woodford Ch 1.** Separate project `ReturnOfMonetaryRules`.
3. **Order.** Galí first (Ch 3, then Ch 2, Ch 4–8), then Woodford Ch 1–8 in
   book order (section 5).
4. **Names and folders.** `Gali/` and `Woodford/` with the project names of
   section 3; namespaces `Gali.<Project>`, `Woodford.<Project>`.
5. **Pin.** Lean and Mathlib `v4.34.0`.
6. **Beyond the book.** All four items are IN, but only after both books are
   finished: (a) Woodford Props 8.1–8.4 general theory; (b) general
   Blanchard–Kahn; (c) Woodford Prop 4.10 (Preston); (d) the two open
   conjectures (Woodford Prop 4.6 sufficiency, Galí money-rule determinacy).
   Until then, where a chapter uses one of them it is a stated hypothesis,
   recorded as "not yet claimed".
7. **Galí Ch 1 and Ch 9.** No projects.
