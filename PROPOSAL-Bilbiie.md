# Proposal: Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable New Keynesian Framework*, in Lean

**Source.** Florin O. Bilbiie, *Heterogeneous Agent Macroeconomics: A Tractable New Keynesian
Framework* (forthcoming, MIT Press), the manuscript in
`~/Dropbox/Papers_and_Textbooks/Various Textbooks/Bilbiie - .../`. One PDF per chapter, each with
its own page numbering; 155 pages in the chapters we have:

1. From Aggregate to Aggregated (introduction; 17 pp.).
2. The representative-agent NK model as a Keynesian cross (16 pp.).
3. TANK (28 pp.).
4. THANK: risk and precautionary saving (33 pp.).
5. Liquidity: bond demand and intertemporal MPCs (16 pp.).
6. Illiquid capital: the multiplier-accelerator (18 pp.).
8. Optimal monetary and fiscal policy with inequality (27 pp.).

**Chapters 7 and 9 are "to be written" and absent**; the two Chapter 5 files are byte-identical.
Sections the table of contents promises but the PDFs do not contain: inequality data (Ch 1),
liquidity traps and neo-Fisherian effects (Ch 2), fiscal multipliers (Ch 5), optimal
forward-guidance duration and quantitative easing (Ch 8), and every appendix ("detailed
derivations"). Citations give chapter and page of the chapter PDF.

**Character.** Log-linearised New Keynesian models with two (or two-state) agents: closed forms,
multipliers as rational functions of λ (the hand-to-mouth share), χ (cyclicality of their income),
s and δ (risk), determinacy conditions as root conditions, comparative statics, and
linear–quadratic optimal policy under discretion. Almost all of it is algebra plus scalar or 2×2
determinacy, so nearly everything is formalisable, and much of the machinery already exists in
LeanMonetaryEconomics: scalar forward-equation determinacy and forward guidance
(`Cochrane/KeynesianStickyPrices`, `LongTermDebtDynamics`, `NewKeynesianSelection`, `ZeroBound`),
quadratic root criteria (`Woodford/NeoWicksellianFramework`, `PolicyResponseDynamics`), Taylor
principle (`Gali/BasicNewKeynesianModel`), discretion and commitment in LQ problems
(`Gali/DiscretionCommitment`, `Woodford/OptimalPolicyRules`, `GainsFromCommitment`), and
second-order welfare (`Woodford/StabilizationWelfare`).

**Surveys.** On 2026-12-03 two agents read every chapter against the page images. Notes are in
`notes-Bilbiie/survey_chNN.md`, with `summary.tsv`, the check scripts and the author's typo list.
They estimate **≈230 new theorems** (expect 450–650 by the earlier ratios) and found **≈45 printed
errors** beyond plain typos, each checked on the image, by algebra or by script. **Every item of
the author's own `typos.odt` is confirmed.**

**Target.** `LeanEconomics/MonetaryEconomics`, a new folder `Bilbiie/` next to `Gali/`,
`Woodford/` and `Cochrane/` (decision 1).

Status: decisions settled by the user 2026-12-03 ("Yes, as proposed": every §4 item as proposed); Phase 0 scaffold done 2026-12-03; Projects done: 2, 3, 4, 5, 6, 8. COMPLETE 2026-12-03 for the available manuscript chapters: final sequential rebuild of all 6 projects passed (build, fresh source elaboration and axiom audits), 532 theorems. Chapters 7 and 9 await the manuscript.

---

## 1. Layout and conventions

As for the earlier books: one Lean 4 / Mathlib v4.34.0 project per chapter, each with a README
library map, `docs/source-map.md`, `docs/corrections.md`, `proof-manifest.json`, the
`scripts/verify.py` audit, one CI line and a root README row. Every numbered equation,
proposition and precise claim is in the source map, formalised or listed with the reason;
corrections get the corrected statement and, where the printed one is false, a Lean
counterexample; no hypothesis structure without a proved instance. Depend, do not copy: path
requires to the Galí, Woodford and Cochrane projects. ONE shared Mathlib; commits only after
`verify.py` passes; never pushed by the assistant; one Lean process at a time.

---

## 2. Projects

| Ch | Project | Content | Est. | Difficulty | Main reuse | Main obstacle |
| ---: | --- | --- | ---: | --- | --- | --- |
| 1 | — | Introduction: preface, history of thought; no formal content | 0 | — | — | README paragraph only, as for Galí Ch 1 |
| 2 | `RANKCross` | RANK as a Keynesian cross: the consumption function, the planned-expenditure curve, multipliers, forward guidance | 25 | low | Cochrane `KeynesianStickyPrices` (`scalar_existsUnique`, `scalar_determinate_iff`, `forward_unique`), `LongTermDebtDynamics`; Woodford (Preston consumption function) | representing E_t and the persistence guess; the consumption function from the budget constraint and transversality |
| 3 | `TANK` | TANK: χ, the aggregate Euler equation, the Keynesian cross, amplification and dampening, the PE/GE decomposition, fiscal multipliers and transfers, inverted Keynesian logic, forward guidance; a shared core module (λ, χ, the aggregate Euler) for Ch 4–8 | 45 | low–medium | Ch 2; Cochrane scalar determinacy (inverted Taylor principle) | side conditions (λχ vs 1, χ ≤ 0) and which primitive is held fixed |
| 4 | `THANK` | THANK: two-state idiosyncratic risk, the aggregate Euler (discounting vs compounding), determinacy and Taylor rules, price-level targeting, cyclical inequality, the catch-22 of forward guidance vs amplification | 60 | medium | Ch 3; Cochrane `KeynesianStickyPrices` (2×2 Blanchard–Kahn), `NewKeynesianSelection`, `ZeroBound` | the cyclical-risk Euler (δ̃, η) is stated without derivation (the appendix is absent): take δ̃, η as definitions and prove their identities and signs |
| 5 | `Liquidity` | Bond demand in a simplified Bewley economy, the stability condition, debt dynamics, intertemporal MPCs, determinacy, the price level from nominal bonds | 35 | medium | Woodford root criteria, `bk_of_rootCond`; Ch 4 | the forward–backward solution of the second-order debt equation; geometric sums for iMPCs |
| 6 | `MultiplierAccelerator` | Illiquid capital, unequal saving, the multiplier of the multiplier, consumption vs income inequality | 22 | low | Cochrane `ZeroBound` (`gabaix_schur_iff`), Galí Taylor-principle lemmas; Ch 3 | positivity conditions left implicit (1 − ηI_Y > 0, 1 − λχa > 0) |
| 8 | `OptimalPolicy` | The Ramsey problem in a two-agent economy, the inequality motive, LQ optimal monetary policy under discretion with and without exogenous transfers, optimal fiscal policy, separation results | 45 | medium | Galí `DiscretionCommitment` (`disc_targeting`, `discretion_unique`, `commitment_lt_discretion`), Woodford `StabilizationWelfare`, `OptimalPolicyRules` | one reusable discretionary LQ framework for the four policy cases; the loss functions are not derived in the PDFs |
| | | **Total** | **≈230** | | | |

---

## 3. What the surveys found

About 45 printed errors beyond plain typos, among them:

- **Ch 2:** in ω ≡ Ω_I/Ω_D the denominator should be Ω (p. 7); δβ for σβ in the consumption
  function (p. 5); a peg described as a unit-coefficient Taylor rule (p. 11).
- **Ch 3:** ω is "literally identical" to λχ only approximately (p. 12); "regardless of χ" needs
  χ > 0 (p. 12); the planned-expenditure shifts on p. 17 carry the wrong conditions; the author's
  typo list (profits "procyclical" should be countercyclical, p. 3) confirmed.
- **Ch 4:** the rescaled bond flow has an extra λ (p. 4); U′(C^S) for U′(C^H) in the
  complementary slackness (p. 5); in d var/dY, (ln Γ)² for 2 ln Γ (p. 7); "acyclical inequality
  Γ_Y = 1" should be Γ_Y = 0 (p. 7); the oscillating-THANK Euler has χ/(1−χ) for χ/(2−χ) and is
  missing r_t (p. 10); "countercyclical" for procyclical (p. 24). Two statements are stronger than
  printed: the forward-guidance cure condition is an exact iff, and price-level targeting is
  determinate for every φ_p > 0 (the book says φ_p > 1).
- **Ch 5:** the calibration on p. 9 (β = 0.95, χ = 1.47, MPCs 0.55 and 0.15) is impossible: the
  printed formulas give 0.494 and 0.136, and the impact MPC is at most 1/(1+β) = 0.513; the
  denominator 1(1+β⁻¹) should be 2(1+β⁻¹) (p. 8); the χ = 1, t = 0 MPC (p. 11).
- **Ch 6:** "Ω > 1" for "Θ > 1" (p. 10); the multiplier of the multiplier holds exactly when
  (χ − 1)(a − 1) > 0, the book states only the sufficient case; "consumption inequality more
  countercyclical than income inequality if η > 1" also needs χ ≥ 1 (counterexample found).
- **Ch 8:** the hand-to-mouth budget misses +n^H (p. 12); γ ≡ c^S − c^S for c^S − c^H (p. 12);
  κφ for κθ (p. 16); "χ < 1" for "χ > 1" (pp. 22–23); (1 − λN^S) for (1 − λ)N^S (p. 3); T^H for
  T^S (p. 19); a bracket and probably the marginal-cost sign in the fourth Ramsey constraint (p. 3,
  moderate confidence).

---

## 4. Decisions (settled by the user, 2026-12-03, as proposed)

1. **Repository:** `LeanEconomics/MonetaryEconomics`, folder `Bilbiie/`. *Proposed: yes* (both
   surveys recommend it). Every non-algebraic step it needs is there; DynamicProgramming/AKMM
   offers only a trivial TANK MPC. The one DynamicProgramming item of use (Miao's lag-operator
   lemmas, Ch 5) is small; *proposed:* prove what Ch 5 needs locally rather than add a
   cross-repository dependency.
2. **Names:** library `BLB<Project>`, namespace `Bilbiie.<Project>`, projects as in §2. *Proposed:
   yes.* No Ch 1 project; a README paragraph instead.
3. **Missing material:** Ch 7 and Ch 9 and the absent sections are out of scope until the PDFs
   exist; claims that rely on the missing appendices (the cyclical-risk Euler, the loss functions
   of Ch 8) are formalised from the stated equations, with their derivation listed as "appendix
   not available". *Proposed: yes.*
4. **Errors:** recorded in `docs/corrections.md` with Lean proofs; nothing is sent to the author by
   the assistant. Since this is a forthcoming manuscript, the corrections files would also make a
   useful list for the author, if you choose to pass it on.
5. **Order:** Ch 2, 3, 4, 5, 6, 8, one at a time (each depends on the previous; Ch 3 holds the
   shared core).
6. **Base branch:** a new worktree of MonetaryEconomics from `w9-post-book` (87bb74f, pushed;
   2 commits ahead of `origin/main`), branches `blb-chNN-<name>` stacked from there.
7. **Citations:** chapter and page of the chapter PDF, e.g. "Bilbiie, Ch 4, p. 7".

---

## 5. Plan

**Phase 0.** A MonetaryEconomics worktree on `blb-scaffold` from decision 6; the `Bilbiie/`
folder, this proposal and a root README section; tooling in `~/.cache/lean-builds/bil-work`
adapted from the earlier books (texts already extracted; a page renderer per chapter file); a
co-import test with the Galí, Woodford and Cochrane projects.

**Then, one chapter at a time:** declare dependencies and co-import test; chapter agent;
`verify.py`; drop unused dependencies and re-verify; commit on a stacked branch with README row,
CI line and proposal status. Finally a sequential rebuild of all projects.
