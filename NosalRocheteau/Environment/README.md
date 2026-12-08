# The basic environment of Nosal and Rocheteau in Lean

This is the `NosalRocheteau/Environment/` proof project in
[LeanEconomics/MonetaryEconomics](https://github.com/LeanEconomics/MonetaryEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Ed Nosal and Guillaume Rocheteau, *Money, Payments, and Liquidity*
(MIT Press, 2011), Chapter 1, "The Basic Environment" (pp. 13–19), together with the shared core
that the later Nosal–Rocheteau projects import. The library contains **181 theorems**
and depends on Mathlib only.

Preferences are a structure `DMPrefs` (`u c : ℝ → ℝ` on `[0, ∞)`: `u(0) = c(0) = 0`, `u`
strictly increasing and strictly concave, `c` strictly increasing and convex, continuity, the
Inada condition `u(q)/q → ∞` as `q → 0⁺`, and a crossing `c(q̄) = u(q̄)`). Differentiability
(`DMPrefs.Smooth`) and the book's `c'' > 0`, `c'(0) = 0` (`DMPrefs.BookCost`) are separate
mixins: the book's own examples use `c(q) = q`, which violates both, and no result here needs them.

Headline results, in the namespace `NosalRocheteau.Environment`:
* **The efficient quantity.** `q*` maximising `u − c` exists, is unique and lies in `(0, q̄)`; with
  derivatives it is characterised by `u'(q*) = c'(q*)` (`Prefs.DMPrefs.qstar_existsUnique`,
  `Prefs.DMPrefs.qstar_lt_qbar`, `Prefs.DMPrefs.Smooth.deriv_eq_iff`). `c/u` is strictly increasing
  (`Prefs.DMPrefs.c_div_u_strictMonoOn`); for every `k > 0` the root `q̂(k)` of `c = k·u` is unique and
  increasing, and `q* ≤ q̂(k)` iff `c(q*) ≤ k·u(q*)` (`Prefs.DMPrefs.eq_qhat`, `Prefs.DMPrefs.qhat_strictMono`,
  `Prefs.DMPrefs.qstar_le_qhat_iff`). **`u∘c⁻¹` is strictly concave** with the Inada limit
  (`Prefs.DMPrefs.u_cinv_strictConcaveOn`, `Prefs.DMPrefs.tendsto_u_cinv_div`).
* **Instances.** `u = 2√q, c = q` (`q* = 1`, `q̄ = 4`) and the power family
  `u = q^(1−a)/(1−a)`, `c = q^(1+b)/(1+b)` satisfy every assumption (`Examples.sqrtLinear`,
  `Examples.powerPrefs`). **The printed p. 16 example `(q+b)^(1−a) − b^(1−a)` is decreasing for
  `a > 1`** (`Examples.printed_not_strictMono`), and with `b > 0` even the corrected form violates
  `u'(0) = ∞` (`Examples.corrected_not_inada_a2`).
* **Environment.** `r = β⁻¹ − 1 > 0`, `σ/(r+σ) ∈ (0, 1)` increasing in `σ`, decreasing in `r`,
  tending to `1` as `r → 0⁺`; stationary values and the 2×2 partnership system of Ch 2's appendix
  (`Env.sigma_div_strictMonoOn`, `Env.bounded_recursion_eq`, `Env.partnership_values_iff`).
* **Allocation sets** `{(q, y) : c(q) ≤ y ≤ k·u(q)}`: monotone in `k`, strictly larger than
  autarky iff `k > 0`, containing `q*` iff `c(q*) ≤ k·u(q*)` (`Allocations.singleton_ssubset_allocSet_iff`,
  `Allocations.exists_qstar_mem_iff`).
* **The centralised market is linear.** `W(m) = φm + W(0)` and the optimal holdings do not depend
  on `m`, for any holdings set (integer or real money) and for several assets,
  `W(a) = Σ φ_j a_j + W(0)` (`CentralMarket.W_money_linear`, `CentralMarket.cmArgmax_indep`,
  `CentralMarket.W_assets_linear`). Requiring `x, y ≥ 0` changes nothing with linear utility
  (`CentralMarket.cmValuesNonneg_eq`); what the book assumes silently is that work is unbounded:
  with a bound `ȳ` linearity holds only if the optimal holdings are affordable, and fails otherwise
  (`CentralMarket.Wlab_eq_of_interior`, `CentralMarket.Wlab_not_affine`).
* **Decentralised-market values** given terms of trade, linear under CM linearity (3.20)
  (`DecentralMarket.Vb_linear`).
* **Bargaining without a liquidity constraint.** The generalised Nash solution is `q = q*` with
  payment `(1−θ)u(q*) + θc(q*)`, unique for every `θ ∈ [0, 1]` including the corners the book's
  log first-order conditions miss (`Bargaining.nash_existsUnique`, `Bargaining.nashProduct_eq_max_iff`);
  buyer take-it-or-leave-it and the proportional solution (`Bargaining.tioli_eq_iff`,
  `Bargaining.proportional_iff`).
* **Discrete concavity.** A local maximum of a concave sequence is global; the integer maximisers
  of a concave function lie in `{⌊m*⌋, ⌊m*⌋ + 1}` (`DiscreteConcave.isMax_iff`,
  `DiscreteConcave.nat_maximiser_mem`), which makes Ch 3's two-inequality conditions sufficient.
* **The firm reinterpretation** (p. 18) `c(q) = f(1) − f(1−q)` satisfies the cost assumptions when
  `f` is strictly increasing and strictly concave; the conditions the book states are not enough
  (`Firm.FirmTech.firmCost_strictConvexOn`, `Firm.counterexample_not_monotone`).

See [docs/source-map.md](docs/source-map.md) and [docs/corrections.md](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Prefs](NREnvironment/Prefs.lean) | 84 | pp. 16–17: `DMPrefs`, surplus, `q̄`, `q*`, `c/u`, `q̂(k)`, `c⁻¹`, `u∘c⁻¹`, the `Smooth` and `BookCost` mixins, CM utility |
| [Examples](NREnvironment/Examples.lean) | 19 | p. 16: the book's functional forms as instances; the printed example's errors |
| [Env](NREnvironment/Env.lean) | 20 | p. 15 and Ch 2–3: `r`, `σ/(r+σ)`, stationary values, the partnership system |
| [Allocations](NREnvironment/Allocations.lean) | 8 | Ch 2–3: allocation sets `c(q) ≤ y ≤ k·u(q)` |
| [CentralMarket](NREnvironment/CentralMarket.lean) | 15 | Ch 3 (3.9)–(3.12), Ch 4 (4.1)–(4.4): CM linearity, holdings independent of wealth, several assets, attainment, bounded work |
| [DecentralMarket](NREnvironment/DecentralMarket.lean) | 5 | Ch 3 (3.13)–(3.23): DM values given terms of trade |
| [Bargaining](NREnvironment/Bargaining.lean) | 17 | Ch 2 (2.6)–(2.8): generalised Nash, take-it-or-leave-it, proportional |
| [DiscreteConcave](NREnvironment/DiscreteConcave.lean) | 6 | Ch 3 (3.27)–(3.28): concave sequences and integer maximisers |
| [Firm](NREnvironment/Firm.lean) | 7 | p. 18: the firm reinterpretation of the cost function |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
