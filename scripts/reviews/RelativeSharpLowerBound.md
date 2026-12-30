# Novelty assessment: `RelativeSharpLowerBound`

[`LongTails.Theorems.RelativeSharpLowerBound.result`](../../LongTails/Theorems/RelativeSharpLowerBound.lean) proves `NonConvergence` on the [high-dimensional relative-sharp setup](../../LongTails/Setups/RelativeSharpHighDimensional.lean) (base class: [`RelativeSharp`](../../LongTails/Setups/RelativeSharp.lean)): for every randomized algorithm and every call count below the budget, some convex, `L`-Lipschitz, `μ`-sharp objective with a deterministic `α`-relative subgradient oracle defeats expected distance `ε` to the solution set. It is a lower bound, so it constructs no solving method; the matching upper bound is [`RelativeSharp.result`](../../LongTails/Theorems/RelativeSharp.lean) with [this algorithm](../../LongTails/Algorithms/RelativeSharp.lean).

**Necessary budget.** With `L` the Lipschitz constant, `μ` the sharpness (`f − f* ≥ μ·dist(x, X*)`), `D ≥ dist(x₀, X*)`, `ε` the target expected distance, and `α` the relative error (`‖G(x) − g‖ ≤ α‖g‖` for some `g ∈ ∂f(x)`, one fixed map `G`, no function values):

$$N_{\rm LB}=\Big\lfloor \frac{\log(D/\varepsilon)}{1024\,(\mu/L-\alpha)^2}\Big\rfloor+1=\Omega\!\Big(1+\frac{\log(D/\varepsilon)}{(\mu/L-\alpha)^2}\Big).$$

Domain: `0 ≤ α < μ/L ≤ 1/64`, `16ε ≤ D`, and `d ≥ N_LB·⌈4096(N_LB+1)²(D/(ε(μ/L−α)³))²⌉`. The dimension requirement forces `log(D/ε) ≤ ½·log d`, so nothing is proved for fixed `d` as `ε → 0`. Introduced in commit `b9a81de5` (2026-12-25) together with the upper bound `⌈8·log(D/ε)/(μ/L−α)²⌉`; the pair differs by the constant 8192 and by the lower bound's extra restrictions.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Wang, [arXiv:2512.13863v1](https://arxiv.org/abs/2512.13863) (15 Dec 2025, preprint), Thm 2 + Lemma 1, linear error bound. Special-case baseline: exact oracle (`α = 0`), span methods only. | Necessary `2·log(D/ε)/log(1/(1−μ²/L²)) ≈ 2L²·log(D/ε)/μ²` → `log(D/ε)/(1024(μ/L−α)²)`. Applies here by inclusion (an exact oracle is admissible for every `α ≥ 0`). | Order gain by the factor `(μ/L)²/(μ/L−α)²`, unbounded as `α ↑ μ/L`; none in order for `α ≤ μ/(2L)`. Numerically larger only when `μ/L − α < μ/(45L)`. At `α = 0`: worse by the constant 2048. | Algorithm class: subgradient-span methods → arbitrary randomized algorithms. Hard oracles: exact → pointwise relative error `α`. | None (same distance criterion; expected rather than deterministic). | Needs `μ/L ≤ 1/64`, `ε ≤ D/16`, and `d ≳ (D/ε)²` up to powers of `N_LB`, versus `d ≥ N+1`; no function values in the oracle. |
| Repository: `LongTails.Theorems.SharpLipschitzConvexLowerBound.result`, [file](../../LongTails/Theorems/SharpLipschitzConvexLowerBound.lean) (commit `c3a26ec9`, 2026-11-20). Special-case baseline: exact values and subgradients. | Objective gap `ε_f`: `(L/μ)²(1+log(μD/ε_f))/4608`. Since distance `ε` implies gap `Lε`, this gives `(L/μ)²(1+log(D/ε)−log(L/μ))/4608` for the present criterion → `log(D/ε)/(1024(μ/L−α)²)`. | Same factor `(μ/L)²/(μ/L−α)²`, when `μ/L−α ≪ μ/L`; additionally removes the `−log(L/μ)` loss of the conversion. None in order when `α ≤ μ/(2L)` and `D/ε ≥ (L/μ)²`. | Hard oracles exact → pointwise relative error `α`; both cover all randomized algorithms. | Objective-gap lower bound → direct distance lower bound (the old one transfers only with the logarithmic loss shown). | Oracle here returns no values, so the bound is for weaker access; both need dimension polynomial in `D/ε`. |
| Vasin–Gasnikov, [arXiv:2611.38643v1](https://arxiv.org/abs/2611.38643) (28 Nov 2026, preprint), Thm 4.1. | Not comparable: smooth strongly convex quadratics, linear-span methods, rate `((L̂^γ−μ̂^γ)/(L̂^γ+μ̂^γ))^N`. | Not comparable: no common class (a differentiable function has no sharp isolated minimum). | Incomparable classes. | None. | Not applicable. |

Gösgens–Van Parys ([arXiv:2510.03072v1](https://arxiv.org/abs/2510.03072), Thm 1) bound a total budget `Σ‖e_k‖² ≤ γ²` without sharpness for cone-condition methods; not comparable. Nedić–Bertsekas (Math. Program. 2010, §3, Lemma 3.1, Props. 3.1–3.2) give only asymptotic convergence of the subgradient method under absolute noise `R < μ` and state that they do not know whether their bounds are sharp for `R > 0`; this is ancestry of the upper bound, not a lower bound. The repository's `RobustPolyak.result` (2026-10-14) is an upper bound with a `(μ−ρ)⁻²` factor under absolute error and value information.

**Reduction check.** Inclusion of the exact oracle yields only `log(D/ε)/(μ/L)²`. The obvious strengthening—add a hidden radial term `a‖x−x*‖` to a clean hard instance and report only the clean subgradient—fails on the clean instance's own cone piece, where the hidden part is a fraction `a/(a+μ')` of the subgradient, far above `α` (my check, not formalized). The proof instead hides a perpendicular-norm term kept orthogonal to the visible part ([instance](../../LongTails/Proofs/RelativeSharpInstance.lean)) and controls which piece is active through a word-tree union bound ([tree](../../LongTails/Proofs/RelativeSharpTree.lean)); resisting chains and random hidden directions are standard ancestry.

**Search coverage.** 2026-12-25 UTC: arXiv and web searches on inexact/relative-error subgradients, sharp minima, and oracle lower bounds, plus the repository's sharp and relative-error theorems. Read: Wang (HTML), Nedić–Bertsekas §3 and Gösgens–Van Parys (PDF text), Vasin–Gasnikov and Vasin et al. 2503.06628v3 (partly truncated HTML). Not verified: Nemirovski–Nesterov (1985), Polyak's 1987 book, and full texts of Stonyakin et al. No build or axiom audit was run. The companion note's citations check out; its statement that `α = μ/L` is "exactly" critical for `α ≥ μ/L` is an inclusion argument outside the Lean range, and its `Θ` rate holds only for `μ/L ≤ 1/64` in the large-dimension regime.

## Conclusion

**Yes—near the threshold `α → μ/L`, this is a strictly larger necessary budget than any earlier lower bound I could find.**

The strongest earlier bounds are the exact-oracle ones: Wang's for span methods and the repository's randomized bound from November 2026. Both transfer to this noisy model by inclusion, and neither sees `α`:

| | Necessary calls (order) |
|---|---|
| Exact-oracle bounds, transferred | `log(D/ε)·(L/μ)²` |
| This theorem | `log(D/ε)/(μ/L−α)²` |
| Companion upper bound | `8·log(D/ε)/(μ/L−α)²` |

For example, with `μ/L = 1/64` and `α = (1−τ)/64`, the old bounds stay at `4096·log(D/ε)` times their own constants while the new one is `4·log(D/ε)/τ²`, which diverges as `τ → 0` and is matched by the upper bound up to the constant 8192. When `α ≤ μ/(2L)` nothing is gained in order, and at `α = 0` the constant is worse than Wang's.

The comparison proves the gain; the search only failed to find a prior noisy lower bound, which is not proof that none exists, and two classical sources were not checked. The result is restricted to `μ/L ≤ 1/64`, `ε ≤ D/16`, and a dimension at least of order `(D/ε)²`, so it says nothing about fixed dimension or about `α ≥ μ/L` directly. I did not find a routine reduction that produces the `(μ/L−α)⁻²` factor.

What can be claimed: in high dimension, the `(μ/L−α)⁻²·log(D/ε)` cost of relative subgradient error under sharpness is unavoidable for every randomized algorithm, tight up to a constant.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**

**Confidence: medium**
