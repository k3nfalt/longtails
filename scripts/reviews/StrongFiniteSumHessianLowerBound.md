# Novelty review: StrongFiniteSumHessianLowerBound

[`result`](../../LongTails/Theorems/StrongFiniteSumHessianLowerBound.lean) concerns the [setup](../../LongTails/Setups/StrongFiniteSumHessian.lean), which reuses the oracle of [ConvexFiniteSumMeanSquareHessian](../../LongTails/Setups/ConvexFiniteSumMeanSquareHessian.lean). The algorithm class is unrestricted (default `allowedAlgorithm`). The theorem proves the following. Take any randomized algorithm that adaptively queries a pair (component, point) and receives that component's exact value, gradient and full Hessian. Then for every fixed cap below the budget, some seed-independent instance has expected gap `E[F(output) − F(x*)] > ε`.

**Necessary budget.** The parameters are:
- `n` components and dimension `d ≥ 1`;
- `F = (1/n)Σfᵢ`, where `F − μ‖·‖²/2` is convex;
- `(1/n)Σ‖∇²fᵢ(x)−∇²fᵢ(y)‖² ≤ H²‖x−y‖²`;
- a minimizer with `‖x*‖ ≤ R`;
- target accuracy `ε`.

There is no gradient-Lipschitz bound and no restriction on dimension. The bound is

  Ω( n·[ 1 + min{ (HR³/(√n(ε+μR²)))^{2/7}, (d/n³)^{1/10} } + log(1 + log(1 + μ·min{R², nμ²/H²}/ε) / (1 + log₊(μ√n/(HR)))) ] ),

where `log₊ = max{0, log}`. The Lean constant `2⁻²⁴` makes the bound purely asymptotic. When `R ≥ μ√n/H`, the last term is `log log(nμ³/(H²ε))`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Kornowski–Shamir, [arXiv:2010.06642v2](https://arxiv.org/abs/2010.06642) (2021), Thm 1 with k=2; Arjevani–Shamir–Shiff, [arXiv:1705.07260v2](https://arxiv.org/abs/1705.07260) (Math. Prog. 2019), Thm 1. **Restriction: n=1, deterministic algorithms.** | Ω((HR/μ)^{2/7} + log log(μ³/(H²ε))), high d → at n=1: Ω(1 + min{(HR³/(ε+μR²))^{2/7}, d^{1/10}} + log log(μ³/(H²ε))) for R ≥ μ/H | None: same order at n=1, given d ≥ (HR/μ)^{20/7} and ε ≤ μR² | Deterministic → randomized algorithms. KS footnote 2 says this extension is possible but did not prove it. | None | The global term vanishes unless d ≳ (HR/μ)^{20/7}. The local term holds even for d=1. |
| Direct sum of n one-dimensional deterministic log log instances (Nemirovsky–Yudin §8.1.1 as quoted by ASS; my reduction, unpublished baseline). **Restriction: deterministic algorithms, d ≥ n.** | Ω(n log log(n²μ³/(H²ε))), but only if R ≳ nμ/H. For μ√n/H ≤ R ≪ nμ/H, per-block Newton solves each block in O(1+log(1+log(nμR²/ε)/log(nμ/(HR)))) calls. → Ω(n log log(nμ³/(H²ε))) once R ≥ μ√n/H | Example: R = μ√n/(H log n), ε = μR²n^{−a}. Direct sum O(n) → this result Ω(n log log n). That is a log log n factor. | Radius threshold for the n·log log regime: nμ/H → μ√n/H. Dimension d ≥ n → any d. | Deterministic → randomized algorithms | Matches the reduction (up to constants) when R ≳ nμ/H |
| Arjevani–Shamir, [ICML 2017](https://proceedings.mlr.press/v70/arjevani17a.html), Thms 2–3 | Ω(n + √(nL/μ) log(·)) for L-smooth quadratic components, under span-type Assumption 1 → not transferable | Not comparable: for unrestricted algorithms on this class, n full-Hessian calls solve quadratics exactly | Not comparable: L-smooth components with restricted algorithms, versus Hessian-Lipschitz components with unrestricted algorithms | None | None |

**Gap to upper bounds.** A full scan simulates one exact second-order query on `F`, at a cost of `n` calls. By Jensen, `∇²F` is `H`-Lipschitz. KS Thm 2 then gives

  Õ(n[(HR/μ)^{2/7} + log log(μ³/(M²ε))]),

where `M = ‖∇²F(x*)‖` and the hidden factors are logarithmic in `M` (their Assumption 2 and Remark). Separately, cubic Newton reaches the quadratic-convergence region `‖x−x*‖ ≤ μ/H` in an `ε`-independent number of passes. For fixed `n, μ, H, R` and `ε → 0`, this shows `Θ(n log log(1/ε))` for all randomized algorithms. Previously only `Ω(n + log log(1/ε))` was known (deterministic for the second term). The global term still has a gap of `n^{1/7}`, even at large d. The note's `O(n log log n)` upper sketch at `R ≈ μ√n/H` is not formalized, and I did not verify it.

**Reduction check and ancestry.** The `min{K,D}` term is a routine corollary. It comes from the repository's [ConvexFiniteSumMeanSquareHessianLowerBound](../../LongTails/Theorems/ConvexFiniteSumMeanSquareHessianLowerBound.lean) (`d07e227c`, 2026-11-21) via `+μ‖x‖²/2` regularization at tolerance `ε+μR²`. The `n` term is the usual scan bound. The local term is not given by either reduction above. It uses two new ingredients:
- a nested tree of C³ bumps, where each scale's displacement is hidden in one random component, with radius recursion `s ↦ s²/(2⁴⁸μ√n/H)` ([NestedComponentTree](../../LongTails/Proofs/NestedComponentTree.lean));
- a string-counting argument that handles adaptive queries skipping levels ([NestedComponentSearch](../../LongTails/Proofs/NestedComponentSearch.lean)).

Woodworth–Srebro-style component hiding is proof ancestry only.

**Search coverage.** I searched arXiv, PMLR and the web on 2026-12-19 for strongly convex finite-sum, higher-order and randomized second-order lower bounds. I read KS and ASS Theorem 1 in full text, and AS 2017 Theorems 2–3 via arXiv HTML. I found no prior randomized or finite-sum strongly convex local lower bound. The result was introduced in `16a8144e` (2026-12-19). Some sources remain unverified:
- Agarwal–Hazan ([arXiv:1710.10329](https://arxiv.org/abs/1710.10329)): I did not check for a strongly convex local term.
- Nemirovsky–Yudin §8.1.1: I know it only through ASS's description.
- Dorn (arXiv:2612.25554), cited by the note.
- The October 2026 preprints: I relied on the prior repository review.

The note's novelty claim agrees with the Lean statement.

## Conclusion

**Yes, but the gain is only a doubly logarithmic factor: the local cost is now `n × log log` instead of `n + log log`, for every randomized algorithm and in every dimension.**

The strongest baselines are Kornowski–Shamir and Arjevani–Shamir–Shiff (single function, deterministic). On top of the `n`-call scan, they give

  Ω(n + log log(μ³/(H²ε)))  →  Ω(n · log log(nμ³/(H²ε)))   (R ≥ μ√n/H, any d ≥ 1).

Full Newton passes cost `O(n log log(1/ε))`, so the result makes the `ε`-dependence tight for fixed other parameters. For deterministic algorithms with `d ≥ n` and `R ≳ nμ/H`, a direct sum of one-dimensional instances already gives the same order. The theorem's added content is randomization, dimension-free hardness, and a smaller threshold `μ√n/H`. Between those thresholds the direct sum gives only `O(n)`, and the theorem gives an extra `log log n` factor.

The polynomial term `n^{6/7}(HR/μ)^{2/7}` (at large d) is inherited from an earlier repository lower bound by regularization. A gap of `n^{1/7}` to known upper bounds remains. The nested-bump construction and the skip-level counting appear new. My search found no prior result, but the literature on this exact class is only weeks old.

What can be claimed: the first randomized, dimension-free `Ω(n log log)` local lower bound for strongly convex finite sums with mean-square-Lipschitz Hessians. It is technically new, but the established improvement over prior bounds is at most a `log log` factor.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
