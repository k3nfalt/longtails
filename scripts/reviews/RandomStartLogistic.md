# Novelty assessment: RandomStartLogistic

**What is proved.** [`OracleTemplate.RandomStartLogistic.result`](../../LongTails/Theorems/RandomStartLogistic.lean) concerns full-batch logistic GD with one constant step, where the pair (step, start) is drawn from a law depending only on the public parameters. It shows that the last iterate has empirical logistic loss above ε with probability below δ, on every separable sample with n rows in ℝ^d, exact largest row norm R and exact margin γ. Each call returns the full gradient and the bit `loss ≤ ε`, and the iterate freezes on a hit ([setup](../../LongTails/Setups/RandomStartLogistic.lean), [GD model](../../LongTails/Setups/MeanLogistic.lean), [algorithm](../../LongTails/Algorithms/JointLogistic.lean)). `allowedAlgorithm` enforces this GD family and compliance holds by `rfl`.

**Proved complexity.** For d ≥ n ≥ 5, R²/γ² ≥ 64, 0 < ε < log 2 and 0 < δ < 1/1024, the number of full-gradient calls is

$$T=O\Big(1+\frac{R^2}{\gamma^2}\,(\log 2-\varepsilon)\,\min\{n,\ \varepsilon^{-1}\log(2/\varepsilon)\}\Big),$$

independent of δ and d. The algorithm has two branches:

- **n ≥ ε^{-1/2}:** the law is a point mass at zero start with the step of the earlier repository theorem [`LogisticTargetLoss.result`](../../LongTails/Theorems/LogisticTargetLoss.lean) (commit d6f958d3, 2026-12-09). Nothing new is proved here.
- **n < ε^{-1/2}:** the budget is O(nR²/γ²). The start is uniform in a ball of radius qR and the step is nq. The scale q is the least integer passing a T-fold recursive list of inequalities (`fits`), so it is astronomically large and has no closed form.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Musat–Boumal, [arXiv 2610.26748v1](https://arxiv.org/abs/2610.26748) (19 Oct 2026, preprint), Cor. 4.2 with Prop. A.1. Zero start, public step η ∝ γ²T | O((R²/γ²)·max(n, ε^{-1/2})) → O(1 + (R²/γ²)(log 2 − ε)·min(n, ε⁻¹log(2/ε))) | Factor 1/(n√ε) when n < ε^{-1/2}. For n ≥ ε^{-1/2} the only gains are those of the 9 December repository theorem | None: same sample class | Deterministic loss ≤ ε → loss ≤ ε with probability > 1 − δ (weaker) | Random start at an astronomically large scale; exact real arithmetic; d ≥ n |
| Musat–Boumal, same preprint, Thm 5.1(ii). Zero start, step above a threshold built from the perceptron score gap of eq. (21) | ⌊4nR²/γ²⌋ + 1 → O(nR²/γ²) when n < ε^{-1/2} | None: same order | None | Step needs a data-dependent gap → step and start law need only (n, d, R, γ, ε, δ). Their Thm 5.2 shows no zero-start threshold in (n, γ) alone exists | Failure probability δ instead of none |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105) (Apr 2025), Thm 2.1. Not constant-step: step η/L(w_t) uses loss values | O(R²/γ²) → O(nR²/γ²) when n < ε^{-1/2} | Worse by a factor of order min(n, ε⁻¹log(2/ε)) | None | Averaged iterate → last iterate | Their oracle is stronger (loss value, not one bit) and their method lies outside the constant-step family |
| Repository, [`LogisticTargetLossLowerBound.result`](../../LongTails/Theorems/LogisticTargetLossLowerBound.lean) (d6f958d3, 2026-12-09): lower bound for every zero-start constant step | ≥ (R²/γ²)ε^{-1/2}/e^{10³⁴} when n < ε^{-1/2} ≤ R²/γ² → ≤ 2¹⁷nR²/γ² | Randomizing the start beats every zero-start step once ε^{-1/2} > 2¹⁷e^{10³⁴}·n | None | Almost-sure → probability 1 − δ | Asymptotic separation only, because of the constants |

**Reduction check and ancestry.** The O(nR²/γ²) count is the classical batch-perceptron bound. Tyurin ([arXiv 2412.08424v1](https://arxiv.org/abs/2412.08424), Dec 2024, Thms 3.2–3.3) shows that zero-start GD tends to the batch perceptron as the step tends to infinity for non-degenerate data, and states the nR²/μ² bound. That limit is not uniform over samples (Musat–Boumal Thm 5.2), so the theorem does not follow by substitution. The added step is a quantitative anti-concentration bound for a random start, uniform over all reachable perceptron states. The Lean proof does this through visit counting and volume pullbacks, because it shares the law with the expected-loss sibling [`MeanLogistic.result`](../../LongTails/Theorems/MeanLogistic.lean). The companion note's shorter grid argument (`grid_upper`) is a union bound over at most (T+1)ⁿ count vectors.

**Search coverage (2026-12-28 UTC).** I read the theorem statements of Musat–Boumal, Tyurin, Zhang et al., Gong–Li ([2610.06675v1](https://arxiv.org/abs/2610.06675)) and Wen–Wen–Teng ([2610.01459v1](https://arxiv.org/abs/2610.01459)) through fetched HTML. Parts of the appendices and Zhang et al.'s Theorem 3.2 were seen only in summary. All five use zero start, and two searches for random or perturbed starts in this setting found nothing. I did not verify whether a gradient-only method reaches O(R²/γ²) under this exact oracle. The result first appeared in repository commit 3295588f (2026-12-26) and the selected file dates from 57126c73 (2026-12-28), both after all cited papers. The companion note's citations check out. It mostly describes the grid construction, whereas the public theorem uses the ball law. I ran no build or audit.

## Conclusion

**No better way to solve the problem is established; what is new is that constant-step GD with a random start gets an accuracy-independent call count from public parameters alone.**

The gain is real inside the constant-step family and only when n < ε^{-1/2}:

| Method | Calls for n < ε^{-1/2} |
|---|---|
| Zero-start constant step, public parameters (Musat–Boumal Cor. 4.2) | O((R²/γ²)·ε^{-1/2}) |
| Zero-start constant step tuned to a data-dependent gap (Musat–Boumal Thm 5.1) | O(nR²/γ²) |
| This theorem: random start, public parameters | O(nR²/γ²) |
| Loss-adaptive steps (Zhang et al. Thm 2.1) | O(R²/γ²) |

So the theorem does not lower the best known count for constant-step GD on a given sample, and it is a factor n above adaptive steps. It removes the need to know the sample's score gap, and Musat–Boumal showed that this need cannot be removed from zero start. For n ≥ ε^{-1/2} it repeats an earlier repository bound.

The price is substantial. Success holds only with probability 1 − δ, and the start radius and step are astronomically large. In that regime GD is imitating the batch perceptron, whose nR²/γ² bound is classical.

The comparison proves a 1/(n√ε) gain over the best public zero-start bound. The search found no earlier random-start result, which supports priority without proving it. The claimable contribution is a uniform, public-parameter version of a known perceptron-limit rate for randomized constant-step GD. The gain is modest because the rate is already attained per sample, stronger methods need n times fewer calls, and the criterion is weakened.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**. **Confidence: medium**
