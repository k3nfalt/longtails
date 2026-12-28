# Novelty assessment: SeparableLogisticLossGDHighProbability

**What is proved.** For every separable dataset of n signed rows in ℝᵈ (d ≥ n ≥ 5) with exact largest norm R and exact margin γ, constant-step full-batch GD whose step and start are drawn once from a law built from (n, d, R, γ, ε, δ) only returns a frozen last iterate with Pr[logistic loss > ε] < δ. ([theorem](../../LongTails/Theorems/SeparableLogisticLossGDHighProbability.lean), [setup](../../LongTails/Setups/SeparableLogisticLossGDHighProbability.lean), [algorithm](../../LongTails/Algorithms/JointLogistic.lean))

**Proved complexity.** With R²/γ² ≥ 64, 0 < ε < log 2 and 0 < δ < 1/1024, the number of full-gradient calls (each also returns the bit "loss ≤ ε") is

T = O(1 + (R²/γ²)·(log 2 − ε)·min{n, ε⁻¹log(2/ε)}),

independent of δ and d. The algorithm has two branches. For n ≥ ε^{-1/2} it is the deterministic zero-start run of the earlier repository theorem. For n < ε^{-1/2} the count is O(nR²/γ²); the start is uniform in a ball of radius qR and the step is nq, where q is a non-explicit, extremely large scale that depends on δ. `allowedAlgorithm` enforces constant-step GD with freezing, and compliance holds by definition.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Musat–Boumal, [arXiv 2610.26748v1](https://arxiv.org/abs/2610.26748v1) (Oct 2026, preprint), Cor. 4.2, binary case. Zero start, step γ²T/(32R²) from public parameters, deterministic | O((R²/γ²)·max{n, ε^{-1/2}}) → O(1 + (R²/γ²)(log 2 − ε)·min{n, ε⁻¹log(2/ε)}) | Factor 1/(n√ε) when n < ε^{-1/2}. Factor nε/log(2/ε) when n > ε⁻¹log(2/ε), but that part is not new here (next row) | None; their class has no d ≥ n condition | Deterministic loss ≤ ε → loss ≤ ε with probability > 1 − δ: weaker output | Random start of enormous norm; d ≥ n; exact-real arithmetic |
| Musat–Boumal, same paper, Thm 5.1 with Thm 5.2. Zero start, deterministic | ⌊4nR²/γ²⌋ + 1 for every ε, but only for steps above a threshold set by a dataset gap; Thm 5.2 shows no threshold in (n, γ) alone works → O(nR²/γ²) for n < ε^{-1/2} | None: same order | None | Step threshold needing a dataset-dependent gap → law from public parameters only, valid for all datasets; price is failure probability δ | As above |
| Repository `OracleTemplate.LogisticTargetLoss.result` and `OracleTemplate.LogisticTargetLossLowerBound.result` (commit d6f958d3, 9 Dec 2026). Zero start, one deterministic public step | n ≥ ε^{-1/2}: the same ⌈2¹⁷(R²/γ²)(log 2 − ε)·min{n, ε⁻¹log(2/ε)}⌉. n < ε^{-1/2}: at least (R²/γ²)ε^{-1/2}/e^{10³⁴} when R²/γ² ≥ ε^{-1/2}; for smaller R²/γ² the proved lower bounds do not grow with 1/ε and the upper budgets are polylogarithmic in 1/ε or larger → O(nR²/γ²) | None for n ≥ ε^{-1/2} (identical run). For R²/γ² ≥ ε^{-1/2} > n: a proved asymptotic factor 1/(n√ε), visible only past the constant e^{10³⁴}. For R²/γ² < ε^{-1/2} no separation from zero start is proved | None | Deterministic → probability 1 − δ | Changes both initialization and success criterion |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105v2), Thm 2.1. Different method: step η/L(w_t), averaged iterate | O(R²/γ²) for every ε → O(nR²/γ²) for n < ε^{-1/2} | Worse: by a factor n | None | None | Not a direct competitor inside the GD-only setup: their step needs loss values, which this oracle does not return. On the problem class it is the stronger guarantee |

**Reduction check and mechanism.** Batch-perceptron termination in O(nR²/γ²) steps (Tyurin, [arXiv 2412.08424](https://arxiv.org/abs/2412.08424), Thm 3.2–3.3; Thm 3.2 already notes nonzero starts) and finite-step shadowing (Musat–Boumal Thm 5.1) are proof ancestry. The missing step is a score gap that holds uniformly over datasets, and the companion note itself closes it for the probability criterion with a random start and one union bound over possible perceptron update counts. The Lean proof instead reuses the heavier volume-pullback argument needed by the sibling expectation theorem from the same commit.

**Search coverage (2026-12-28 UTC).** I read the cited theorem statements in arXiv HTML for Tyurin, Musat–Boumal, Zhang et al., Wu et al. (COLT 2024, Cor. 2), Gong–Li (2610.06675v1, Cor. 2.3) and Crawshaw–Liu (2602.12471v2), and searched for randomized-initialization large-step results; I found none, earlier or later. The d = 2 uniform thresholds of Crawshaw–Liu lie outside d ≥ n ≥ 5. Wen–Wen–Teng and Gong–Li's polylog(1/ε) exponents were not re-derived. The theorem entered the repository in commit 0d27ad72 (2026-12-28). The companion note's citations match the sources, with one overstatement: it says the zero-start deterministic cost diverges as ε → 0 at fixed n and R/γ, but the repository lower bound grows with 1/ε only when R²/γ² ≥ ε^{-1/2}. Its "Θ" claim relies on the separate lower-bound theorem, not assessed here. No build or audit was run.

## Conclusion

**Mostly another analysis of constant-step GD: it removes the accuracy dependence for small samples by randomizing the start, but it does not improve the complexity of the problem.**

The decisive comparison, for n < ε^{-1/2}:

| Guarantee | Gradient calls |
|---|---|
| Zero-start GD, public step (Musat–Boumal Cor. 4.2) | (R²/γ²)·ε^{-1/2} |
| Zero-start GD, dataset-tuned step (Musat–Boumal Thm 5.1) | nR²/γ² |
| This theorem: random start, public law, probability 1 − δ | nR²/γ² |
| Loss-adaptive GD with averaging (Zhang et al. Thm 2.1) | R²/γ² |

What is established is this: a constant-step GD run tuned without looking at the data reaches any target loss in O(nR²/γ²) calls with high probability. Earlier, the same count needed a step tied to a dataset-specific gap. That a deterministic public step from zero cannot match it is proved only when R²/γ² ≥ ε^{-1/2} > n (repository lower bound); Musat–Boumal's Theorem 5.2 gives a related obstruction for entering the stable region. For n ≥ ε^{-1/2} the theorem only repeats the repository's 9 December bound.

The gain is modest for three reasons. The count nR²/γ² is the known batch-perceptron bound. The probability statement follows from known shadowing arguments plus a short union bound over a random start. Loss-adaptive GD is already a factor n faster on the same data class, though with loss values that this oracle does not provide. The start and step are also astronomically large and non-explicit, so the result is a statement about exact-real GD, not a practical tuning rule.

I found no prior paper that states a uniform randomized-start bound, but a failed search does not prove priority. The claim that can be made is a uniform, data-independent version of the perceptron-time guarantee for constant-step GD, at the price of randomization and a failure probability.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
