# Novelty assessment: RandomStartLogistic

**What is proved.** Constant-step full-batch logistic GD, with the pair (step, start) drawn from a law that depends only on the public parameters, returns a point with empirical logistic loss ≤ ε with probability > 1 − δ on every separable sample with exact radius and margin. [`result`](../../LongTails/Theorems/RandomStartLogistic.lean) · [setup](../../LongTails/Setups/RandomStartLogistic.lean) · [algorithm](../../LongTails/Algorithms/RandomStartLogistic.lean)

**Proved complexity.** Let n be the number of signed rows in ℝ^d, R the exact largest row norm, γ the exact maximum margin, ε the target loss and δ the failure probability. For d ≥ n ≥ 5, R²/γ² ≥ 64, 0 < ε < log 2 and 0 < δ < 1/1024, the number of calls (full gradient plus the bit `loss ≤ ε`) is

$$O\!\left(1+\frac{R^2}{\gamma^2}\,(\log 2-\varepsilon)\,\min\{n,\ \varepsilon^{-1}\log(2/\varepsilon)\}\right),$$

with no dependence on δ or d. `allowedAlgorithm` enforces one positive step, the freeze-on-hit update and last-state output, and compliance holds by construction. Two branches exist. For n ≥ ε^{-1/2} the law is a point mass: zero start and the step of the earlier `OracleTemplate.LogisticTargetLoss.result` ([file](../../LongTails/Theorems/LogisticTargetLoss.lean), commit d6f958d3, 2026-12-09), so the bound is that theorem's first row lifted from d = n to d ≥ n, and success is sure. Only for n < ε^{-1/2} is the start random (uniform on a grid of side ⌈n(T+1)ⁿ/δ⌉+1, then scaled), and the bound there is O(nR²/γ²).

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Musat–Boumal, [arXiv 2610.26748v1](https://arxiv.org/html/2610.26748v1) (19 Oct 2026, preprint), Thm 5.1(ii) with Lemma 5.5; binary case via Prop. A.1. Zero start, sure success | O(1 + nR²/γ²) calls for every ε (their ⌊4n/γ²⌋+1 after rescaling) → O(nR²/γ²) when n < ε^{-1/2} | None: same order | None; this result adds d ≥ n, n ≥ 5, R²/γ² ≥ 64 | Step needing the sample's perceptron score gap (their eq. (21)) → step and start law computed from (n, d, R, γ, ε, δ) only. Their Thm 5.2 shows that from a zero start no threshold depending only on n and γ meets their criterion at perceptron termination | Sure success → probability > 1 − δ with δ < 1/1024; exact real arithmetic at scales of order ((T+1)ⁿ/δ)² |
| Musat–Boumal, same preprint, Cor. 4.2: step γ²T/(32R²) after rescaling, loss ≤ 512R⁴/(γ⁴T²). Zero start, public step, sure success | O((R²/γ²)max{n, ε^{-1/2}}) → the formula above | Factor 1/(n√ε) when n < ε^{-1/2}; factor nε/log(2/ε) when n > ε⁻¹log(2/ε); same order for ε^{-1/2} ≤ n ≤ ε⁻¹log(2/ε) | None | None in information. Output is weaker for n < ε^{-1/2} (high probability, random start) | As above; the n > ε⁻¹log(2/ε) gain is already in the repository theorem of 2026-12-09 |
| `OracleTemplate.LogisticTargetLoss.result`, repository, 2026-12-09. Zero start, public step, sure success, d = n | For n < ε^{-1/2}: (512n(R²/γ²)(1+½log(1/ε)))^{R²/γ²+4}, the same with exponent 2n+4, e^{2R²/γ²+10}, or 2144(R²/γ²)ε^{-1/2}, by case → O(nR²/γ²) | Better in every case with n < ε^{-1/2}: each of the four expressions is at least 2144(R²/γ²)n. Identical for n ≥ ε^{-1/2} | d = n → d ≥ n | None | Sure → high probability; random start |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/html/2504.04105v2), Thm 2.1. Not a constant-step method | O(R²/γ²) steps with step η_t depending on the loss value, averaged output → O(nR²/γ²) | Worse by a factor n | None | None | Not directly comparable in this oracle: their step needs the loss value, and here a call returns only one bit about it |

**Reduction check and mechanism.** Two published ingredients nearly give the small-n branch. Tyurin ([arXiv 2412.08424v1](https://arxiv.org/html/2412.08424v1), Thms 3.2–3.3, footnote 3) shows that the infinite-step limit of logistic GD is a batch perceptron with nR²/γ² iterations, including nonzero starts under a non-collision assumption. Musat–Boumal's Lemma 5.6 makes the tracking quantitative for a finite step. The added step is to draw the start on a public grid so that all n(T+1)ⁿ possible perceptron scores avoid a slab around zero, by a union bound. This short argument is not in either paper, and it does not follow by substitution, because both treat a zero start whose gap is fixed by the data.

**Search coverage (2026-12-26 UTC).** I read the Musat–Boumal statements of Thm 4.1, Cor. 4.2, Thm 5.1, eq. (21), Thm 5.2 and Prop. A.1, Tyurin's Section 3, and Zhang et al. Thms 2.1 and 3.2, all from arXiv HTML. Tyurin's normalized-GD Thm 6.1, Crawshaw–Liu (arXiv 2602.12471, d = 2) and Wen–Wen–Teng (arXiv 2610.01459) were checked only at summary level. Two searches for random-initialization results on large-step logistic GD found none. The theorem entered the repository in commit 3295588f (2026-12-26), after all cited papers. The companion note's citations match what I read. Its "Θ(1+κΔM)" claim relies on the sibling lower theorem, which is not assessed here. Its claim that the zero-start deterministic cost diverges as ε → 0 at fixed n and R/γ cites `LogisticTargetLossRefinedLowerBound` at commit e38531da, a file absent from this checkout; the lower budget present here ([file](../../LongTails/Theorems/LogisticTargetLossLowerBound.lean)) is constant in ε in those rows, so I did not verify that separation. I ran no build or axiom audit.

## Conclusion

**The O(nR²/γ²) accuracy-independent count is not new; what is new is achieving it with a step that does not depend on the data, at the price of a random start and a high-probability guarantee.**

The strongest baseline is Musat–Boumal (October 2026), which gives two zero-start bounds for constant-step GD:

| Step choice | Calls to reach loss ε |
|---|---|
| Data-dependent step (Thm 5.1) | O(nR²/γ²) |
| Public step (Cor. 4.2) | O((R²/γ²)max{n, ε^{-1/2}}) |
| This theorem: public step, random start, probability > 1 − δ | O(nR²/γ²) for n < ε^{-1/2} |

Against the public-step bound the gain is the factor 1/(n√ε), which grows without limit as ε → 0 at fixed n and R/γ. For n = 10, R²/γ² = 100 and ε = 10⁻⁸ the orders are 10⁶ and 10³. For n ≥ ε^{-1/2} nothing changes from the repository theorem of 9 December.

The comparison establishes that gain over the checked public-step bounds; the search, which found no randomized-start analysis, does not prove priority. The gain is modest for three reasons. The count itself was already published with a data-dependent step, and the new argument is a union bound added to a known perceptron-tracking proof. The guarantee holds only in probability and uses astronomically large steps and starts. For the problem itself, loss-adaptive steps reach O(R²/γ²), a factor n better, though with loss-value access this oracle lacks.

The claim that can be made is: constant-step GD with a data-independent random start reaches any target loss in O(nR²/γ²) calls with high probability, matching the count previously available only with a data-dependent step. Whether every zero-start public step is provably slower was not verified in this checkout.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
