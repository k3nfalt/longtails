# Novelty assessment: `JointLogistic`

[`result`](../../LongTails/Theorems/JointLogistic.lean) proves that frozen constant-step GD on separable logistic regression, with the step and start drawn from one public law, returns after the budget an output with integrable loss, mean loss ≤ ε **and** P(loss > ε) < δ, on every dataset with exact radius R and margin γ ([setup](../../LongTails/Setups/JointLogistic.lean), [model](../../LongTails/Setups/MeanLogistic.lean), [algorithm](../../LongTails/Algorithms/JointLogistic.lean)).

**Proved complexity** (full-gradient calls, each also returning the bit `loss ≤ ε`):

$$O\big(1+(R^2/\gamma^2)\,(\log 2-\varepsilon)\,\min\{n,\ \varepsilon^{-1}\log(2/\varepsilon)\}\big),$$

with constant 2¹⁷ and no dependence on δ or d. Here n is the number of rows, R the largest row norm, γ the max margin, ε the target loss, δ the failure probability. Domain: d ≥ n ≥ 5, R²/γ² ≥ 64, 0 < ε < log 2, 0 < δ < 1/1024. `allowedAlgorithm` enforces the update family (`∃ P, A = gd p P`) and compliance is by `rfl`. For n ≥ ε^{-1/2} the law is a point mass at zero start with a public step, so the run is deterministic. For n < ε^{-1/2} the start is uniform in a ball of radius qR and the step is nq, where q = m⁸ and m is the least integer passing a recursive public schedule of depth T. This q is astronomically large and the model uses exact reals.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository `OracleTemplate.RandomStartLogistic.result`, `LongTails/Theorems/RandomStartLogistic.lean` at commit 3295588f (PR #355, 2026-12-26; not on this branch) | ⌈2¹⁷(R²/γ²)(log 2 − ε)·min(n, ε⁻¹log(2/ε))⌉ → identical formula | None: same budget | None: same parameters, instances, oracle and algorithm class | P(loss > ε) < δ → the same plus E[loss] ≤ ε for the same output. Not a direct conversion: the earlier failure event has loss up to order q, and q grows with 1/δ | New start law and scale schedule; q larger still |
| Musat–Boumal, [arXiv 2610.26748v1](https://arxiv.org/html/2610.26748v1) (19 Oct 2026), Cor. 4.2, rescaled by R; zero start, step γ²T/(32R²), loss ≤ 512R⁴/(γ⁴T²) surely, which implies both criteria | O((R²/γ²)·max(n, ε^{-1/2})) → O((R²/γ²)(log 2 − ε)·min(n, ε⁻¹log(2/ε))) | Factor about 1/(n√ε) when n < ε^{-1/2} (beyond constants when ε^{-1/2} ≳ 2¹³n). Factor nε/log(2/ε) when n > ε⁻¹log(2/ε). Both gains already hold in PR #355 | None | Worse: sure bound → mean and probability only | Random start required; exact-real scales |
| Musat–Boumal, same paper, Thm 1.4 / 5.1 (statement of 5.1 read through a summary) | ⌊4nR²/γ²⌋+1 steps for any ε, but only for steps above a dataset-dependent threshold → O(nR²/γ²) with a public law | None in order | Step threshold depending on a data gap → law depending on (n, d, R, γ, ε, δ) only. Their Thm 5.2 excludes a uniform threshold from zero start. Already in PR #355 | Worse: sure → mean and probability | As above |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/html/2504.04105v2), Thm 2.1 (JMLR 2026). Different method: steps scaled by the current loss, averaged output | O(R²/γ²) for every ε, surely → the bound above | **Worse** by up to a factor n(log 2 − ε) | None | None | Their method needs loss values, not the bit, and is not constant-step GD |

**Reduction check.** Applying PR #355 at a smaller δ′ does not give the mean bound. Outputs frozen at loss in (ε/2, ε] leave no slack, and the failure loss is bounded only by a multiple of q, which depends on δ′. The new step is a volume pullback estimate showing that loss above ε/2 has probability ≤ 1/8 and that q·P(loss > ε) is small; I did not re-derive it and ran no build or audit. Proof ancestry: the nR²/γ² count is the batch-perceptron mistake bound ([Tyurin, arXiv 2412.08424v1](https://arxiv.org/html/2412.08424v1), Thms 3.2–3.3, an infinite-step limit under a no-ties condition), and the coarse regime reuses `LogisticTargetLoss`.

**Search coverage (2026-12-27 UTC).** I searched arXiv, PMLR and JMLR for large-step, random-start and expected-loss GD on separable logistic regression. I found no randomized-start or mean-criterion guarantee outside this repository. Theorem statements were read through fetched HTML, part of it summarized: Musat–Boumal Thm 5.1/5.2, Zhang et al. Thm 3.2 and the logistic form of their Thm 2.1 are unverified verbatim. The companion note is consistent with the Lean statement. Its "Θ(1+κΔM)" claim holds only within frozen constant-step GD and rests on the separate `MeanLogisticLowerBound`.

## Conclusion

**No complexity gain over the day-earlier repository theorem: the same budget now also controls the mean loss.**

The closest baseline is `RandomStartLogistic.result` (PR #355, 26 Dec 2026). It has the identical call budget for the same algorithm class and guarantees only P(loss > ε) < δ. The selected theorem adds E[loss] ≤ ε for the same output.

| | Calls to loss ε when n < ε^{-1/2} |
|---|---|
| Public constant step, zero start (Musat–Boumal Cor. 4.2) | O((R²/γ²)·ε^{-1/2}) |
| PR #355 and this theorem (random start) | O((R²/γ²)·n) |
| Loss-adaptive steps (Zhang et al. Thm 2.1) | O(R²/γ²) |

The comparison shows a real gain over published constant-step bounds, for example n = 5 and ε = 10⁻²⁰. That gain belongs to PR #355, and it comes with a weaker, randomized guarantee. Against the problem class the result loses a factor of up to n to adaptive steps.

The mean bound is not an automatic corollary of the probability bound, so the extra argument has content. It leaves the rate, instance class and oracle unchanged, and it relies on astronomically large exact-real scales. My search found no competing external result, which does not prove priority.

What can be claimed is a stronger output criterion for randomized-start constant-step GD at an unchanged budget, optimal within that method class given the paired lower bound.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
