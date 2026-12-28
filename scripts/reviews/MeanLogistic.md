# Novelty assessment: MeanLogistic

[`OracleTemplate.MeanLogistic.result`](../../LongTails/Theorems/MeanLogistic.lean) proves that constant-step full-batch logistic GD, with step and start drawn from a public law ([algorithm](../../LongTails/Algorithms/JointLogistic.lean)) and frozen at the first query with loss ≤ ε, returns a point of expected empirical logistic loss ≤ ε on every dataset of n signed rows in ℝ^d with exact radius R and exact margin γ ([setup](../../LongTails/Setups/MeanLogistic.lean); d ≥ n ≥ 5, R²/γ² ≥ 64, 0 < ε < log 2).

**Proved complexity** (calls to the oracle returning the full gradient and the bit `loss ≤ ε`; n = sample size, R = largest row norm, γ = maximum unit margin, ε = target mean loss):

  T = O(1 + (R²/γ²)·(log 2 − ε)·min{n, ε⁻¹ log(2/ε)}), with constant 2¹⁷.

For n ≥ ε^{-1/2} the law is a point mass (zero start, the step of the earlier `LogisticTargetLoss` theorem), so nothing is random. The new branch is n < ε^{-1/2}: step nq, start uniform in a ball of radius qR, with q = m⁸ fixed by a T-fold recursive schedule; the count is O(nR²/γ²), independent of ε. `allowedAlgorithm` enforces constant-step GD with freezing and last-state output, and compliance is proved; δ is a parameter but does not enter the mean criterion or the budget.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Gradient-normalized GD, w⁺ = w − η∇F/‖∇F‖, zero start, η = max(2n, 2/ε)/γ, same oracle. Elementary Novikoff argument (my derivation, below); not constant-step GD | ≤ 1.56R²/γ² + 1 → O((R²/γ²)(log 2 − ε)·min{n, ε⁻¹log(2/ε)}) | **Worse** by a factor (log 2 − ε)·min{n, ε⁻¹log(2/ε)}, i.e. ≈ n when n < ε^{-1/2}. Better only if (log 2 − ε)·min{n, ε⁻¹log(2/ε)} ≲ 2⁻¹⁷, the deterministic small-step branch | None | None: the baseline is deterministic, so it also gives mean loss ≤ ε | This result keeps one constant step; it needs randomness and an astronomically large start |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105v2) (Apr 2025), Thm 2.1; steps use the loss value | ⌈R²/γ²⌉ steps, averaged iterate, base step (4R²/γ²)log(1/ε) → as above | Not comparable in oracle units (loss values are not supplied here); their step count is smaller by the same factor | None | None | Weaker oracle here (gradient + one bit); last frozen iterate instead of an average |
| Musat–Boumal, [arXiv 2610.26748v1](https://arxiv.org/abs/2610.26748) (19 Oct 2026), Cor. 4.2 (public step γ²T/32, zero start) and Thm 5.1 (step above a dataset-dependent gap threshold) | Cor. 4.2: O((R²/γ²)·max{n, ε^{-1/2}}). Thm 5.1: ⌊4n/γ²⌋ + 1 in their normalization, i.e. O(nR²/γ²), but with a step threshold that is not uniform over datasets → O(nR²/γ²) uniformly when n < ε^{-1/2} | Within constant-step GD: factor 1/(n√ε) for n < ε^{-1/2} over Cor. 4.2. None in order over Thm 5.1 | Thm 5.1's step needs the hidden score gap δ → step and start law use only (n, d, R, γ, ε, δ) | Almost-sure loss ≤ ε → expected loss ≤ ε (weaker); zero start → random start | Exact R, γ; d ≥ n ≥ 5; exact-real arithmetic at scale q |
| Repository `OracleTemplate.RandomStartLogistic.result` ([file](../../LongTails/Theorems/RandomStartLogistic.lean)); first in commit 3295588f, 2026-12-26 (PR #355) | Same budget → same budget | None: identical | None | Pr[loss > ε] < δ → E[loss] ≤ ε, same run | Volume argument replaces the finite grid; start is a continuous draw |

**Normalized-step derivation.** With g = −∇F, G = n⁻¹Σσ(−sᵢ), and u the unit max-margin direction: ⟨g,u⟩ ≥ γG, ‖g‖ ≤ RG, and ⟨w,g⟩ = n⁻¹Σ sᵢσ(−sᵢ) ≤ 0.28. While F(w) > ε, either some score is negative (G ≥ 1/(2n)) or F ≤ 2G, so ‖g‖ ≥ γ·min{1/(2n), ε/2}. Then ⟨w_T,u⟩ ≥ ηγT/R and ‖w_T‖² ≤ 1.56Tη², hence T ≤ 1.56R²/γ². The freeze bit returns the first hit.

**Reduction check and mechanism.** The mean bound does not follow from the high-probability theorem: on the failure event the loss is only bounded by O(q), and the grid's q outgrows 1/δ. The new ingredient is the "two visits" pullback-volume estimate ([Pullback](../../LongTails/Proofs/MeanLogisticPullback.lean), [Visits](../../LongTails/Proofs/MeanLogisticVisits.lean)). Proof ancestry: Tyurin, [arXiv 2412.08424v1](https://arxiv.org/abs/2412.08424), Thms 3.2–3.3, supplies the η→∞ perceptron limit under a non-degeneracy assumption and the nR²/γ² batch-perceptron bound, not a finite-step or loss statement.

**Search coverage (2026-12-28 UTC).** Theorem statements were read through fetched HTML for Zhang et al., Tyurin, Gong–Li ([2610.06675v1](https://arxiv.org/abs/2610.06675), Cor. 2.3: C·log^p(1/ε), C ≳ nR⁴/γ⁴, zero start) and Wen–Wen–Teng ([2610.01459v1](https://arxiv.org/abs/2610.01459), Thm 1: worst-case zero-start transition Θ(log^{min(n,d)−2} η)). Musat–Boumal Thm 5.1/5.2 were seen only in summary; Cor. 4.2 verbatim. Searches for random-initialization analyses of large-step separable logistic GD found none. The theorem dates to 2026-12-27/28 (commits 72a8c43f, 57126c73); no later competitor exists. The companion note credits Zhang et al. with O(R²/γ²) but omits that a normalized step attains it under this exact oracle; its "ICML 2025" citation was not verified. The companion lower bound was not assessed; no build or audit was run.

## Conclusion

**No optimization advantage is established; what is new is an expected-loss analysis of randomly started constant-step GD.**

Under the same gradient-plus-bit oracle, a gradient-normalized step reaches loss ≤ ε deterministically:

| Method | Calls for n < ε^{-1/2} |
|---|---|
| Normalized step (elementary) | ≤ 1.56R²/γ² + 1 |
| This theorem | 2¹⁷·(R²/γ²)·(log 2 − ε)·n |

So the selected bound is larger by a factor of order n. It is smaller only when ε is within about 1/min{n, ε⁻¹log(2/ε)} of log 2, where the algorithm is the deterministic small-step rule from the repository's earlier theorem.

Inside the constant-step family there is a real gain. Zero-start analyses give (R²/γ²)·max{n, ε^{-1/2}} with a public step, or O(nR²/γ²) only with a step tuned to a hidden dataset gap; the random start gives O(nR²/γ²) uniformly, for example n = 5 with ε → 0. But that count was already obtained in the repository two days earlier with probability 1 − δ. This theorem's own increment is replacing "fails with probability < δ" by "mean loss ≤ ε" for the same run. That step is not routine, since a failed run can have enormous loss, and the volume argument handling it appears new. The search found no prior random-start result, which does not prove priority.

What can be claimed is a uniform O(nR²/γ²) expected-loss guarantee for one constant step from a huge random start, in exact arithmetic. It is not a better complexity for separable logistic regression, and the family restriction is what keeps the factor n.

**Verdict: NO IMPROVEMENT**
**Confidence: medium**
