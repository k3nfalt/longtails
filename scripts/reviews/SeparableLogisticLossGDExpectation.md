# Novelty assessment: SeparableLogisticLossGDExpectation (upper bound)

[`OracleTemplate.SeparableLogisticLossGDExpectation.result`](../../LongTails/Theorems/SeparableLogisticLossGDExpectation.lean) proves that constant-step full-batch logistic GD, with step and start drawn from a law that depends only on (n, d, R, γ, ε) and with freezing at the first query whose loss is ≤ ε, returns an iterate with **expected** empirical logistic loss ≤ ε on every dataset of n signed rows in ℝᵈ with exact radius R and exact margin γ ([setup](../../LongTails/Setups/SeparableLogisticLossGDExpectation.lean), [algorithm](../../LongTails/Algorithms/JointLogistic.lean)). `allowedAlgorithm` enforces this GD family and compliance is proved by `rfl`.

**Complexity.** Each call returns the full gradient and the bit `loss ≤ ε`. For d ≥ n ≥ 5, R²/γ² ≥ 64 and 0 < ε < log 2,

  T = O(1 + (R²/γ²)·(log 2 − ε)·min(n, log(2/ε)/ε)).

If n ≥ ε^{-1/2} the law is a point mass: zero start and the step of the earlier repository theorem. If n < ε^{-1/2} the bound is O(nR²/γ²) with no ε, the start is uniform in a ball of radius qR and the step is nq, where q = m⁸ and m is the least integer passing a recursive list of inequalities (`fits`). So q is non-explicit and astronomically large.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Musat–Boumal, [arXiv 2610.26748v1](https://arxiv.org/abs/2610.26748) (19 Oct 2026), Cor. 4.2 with App. A; zero start, step γ²T/(32R²)-type from public parameters. Same order in the repository: [`LogisticTargetLoss.result`](../../LongTails/Theorems/LogisticTargetLoss.lean) (9 Dec 2026) for n ≥ ε^{-1/2} | O((R²/γ²)·max(n, ε^{-1/2})) → O(1 + (R²/γ²)(log 2 − ε)·min(n, log(2/ε)/ε)) | Factor 1/(n√ε) when n < ε^{-1/2}. For n ≥ ε^{-1/2}: none beyond `LogisticTargetLoss`, whose step and budget are reused | None. Their class (‖x‖ ≤ R, margin ≥ γ, any d) contains this one | Deterministic loss ≤ ε → expected loss ≤ ε (weaker). Start is random instead of zero | Needs d ≥ n, exact R and γ, exact-real sampling at scale q |
| Musat–Boumal, same paper, Thm 5.1(ii) with gap δ of eq. (21); zero start. Limit version: Tyurin, [arXiv 2412.08424v1](https://arxiv.org/abs/2412.08424) (Dec 2024), Thms 3.2–3.3 | ≤ ⌊4nR²/γ²⌋ + 1 steps for any ε, but only for steps above a threshold depending on the dataset through δ → O(nR²/γ²) with a law fixed by public parameters | None in step count: same order | Dataset-dependent step → public law valid for every dataset. Their Thm 5.2 shows no uniform transition bound holds from zero in ℝ³ | As above: expectation instead of a sure bound | Random start is essential; q is not explicit |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105) (JMLR 2026), Thm 2.1. **Different oracle**: steps η/L(w_t)-type need loss values; output is the averaged iterate | O(R²/γ²) for every ε → O(nR²/γ²) at ε < 1/n² | Worse by a factor up to n (or log(2/ε)/ε) | None | Their bound is deterministic | This oracle is weaker: gradient plus one threshold bit |
| Kale–Manupriya–Marion–Bach–Raj, [arXiv 2602.18946v2](https://arxiv.org/abs/2602.18946) (Feb 2026), Thm 3.3. Gradient-only, increasing schedule from γ, last iterate | exp(−c t^{1/3}) loss, i.e. O(log³(1/ε)/c³); c ≈ γ^{2/3}/R^{2/3} was not verified → as above | Not established. If c is as stated: better only when min(n, log(2/ε)/ε) < log³(1/ε), worse otherwise | None | Their bound is deterministic and monotone | Their steps vary with t, so outside this family |

**Reduction check.** The n ≥ ε^{-1/2} branch is the earlier repository theorem. The n < ε^{-1/2} branch does not follow by substitution: Tyurin's reduction to the batch perceptron is a limit η → ∞ for one non-degenerate dataset, and Musat–Boumal's finite threshold depends on δ. The new step is the volume-pullback estimate (`MeanLogisticPullback`, `MeanLogisticVisits`) that bounds, uniformly over datasets, the probability of two near-boundary visits strongly enough to pay for losses of size q. The potential argument giving O(nR²/γ²) is the Novikoff-style bound of Tyurin Thm 3.3.

**Search coverage (2026-12-28 UTC).** I read fetched text of Musat–Boumal (Cor. 4.2 proof and Thm 1.4 verbatim; Thms 5.1–5.2 through summaries), Zhang et al. Thm 2.1, Kale et al. Thm 3.3 and Tyurin Thms 3.2–3.3, and searched for random-initialization results; none was found, only a conjecture for the regularized case in [arXiv 2506.02336](https://arxiv.org/abs/2506.02336). Gong–Li and Wen–Wen–Teng were taken from the earlier repository review. Kale et al.'s constants and Zhang et al.'s lower bound (Thm 3.2) were not verified. The result entered in commit 0d27ad72 (28 Dec 2026), after all cited papers. The companion note omits Kale et al.; its link to `LogisticTargetLossRefinedLowerBound` points to a file not in this tree. The paired lower bound is a separate theorem and is not assessed. No build or audit was run.

## Conclusion

**No problem-class improvement; the gain is inside the constant-step GD family, bought by a random start and an expectation criterion.**

For methods that may use loss values, Zhang et al. already reach any ε in O(R²/γ²) steps. This theorem needs up to n times more. Its oracle is weaker (gradient and one bit), but a comparison under exactly that oracle with Kale et al. is unresolved.

Within constant-step GD the comparison does prove a gain over bounds whose step is fixed by public parameters:

| n < ε^{-1/2} | steps |
|---|---|
| Musat–Boumal Cor. 4.2, zero start, sure bound | (R²/γ²)·ε^{-1/2} |
| This theorem, random start, expected loss | n·R²/γ² |

For example n = 5 and ε = 10⁻¹² gives a factor of order 10⁵. The count nR²/γ² itself is not new: Musat–Boumal Thm 5.1 and Tyurin's perceptron limit give it from zero, with a step that depends on the dataset. What is added is a single public law that works for all datasets, which their Thm 5.2 suggests is impossible from zero. For n ≥ ε^{-1/2} nothing changes relative to the repository's 9 December theorem.

The search found no earlier random-start guarantee, but this is not proof of priority. The scale q is non-explicit and enormous, and the freezing bit is not part of standard GD. What can be claimed is a uniform, ε-free O(nR²/γ²) expected-loss bound for randomly started constant-step GD when n < ε^{-1/2}. The gain is limited because the step count was known per dataset and stronger methods need only R²/γ².

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
