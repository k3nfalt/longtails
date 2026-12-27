# Novelty assessment: `MeanLogisticLowerBound`

[`result`](../../LongTails/Theorems/MeanLogisticLowerBound.lean) is a lower bound (`NonConvergence`) for constant-step full-batch GD on separable logistic regression. The step η > 0 and start w₀ are drawn from any joint law fixed before the data are seen, and GD freezes at the first query with loss ≤ ε. For every valid parameter choice and every budget below the threshold, some dataset makes the expected output loss exceed ε, or non-integrable. Setup and algorithm class (`gd`, enforced by `allowedAlgorithm`): [`MeanLogistic`](../../LongTails/Setups/MeanLogistic.lean); hard family: [`MeanLogisticFamily`](../../LongTails/Proofs/MeanLogisticFamily.lean).

**Proved necessary number of calls** (each call returns the full gradient and the bit `loss ≤ ε`):

$$
T \;\ge\; \Big\lceil 2^{-160}\,\frac{R^2}{\gamma^2}\,(\log 2-\varepsilon)\,\min\Big\{n,\ \frac{\log(2/\varepsilon)}{\varepsilon}\Big\}\Big\rceil .
$$

Here n is the number of rows, d ≥ n ≥ 5 the dimension, R the exact largest row norm, γ the exact maximum margin with R²/γ² ≥ 64, and 0 < ε < log 2 the target for the mean loss. The parameter δ is carried in the setup but not used by the criterion. The threshold equals 1 (it excludes only zero calls) unless (R²/γ²)(log 2 − ε)·min{n, log(2/ε)/ε} > 2¹⁶⁰.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| `RandomStartLogisticLowerBound.result`, [PR #355](https://github.com/k3nfalt/longtails/pull/355) (repository, open PR, 26 Dec 2026; one day earlier). Same algorithm class, data class and oracle | Needs ⌈2⁻¹⁰⁰(R²/γ²)(log 2−ε)min{n, log(2/ε)/ε}⌉ calls to get Pr[loss > ε] < δ → ⌈2⁻¹⁶⁰(R²/γ²)(log 2−ε)min{n, log(2/ε)/ε}⌉ calls to get mean loss ≤ ε | None: same order. For ε ≤ (log 2)/2052 the mean bound follows from PR #355 with constant 2⁻¹¹⁴ (reduction below) | None | Criterion: failure probability < δ → mean loss ≤ ε (neither implies the other). New content only for ε ∈ ((log 2)/2052, log 2), where the bound reads Ω((R²/γ²)(log 2−ε)) | Constant 2⁻⁶⁰ smaller |
| `LogisticTargetLossLowerBound.result`, [file](../../LongTails/Theorems/LogisticTargetLossLowerBound.lean) (repository, commit d6f958d3, 9 Dec 2026). Special case: w₀ = 0, deterministic η | For ε ≥ 1/n²: 2⁻⁴²(R²/γ²)(log 2−ε)min{n, log(2/ε)/ε} → same formula with 2⁻¹⁶⁰ | None for ε ≥ 1/n². For ε < 1/n² the zero-start bound is larger (e.g. Ω(R²/(γ²√ε))); the two do not conflict, because random starts help there | Point mass at (η, 0) → every joint law of (η, w₀) | None (for a deterministic run, mean and pointwise loss coincide) | Constant 2⁻¹¹⁸ smaller |
| Crawshaw–Liu, [arXiv 2602.12471v2](https://arxiv.org/abs/2602.12471) (COLT 2026), Thm 3.10. Special case: w₀ = 0, η ≥ max{n, 32(R²/γ²)log(3R/γ)}, target loss 1/(8η) | Ω(nR/γ + R²/γ²) steps to reach loss 1/(8η) → the formula above at a fixed ε | Not comparable: their target is tied to η. At fixed ε < 1/2 and n ≤ log(2/ε)/ε the n-term is nR²/γ² instead of nR/γ | Large deterministic η from zero → all laws of (η, w₀) | None | Hard data depend on the law and the budget; theirs is fixed |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105) (JMLR 2026), Thm 3.2. All first-order batch methods, fixed w₀, n > 16, γ/R < 1/6 | t ≥ min{ln n/(8 ln 2), R²/(30γ²)} to find a separator → the formula above | Not comparable: different task (separator vs mean loss) and a much larger algorithm class | None | None | This result restricts to constant-step GD. Their Thm 2.1 solves the class in O(R²/γ²) steps with adaptive steps |

**Reduction check.** Fix ε′ ≤ (log 2)/2052 and a law μ. Apply PR #355 to the same μ with ε = 1026ε′ and δ = 1/1025. It gives a dataset on which, with probability ≥ 1/1025, the run with threshold ε returns loss > ε. On those seeds no queried point has loss ≤ ε, so the run with threshold ε′ takes the same updates and returns the same point. Hence the mean is at least 1026ε′/1025 > ε′. The PR #355 threshold at 1026ε′ is at least 2⁻¹¹⁴(R²/γ²)(log 2−ε′)min{n, log(2/ε′)/ε′}. The selected proof does essentially this for ε ≤ 2⁻²³ (target 4096ε on a 768N-label list). For larger ε the reduction fails, since 1026ε′ ≥ log 2. There the proof adds a new step: a lower bound on the returned loss that grows linearly in ηR², which pays for large steps in the two-sample progress bound `P ≥ 2 log 2 − Tηγ²`. Proof ancestry: the four-row geometry, orientations and oscillation argument come from PR #355, and the rare row from the December 9 zero-start construction.

**Search coverage (27 Dec 2026).** I searched arXiv, COLT/PMLR, ICML and JMLR for lower bounds on constant- or large-step GD for separable logistic regression with random initialization, randomized steps or expected loss. I found none. I read Zhang et al. Thm 3.2 and Crawshaw–Liu Thm 3.10 in the arXiv HTML and PR #355's Lean statement and setup. Wu et al. (COLT 2024), Wen–Wen–Teng, Gong–Li and Musat–Boumal (October 2026) were seen only through search summaries and the earlier repository review; none treats random starts. The companion note cites Crawshaw–Liu "Theorem 3.1"; the statement is Theorem 3.10. Its claim "Θ(1+κΔM)" is correct in order, with constants 2¹⁷ and 2⁻¹⁶⁰. I ran no build or axiom audit.

## Conclusion

**The complexity is the same as in the one-day-older PR #355; what is new is the same lower bound for the expected-loss criterion, and only the constant-accuracy range needs a new argument.**

The strongest baseline is the repository's own `RandomStartLogisticLowerBound` (PR #355, 26 Dec 2026). It covers the identical GD class, data class and oracle, with a failure-probability criterion:

| | Necessary calls |
|---|---|
| PR #355, Pr[loss > ε] < δ | 2⁻¹⁰⁰ (R²/γ²)(log 2 − ε) min{n, log(2/ε)/ε} |
| This theorem, mean loss ≤ ε | 2⁻¹⁶⁰ (R²/γ²)(log 2 − ε) min{n, log(2/ε)/ε} |

For ε below about 3·10⁻⁴ the mean bound is a short corollary of PR #355: a run that misses 1026ε with probability 1/1025 has mean loss above ε. The addition is the range of ε between that value and log 2, where the bound is Ω((R²/γ²)(log 2 − ε)) with no growth in n or 1/ε. That range needs a real argument against very large random steps, but it is a constant-accuracy statement.

Taken together with PR #355 and the upper bound [`JointLogistic`](../../LongTails/Theorems/JointLogistic.lean), the result fixes the minimax cost of randomized constant-step GD at Θ((R²/γ²)(log 2 − ε) min{n, log(2/ε)/ε}) for the mean criterion. I found no paper covering random starts or random steps, so that family of results appears new to the literature; the search does not prove priority. The bound says nothing about the problem class: adaptive-step GD needs O(R²/γ²) steps (Zhang et al., Thm 2.1). The constant 2⁻¹⁶⁰ makes the threshold trivial unless the product exceeds about 10⁴⁸.

What can be claimed: an extension of the PR #355 lower bound from the probability criterion to the mean criterion, at the same order, with new work confined to constant ε.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
