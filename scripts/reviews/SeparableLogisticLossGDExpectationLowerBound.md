# Novelty assessment: `SeparableLogisticLossGDExpectationLowerBound`

[`result`](../../LongTails/Theorems/SeparableLogisticLossGDExpectationLowerBound.lean) proves that constant-step full-batch GD on separable logistic regression, with step η > 0 and start w₀ drawn from **any** joint Borel law fixed before the data are seen, cannot bring the expected empirical logistic loss of its returned iterate to ε in fewer than the budget below: for every such law and every smaller call count there is a dataset on which the loss is non-integrable or has mean above ε. Setup: [`SeparableLogisticLossGDExpectation.spec`](../../LongTails/Setups/SeparableLogisticLossGDExpectation.lean); the algorithm `gd` (freeze when the oracle bit reports loss ≤ ε, otherwise step; output the final state) is defined in that setup and enforced by `allowedAlgorithm`; the hard family is in [`MeanLogisticFamily`](../../LongTails/Proofs/MeanLogisticFamily.lean).

**Necessary full-gradient calls** (n rows in ℝᵈ, R = exact maximal row norm, γ = exact maximal margin, ε = target mean loss):

$$
T \;\ge\; \Big\lceil 2^{-100}\,\frac{R^2}{\gamma^2}\,(\log 2-\varepsilon)\,\min\Big\{n,\ \frac{\log(2/\varepsilon)}{\varepsilon}\Big\}\Big\rceil
=\Omega\Big(1+\frac{R^2}{\gamma^2}(\log 2-\varepsilon)\min\{n,\log(2/\varepsilon)/\varepsilon\}\Big).
$$

Domain: d ≥ n ≥ 5, R²/γ² ≥ 64, 0 < ε < log 2, 0 < γ ≤ R. The dataset may depend on the law and on the budget, not on the realized seed. Because of the factor 2⁻¹⁰⁰, the threshold exceeds 1 (i.e. says more than "zero calls fail") only when (R²/γ²)(log 2 − ε)·min{n, log(2/ε)/ε} > 2¹⁰⁰.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository: `OracleTemplate.LogisticTargetLossLowerBound.result`, [`LogisticTargetLossLowerBound.lean`](../../LongTails/Theorems/LogisticTargetLossLowerBound.lean), commit d6f958d3, 9 Dec 2026 (prior; special case: deterministic η, w₀ = 0) | For ε ≥ 1/n²: ⌊2⁻⁴²(R²/γ²)(log 2 − ε)min{n, log(2/ε)/ε}⌋ + 1 → ⌈2⁻¹⁰⁰(R²/γ²)(log 2 − ε)min{n, log(2/ε)/ε}⌉ for all ε | None: same order for ε ≥ 1/n² (constant 2⁵⁸ smaller). For ε < 1/n² the earlier zero-start bounds are larger (e.g. Ω(R²/(γ²√ε)) when R²/γ² ≥ ε^{-1/2}, versus Ω(nR²/γ²) here) | Algorithm class: one public step from w₀ = 0 → every joint law of (η, w₀), including correlated and heavy-tailed ones. Classes are nested, so the old bound does not imply the new one | Failure criterion: "loss > ε on the run" → "mean loss > ε or not integrable", a weaker success requirement and hence a stronger impossibility | d = n → d ≥ n (harmless). Smaller value for ε < 1/n² is unavoidable: the paired upper bound attains it |
| Crawshaw–Liu, [arXiv 2602.12471v2](https://arxiv.org/abs/2602.12471) (15 Jun 2026; venue not confirmed), Thm 3.10 with Lemma 3.11 (special case: w₀ = 0, d = 2, η ≥ max{n, 32(R²/γ²)log(3R/γ)}, γ/R ≤ 1/6) | Time to loss 1/(8η): Ω(nR/γ + R²/γ²); time to classify all rows: > nR/(16γ) → for ε < (log 2)/n, where a deterministic run can succeed only after classifying every row: Ω(nR²/γ²) | Not comparable in general (η-dependent target). On the overlap "large public step, zero start, ε < (log 2)/n": n·R/γ → n·R²/γ², a factor R/γ, asymptotically only (2⁻¹⁰⁰) | Large η only → all step laws; zero start → arbitrary random start | Fixed ε instead of a step-dependent threshold | Needs d ≥ n ≥ 5 (instances use four coordinates). In d = 2 their upper bound O(nR/γ + (R²/γ²)log(R/γ)) shows Ω(nR²/γ²) is false, so the dimension condition is essential |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105v2) (18 Apr 2025), Thm 3.2 (statement details read only via summary) | Any batch first-order span method needs Ω(min{log n, R²/γ²}) steps to find a separator → Ω(nR²/γ²) for ε < (log 2)/n | Larger by a factor of at least n when log n ≤ R²/γ², but only for the constant-step family | None: their class (all span methods, adaptive steps) is far broader | None | Their Thm 2.1 reaches any ε in O(R²/γ²) steps with adaptive steps and an averaged iterate, so the present bound is not a problem-class lower bound |

Also checked: Wu–Bartlett–Telgarsky–Yu ([arXiv 2402.15926](https://arxiv.org/abs/2402.15926), Thm 3) give Ω(c₀(γ)/ε) only for monotone runs from zero on a fixed two-point set; Wen–Wen–Teng ([2610.01459v1](https://arxiv.org/abs/2610.01459), Thm 1, Cor. 2) and Musat–Boumal ([2610.26748v1](https://arxiv.org/abs/2610.26748), Thm 5.2) bound zero-start transition times at η-dependent thresholds, asymptotically in η. None quantifies over random starts or step laws.

**Reduction check and mechanism.** The result does not follow from the 9 Dec zero-start theorem (a lower bound for a subclass says nothing about the larger class; random starts are not reachable by translation because the logistic loss is not translation-invariant), nor from the sibling probability lower bound [`SeparableLogisticLossGDHighProbabilityLowerBound`](../../LongTails/Theorems/SeparableLogisticLossGDHighProbabilityLowerBound.lean) of the same commit, which yields only mean > ε/770 while the freeze bit stays at ε. The proof ([`MeanLogisticLower.lean`](../../LongTails/Proofs/MeanLogisticLower.lean)) integrates a pointwise inequality over a finite list of datasets (a balanced pair plus 768N four-row instances), a Yao-type averaging in which a large step is charged a loss proportional to the step; the "rare row needs κn updates" idea descends from the batch-perceptron constructions of Tyurin and Crawshaw–Liu (ancestry, not a baseline).

**Search coverage (28 Dec 2026 UTC).** arXiv and proceedings searches on lower bounds for constant/large-step GD on separable logistic regression, random initialization and randomized steps. Theorem statements were read from arXiv HTML, partly through summaries (Zhang et al. Thm 3.2, Musat–Boumal Thm 5.2, Crawshaw–Liu Thm 3.10 not verbatim); Tyurin's arXiv 2412.08424 and Gong–Li 2610.06675 were not opened; PDFs were unreadable. The theorem entered this branch in commit 0d27ad72 (28 Dec 2026); earlier drafts exist on unmerged branches from 26–27 Dec. The companion note agrees with the Lean statement; its "minimax cost Θ(1 + κΔM)" relies on the paired upper theorem, whose proof I did not audit, and hides a 2²¹⁷ constant gap. No build or axiom audit was run.

## Conclusion

**Yes, as a lower bound it covers a genuinely larger algorithm class; the formula itself is not larger than what the repository already had for zero start.**

The strongest earlier statement is the repository's own zero-start theorem of 9 December 2026, which has the same expression when ε ≥ 1/n²:

| | Algorithms excluded | Necessary calls |
|---|---|---|
| 9 Dec zero-start theorem | one public step, w₀ = 0 | Ω((R²/γ²)(log 2 − ε)·min{n, log(2/ε)/ε}) for ε ≥ 1/n² |
| This theorem | every joint random law of step and start, mean-loss criterion | the same expression for all ε |

So the gain is scope, not rate: randomizing the step, the start, or both, and asking only for small expected loss, cannot beat this count on worst-case data with d ≥ n. For ε < 1/n² the count drops to order nR²/γ², below the zero-start bounds, and the paired upper theorem states that randomization really achieves it; the lower bound is what shows that this is where the benefit of randomization stops.

In the literature I found only zero-start bounds: Crawshaw–Liu's Ω(nR/γ + R²/γ²) for large steps in dimension two, and results at step-dependent thresholds. The comparison shows the present bound is stronger by a factor R/γ on their overlap, but only in dimension at least five and only asymptotically. The search found no prior bound for randomized starts; that supports priority without proving it, since several relevant preprints date from October 2026.

Limits: the constant 2⁻¹⁰⁰ makes the bound vacuous for realistic parameters, it concerns constant-step GD only (adaptive steps need about R²/γ² iterations), and it fails in dimension two. What can be claimed is the first explicit lower bound for constant-step logistic GD under arbitrary randomized step and initialization, matching its paired upper bound up to universal constants.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
