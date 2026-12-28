# Novelty assessment: `MeanLogisticLowerBound`

[`result`](../../LongTails/Theorems/MeanLogisticLowerBound.lean) is a `NonConvergence` statement for [`MeanLogistic.spec`](../../LongTails/Setups/MeanLogistic.lean). Take n signed rows in ℝᵈ with exact maximum norm R and exact maximum unit-vector margin γ, where d ≥ n ≥ 5, R²/γ² ≥ 64 and 0 < ε < log 2. Take any joint Borel law of a constant step η > 0 and a start w₀, fixed before the data. Run full-batch GD that freezes at the first queried point with loss ≤ ε (the family `gd`, enforced by `allowedAlgorithm`). Then for every call budget below the threshold there is a dataset, independent of the realized draw, on which the returned iterate's logistic loss is not integrable or has mean above ε. The paired upper bound is [`MeanLogistic.result`](../../LongTails/Theorems/MeanLogistic.lean), with algorithm [`JointLogistic`](../../LongTails/Algorithms/JointLogistic.lean).

**Proved necessary number of full-gradient calls** (each call also returns the bit F(w) ≤ ε):

$$
T\ \ge\ \Big\lceil 2^{-100}\,\frac{R^2}{\gamma^2}\,(\log 2-\varepsilon)\,\min\Big\{n,\ \frac{\log(2/\varepsilon)}{\varepsilon}\Big\}\Big\rceil
=\Omega\Big(1+\frac{R^2}{\gamma^2}(\log 2-\varepsilon)\min\{n,\log(2/\varepsilon)/\varepsilon\}\Big).
$$

The threshold is 1 (it excludes only zero calls) unless the product exceeds 2¹⁰⁰. The paired upper bound is ⌈2¹⁷·(same product)⌉, so the constants differ by 2¹¹⁷. The parameter δ is in `Params` but plays no role in the mean criterion.

Below, κ = R²/γ², and "repo" rows cite commits of this repository. The theorem first appeared in commit 72a8c43f (2026-12-27, constant 2⁻¹⁶⁰); the current form is 57126c73 (2026-12-28).

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repo: `OracleTemplate.RandomStartLogisticLowerBound.result`, [file](../../LongTails/Theorems/RandomStartLogisticLowerBound.lean); commit 3295588f, 2026-12-26 (one day earlier). Same data class, GD family and oracle; failure means Pr[F > ε] ≥ δ for δ < 1/1024 | Necessary calls 2⁻¹⁰⁰κ(log 2 − ε)·min{n, log(2/ε)/ε} → the same formula for the criterion E F ≤ ε | **None for ε ≤ 2⁻¹³: same order by the reduction below.** New only for 2⁻¹³ < ε < log 2, where the bound is Θ(κ(log 2 − ε)) since min{n, log(2/ε)/ε} ≤ 8·10⁴ | None | Failure criterion: probability ≥ δ → mean above ε. Neither criterion implies the other in general | None |
| Repo: `OracleTemplate.LogisticTargetLossLowerBound.result`, [file](../../LongTails/Theorems/LogisticTargetLossLowerBound.lean); commit d6f958d3, 2026-12-09. Special case: w₀ = 0, deterministic step, sure hit | For ε ≥ 1/n²: 2⁻⁴²κ(log 2 − ε)·min{n, log(2/ε)/ε} → the same product with 2⁻¹⁰⁰ | None on the overlap: same order, constant worse by 2⁵⁸. For ε < 1/n² the zero-start bound is larger (e.g. Ω(κ/√ε) when κ ≥ 1/√ε) but does not apply to random starts | w₀ = 0 and one step → every joint law of (η, w₀) | Sure hit → mean loss | The dataset may depend on the law |
| Crawshaw–Liu, [COLT 2026, PMLR 336](https://proceedings.mlr.press/v336/crawshaw26a.html) / [arXiv 2602.12471v2](https://arxiv.org/abs/2602.12471), Thm 3.1. Special case: w₀ = 0, R = 1, d = 2, γ ≤ 1/6, η ≥ max(n, 32γ⁻² log(3/γ)), target loss 1/(8η) | Ω(n√κ + κ) steps → Ω(nκ) for a fixed target ε ≤ 1/n | Not comparable: their target moves with η. Read formally, the n-term gains a factor √κ | Large η from zero → all laws of (η, w₀) | None | Hard data use four interacting rows and d ≥ n; theirs are planar |
| Shamir, [arXiv 2007.00028](https://arxiv.org/abs/2007.00028), Thm 9. Special case: w₀ = 0, R = 1, η ≤ 1, γ ≤ 1/8 | Some point is misclassified, hence F ≥ (log 2)/n, for all T ≤ n/(26γ²): Ω(nκ) at ε < (log 2)/n → Ω(nκ) at ε ≤ 1/n | None on the overlap: same order | Small steps from zero → all laws of (η, w₀) | Deterministic loss → mean loss | None |

**Reduction check.** For ε ≤ 2⁻¹³ the theorem follows from the 26 December sibling in three lines. Apply the sibling at target ε′ = 2048ε (< log 2) and δ′ = 1/1025, with the same law. Its failure event means the unfrozen path misses ε′ at every time through T. On that event the ε-frozen run never freezes and returns the same point, so E F ≥ 2048ε/1025 > ε. The resulting threshold is 2⁻¹⁰⁰κ(log 2 − 2048ε)·min{n, log(1/(1024ε))/(2048ε)}, within a universal factor (about 10⁴) of the stated one. This check is on paper, not in Lean. For ε > (log 2)/1024 the inflated target is unavailable; there the proof adds a "compensation" inequality that charges large steps a loss proportional to ηR² on the four-row family and small steps a deficit on a balanced pair. I found no reduction for that range.

**Proof ancestry and class context.** The rare-row geometry comes from the repository's earlier zero-start constructions (`TunedSeparatorGDLowerBound`, 2026-12-08). The hard family, orientation covering and oscillation invariant are shared with the sibling. This is a bound for frozen constant-step GD only: Zhang–Wu–Lin–Bartlett ([arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105v2), Thm 2.1) reach loss exp(−Θ(η)) after 1/γ² steps with loss-adaptive steps and an averaged iterate, and their Thm 3.2 lower bound, min{ln n/(8 ln 2), 1/(30γ²)}, concerns finding a separator from a fixed start.

**Search coverage (28 Dec 2026 UTC).** I searched arXiv and PMLR for lower bounds on constant- or large-step GD for separable logistic regression with nonzero or random starts. I read theorem statements in the PDFs of Crawshaw–Liu, Shamir, Zhang et al., Wu et al. (COLT 2024, Thm 3) and Musat–Boumal (arXiv 2610.26748v1, Thms 1.4, 5.2), and in the HTML of Wen–Wen–Teng (arXiv 2610.01459v1, Thm 1). All fix w₀ = 0; Crawshaw–Liu remark without proof that their results extend to general initialization. Not read: Tyurin (arXiv 2412.08424, Ω(n) perceptron-limit bound, known only through Crawshaw–Liu's description), arXiv 2610.04142 (large initialization), and appendices. The companion note's citations match what I read. It does not say that the small-ε range follows from the sibling theorem.

## Conclusion

**Mostly a restatement: for small ε this mean-loss bound is a short corollary of the repository's probability bound from the day before; only the constant-accuracy range is new.**

The strongest baseline is the sibling `RandomStartLogisticLowerBound` (26 December 2026). It has the same data, the same randomized GD family and the same threshold, with failure measured by probability instead of mean.

| Range | What the sibling already gives for mean loss | What this theorem adds |
|---|---|---|
| ε ≤ 2⁻¹³ | Ω(κ·min{n, log(1/ε)/ε}) via target 2048ε and Markov | Nothing beyond constants |
| 2⁻¹³ < ε < log 2 | Nothing | Ω(κ(log 2 − ε)) |

So the n-dependent part of the bound, which is the interesting part, is not new here. The new range needs a real extra argument, but its content is that randomized constant-step GD needs order κ(log 2 − ε) steps for constant mean loss. The constant 2⁻¹⁰⁰ makes the bound vacuous at realistic sizes.

Against the published literature the picture differs. I found no paper with a lower bound for constant-step logistic GD under random or arbitrary initialization; Crawshaw–Liu and Shamir both start from zero and restrict the step. That novelty belongs to the pair of randomized-law theorems, and chiefly to the earlier one. The search does not prove priority, and Tyurin's paper was not read. The bound is also specific to this GD family, since adaptive steps need only about κ iterations.

What can be claimed: a matched Θ(1 + κ(log 2 − ε)·min{n, log(2/ε)/ε}) characterization holds for the mean criterion too, with the genuinely new piece confined to constant accuracy.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
