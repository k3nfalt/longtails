# Novelty assessment: `RandomStartLogisticLowerBound`

[`result`](../../LongTails/Theorems/RandomStartLogisticLowerBound.lean) proves a lower bound for constant-step GD on separable logistic regression when the step and the start are random. The data are signed rows in ℝᵈ with exact radius R and exact margin γ, with d ≥ n ≥ 5, R²/γ² ≥ 64, 0 < ε < log 2 and 0 < δ < 1/1024. GD draws (η, w₀) from any data-independent joint Borel law with η > 0, queries the full gradient plus the bit "loss ≤ ε", and freezes on a hit. For every such law and every budget below the threshold, one fixed dataset has Pr[loss of the returned point > ε] ≥ δ. Setup: [`RandomStartLogistic.spec`](../../LongTails/Setups/RandomStartLogistic.lean), which reuses `gd` and its `allowedAlgorithm` from [`MeanLogistic`](../../LongTails/Setups/MeanLogistic.lean); hard family: [`RandomLogisticLower`](../../LongTails/Proofs/RandomLogisticLower.lean).

**Necessary full-gradient calls** (the Lean budget is the ceiling of this, so it is always at least 1):

$$T \;\ge\; \frac{R^2}{\gamma^2}\,(\log 2-\varepsilon)\,\min\Big\{n,\ \frac{\log(2/\varepsilon)}{\varepsilon}\Big\}\Big/2^{100}.$$

There is no δ-dependence. The bound exceeds the trivial "zero calls fail" only when the product is above 2¹⁰⁰ ≈ 10³⁰.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository: `OracleTemplate.LogisticTargetLossLowerBound.result`, [file](../../LongTails/Theorems/LogisticTargetLossLowerBound.lean), commit d6f958d3, 2026-12-09. **Special case:** point-mass law, w₀ = 0 | ε ≥ 1/n²: (R²/γ²)(log 2−ε)·min{n, log(2/ε)/ε}/2⁴². ε < 1/n² and R²/γ² ≥ ε^{-1/2}: R²/(γ²√ε)·e^{-10³⁴} → (R²/γ²)(log 2−ε)·min{n, log(2/ε)/ε}/2¹⁰⁰ for every law | None on the overlap: same order for ε ≥ 1/n² with a constant smaller by 2⁵⁸. For ε < 1/n² the new threshold is n(R²/γ²), lower than R²/(γ²√ε) by the factor 1/(n√ε); the paired random-start upper bound shows this drop is real in order | Zero start, deterministic step → any joint law of (η, w₀), including correlated, atomic and unbounded ones. Nested: the old class is the point masses at w₀ = 0 | Almost-sure failure of one deterministic run → failure probability ≥ δ for one dataset chosen before the draw | Needs d ≥ n and δ < 1/1024. Says nothing about confidence above 1/1024 |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105v2) (JMLR 27), Thm 3.2. Deterministic span methods, any fixed w₀, target = a separator | min{ln n/(8 ln 2), R²/(30γ²)} for γ/R < 1/6, n > 16 → the display above | For log 2 − ε ≥ 1/2 the necessary count rises from min{log n, R²/γ²} to (R²/γ²)·min{n, log(2/ε)/ε} up to constants, but only for constant-step GD | Dataset chosen after a fixed w₀ → one dataset against a random w₀ | None | Narrower algorithm class (constant step only). Their bound covers adaptive steps, which reach small loss in O(R²/γ²) steps (their Thm 2.1, averaged iterate) |
| Crawshaw–Liu, [arXiv 2602.12471v2](https://arxiv.org/abs/2602.12471) (COLT 2026), transition lower bound. **Special case:** w₀ = 0, d = 2, η ≥ max{n, 32(R²/γ²)log(3R/γ)}, target 1/(8η) | Ω(nR/γ + R²/γ²) → the display above | Not comparable: their target moves with η. It implies a fixed-ε bound only for η ≤ 1/(8ε) | Large η from zero → all η and all starts | None | Hard data use four interacting coordinates, not two |

Other checked work has zero start and no lower bound in n, γ, ε over all steps: Wen–Wen–Teng ([2610.01459](https://arxiv.org/abs/2610.01459), Thm 1, Θ((log η)^{min(n,d)−2}) as η → ∞), Musat–Boumal ([2610.26748](https://arxiv.org/abs/2610.26748), Thm 5.2, qualitative), Gong–Li ([2610.06675](https://arxiv.org/abs/2610.06675), "we prove no lower bounds"), Tarmoun et al. ([2611.17459](https://arxiv.org/abs/2611.17459), upper bounds).

**Reduction check.** No reduction was found. The zero-start instances cannot be translated, because an unknown w₀ shifts every logistic score by a data-dependent offset. Zhang et al.'s dataset depends on w₀. The proof is a Yao-type average: a list of 770·N datasets, N = ⌈2¹⁰R/γ⌉, of which at least N defeat each pair (η, w₀). The averaging step is standard; the list and the dynamics from an arbitrary start are the new part. I read the Lean statements and the final counting proof, not the supporting dynamics modules, and ran no build or axiom audit.

**Search coverage (2026-12-28 UTC).** arXiv, PMLR and JMLR searches on constant- and large-step GD lower bounds for separable logistic regression and on random initialization. Theorem statements came from HTML fetches, partly machine-summarized. Crawshaw–Liu's lower-bound theorem and Wen et al.'s appendices were not read verbatim. The result first appears in commit 3295588f (2026-12-26, unmerged branch) with the same budget, and in 57126c73 (2026-12-28) here. The sibling [`MeanLogisticLowerBound`](../../LongTails/Theorems/MeanLogisticLowerBound.lean) has the same budget for expected loss; neither criterion implies the other. Note mismatches: the note cites Crawshaw–Liu "Theorem 3.1", which the v2 HTML numbers 3.10; "the conjectured order" has no source; "matching" hides a 2¹¹⁷ constant gap; the note's rotated-rows diagnostic is not formalized.

## Conclusion

**It covers a strictly larger class of GD runs at an unchanged order; it does not raise any known necessary budget.**

The strongest baseline is the repository's own zero-start theorem of 9 December 2026. That theorem lets the dataset depend on a deterministic step and fixes w₀ = 0. This one fixes the dataset before a random step and start are drawn.

| | Necessary calls (constants dropped) |
|---|---|
| Zero start, deterministic step, ε ≥ 1/n² | (R²/γ²)(log 2 − ε)·min{n, log(2/ε)/ε} |
| Zero start, ε < 1/n², R²/γ² ≥ ε^{-1/2} | R²/(γ²√ε) |
| Any joint law of step and start, all ε (this result) | (R²/γ²)(log 2 − ε)·min{n, log(2/ε)/ε} |

So for ε ≥ 1/n², randomizing the step and start cannot improve the order. For ε < 1/n², the paired upper bound `RandomStartLogistic.result` (same commit) shows a random start does help, and this theorem shows it helps only down to n·R²/γ², not further. Together they give Θ(1 + (R²/γ²)(log 2 − ε)·min{n, log(2/ε)/ε}) at confidence above 1023/1024.

Three limits matter. The constant 2⁻¹⁰⁰ makes the statement purely asymptotic. The bound is for one constant step; loss-adaptive steps need only about R²/γ² steps, so this is not a lower bound for the problem class. Priority rests on a search that found no random-start lower bound in any published or preprint source, which is not proof that none exists.

What can be claimed: the first lower bound for constant-step logistic GD that holds against every data-independent random step and initialization, tight in order with its paired upper bound.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
