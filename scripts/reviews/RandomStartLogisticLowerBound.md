# Novelty assessment: `RandomStartLogisticLowerBound`

[`result`](../../LongTails/Theorems/RandomStartLogisticLowerBound.lean) proves a lower bound for constant-step full-batch GD on separable logistic regression: for every joint Borel law of (step η > 0, start w₀) chosen from the public parameters only, and every call count below the budget, some fixed dataset leaves the returned iterate with loss above ε with probability at least δ. Setup and enforced algorithm family (`gd`, via `allowedAlgorithm`): [`RandomStartLogistic`](../../LongTails/Setups/RandomStartLogistic.lean); hard instances: [`RandomLogisticLower`](../../LongTails/Proofs/RandomLogisticLower.lean).

**Proved necessary number of calls** (each call returns the full gradient and the bit F(w) ≤ ε; GD freezes on a hit):

T ≥ ⌈ (R²/γ²)·(log 2 − ε)·min{n, log(2/ε)/ε} / 2¹⁰⁰ ⌉, i.e. Ω((R²/γ²)(log 2 − ε)·min{n, log(2/ε)/ε}).

Here n is the number of rows in ℝᵈ, R the exact maximum row norm, γ the exact maximum margin, ε the target average logistic loss and δ the allowed failure probability. Domain: d ≥ n ≥ 5, R²/γ² ≥ 64, 0 < ε < log 2, 0 < δ < 1/1024. The formula has no δ-dependence. It exceeds one call only when (R²/γ²)(log 2 − ε)·min{n, log(2/ε)/ε} > 2¹⁰⁰ ≈ 10³⁰. The dataset may depend on the law and the call count, not on the draw; the proof in fact uses a finite list of datasets with average failure ≥ 1/896.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository: `OracleTemplate.LogisticTargetLossLowerBound.result`, [file](../../LongTails/Theorems/LogisticTargetLossLowerBound.lean) (commits d6f958d3, 9 Dec 2026; 441214c6, 16 Dec 2026), with lemma `exists_hard` in `Proofs/SeparableLogisticHardInstance.lean`. Zero start, deterministic η, almost-sure success | For ε ≥ 1/n²: ⌊(R²/γ²)(log 2 − ε)min{n, log(2/ε)/ε}/2⁴²⌋ + 1 → ⌈the same product/2¹⁰⁰⌉. For ε < 1/n² and R²/γ² ≥ ε^(−1/2): e^(−10³⁴)·R²/(γ²√ε) → nR²/(γ²·2¹⁰⁰) | None: same order for ε ≥ 1/n² (constant 2⁵⁸ worse). For ε < 1/n² the new necessary budget is smaller by the factor n√ε < 1, as it must be: the paired upper theorem shows random starts really reach order nR²/γ² | Algorithm class widened: w₀ = 0 with one deterministic step → any data-independent joint law of (η, w₀); ambient dimension n → any d ≥ n | Failure notion: some dataset fails surely → some dataset fails with probability ≥ δ | Only δ < 1/1024; nothing is said for success probability such as 2/3. `exists_hard` already gives one dataset for all η at zero start (n ≥ 512, ε ≤ 1/512), so random η alone was covered |
| Crawshaw–Liu, [arXiv 2602.12471v2](https://arxiv.org/abs/2602.12471) (COLT 2026), Thm 3.1. Special case: w₀ = 0, d = 2, R = 1, η ≥ max(n, 32γ⁻² log(3/γ)), target loss 1/(8η) | Ω(n/γ + 1/γ²) → Ω((n/γ²)(log 2 − ε)) when n ≤ log(2/ε)/ε | Not comparable: their target is tied to η. Read loosely at fixed ε ≤ 1/4, the n-term gains a factor 1/γ | Zero start, large η only → every joint law of (η, w₀), prescribed ε | None | Hard data here use four coordinates, theirs two |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105) (18 Apr 2025), Thm 3.2 with Fact 1. Class-level: any span-based batch first-order method, any fixed w₀, n > 16, γ < 1/6, R = 1 | For ε < log(2)/n: min{ln n/(8 ln 2), 1/(30γ²)} → Ω(n/γ²) | Not comparable: the larger bound holds only for constant-step GD. Their Thm 2.1 reaches any ε in about 1/γ² adaptive steps with an averaged iterate, so Ω(n/γ²) is not a problem-class bound | None (narrower algorithm class) | Randomized start and step allowed; theirs is deterministic | Constant step and frozen last iterate are essential |

Other zero-start results give no bound over starts: Wu et al. ([arXiv 2402.15926](https://arxiv.org/abs/2402.15926), COLT 2024, Thm 3; monotone runs only), Wen–Wen–Teng ([2610.01459v1](https://arxiv.org/abs/2610.01459), Thm 1), Musat–Boumal ([2610.26748v1](https://arxiv.org/abs/2610.26748), Thm 5.2) and Gong–Li ([2610.06675v1](https://arxiv.org/abs/2610.06675), no lower bounds).

**Reduction check.** For a deterministic start the bound is a corollary of `exists_hard` when n ≥ 512 and ε ≤ 1/512: place the old rows in the orthogonal complement of w₀ (dimension d − 1 ≥ 4). Then every score and gradient coincides with the zero-start run. For a random start no fixed subspace is orthogonal to w₀, and I found no reduction. The new ingredients are a four-row family, 128 coordinate frames, a slope mesh, and an averaging step over 896N datasets. The rare-row and oscillation ideas are inherited from the repository's zero-start proof.

**Search coverage.** 26 December 2026 (UTC): arXiv full texts of the seven papers above (theorem statements read), web searches for lower bounds with random or arbitrary initialization, and repository logistic theorems. The publication status of 2504.04105 was not checked. The companion note's claim that rotated copies of the old three-row example fail is not formalized and was not verified. Its "Θ(1 + κΔM)" claim relies on the paired upper theorem `OracleTemplate.RandomStartLogistic.result` (same commit 3295588f), which I did not audit; the constants differ by 2¹¹⁷. The note's link to `LogisticTargetLossRefinedLowerBound` points to a branch file absent from this tree. No build or axiom audit was run.

## Conclusion

**No necessary budget gets larger; the result shows that randomizing the start and the step cannot beat a lower bound already known for zero start.**

The strongest baseline is the repository's own zero-start theorem of 9–16 December 2026. With κ = R²/γ²:

| | Algorithms covered | Necessary calls, ε ≥ 1/n² |
|---|---|---|
| Earlier repository bound | w₀ = 0, one deterministic step | κ(log 2 − ε)·min{n, log(2/ε)/ε}/2⁴² |
| This result | any joint law of (η, w₀), failure probability below δ < 1/1024 | κ(log 2 − ε)·min{n, log(2/ε)/ε}/2¹⁰⁰ |

The comparison establishes a wider algorithm class at the same order, not a higher threshold. For ε < 1/n² the new threshold is lower than the zero-start one, which is correct because random starts help there. Part of the extension is routine: a deterministic nonzero start reduces to the old bound by rotating the data away from it. The genuinely new case is a start whose law has no such orthogonal subspace, and that needs the new construction.

The search found no published lower bound over initializations for constant-step GD; every checked paper fixes w₀ = 0. That supports priority for the random-start statement, but it does not make the bound a statement about the problem. Adaptive-step GD needs about 1/γ² steps, and the class-level lower bound remains min{log n, 1/γ²}. The bound also covers only confidence above 1023/1024 and is vacuous until the product exceeds about 10³⁰.

What can be claimed is a robustness statement for one popular fixed method: with a high-confidence requirement, no data-independent randomization of constant-step GD's start and step improves on order κ(log 2 − ε)·min{n, log(2/ε)/ε}.

**Verdict: LIMITED OR INCREMENTAL NOVELTY.** **Confidence: medium.**
