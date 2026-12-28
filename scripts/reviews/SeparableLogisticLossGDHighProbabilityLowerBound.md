# Novelty assessment: `SeparableLogisticLossGDHighProbabilityLowerBound`

[`result`](../../LongTails/Theorems/SeparableLogisticLossGDHighProbabilityLowerBound.lean) proves that constant-step full-batch logistic GD, with step and starting point drawn from **any** data-independent joint law, fails with probability at least δ on some fixed separable dataset whenever its budget is below the threshold stated next. Setup and enforced algorithm family: [`SeparableLogisticLossGDHighProbability.spec`](../../LongTails/Setups/SeparableLogisticLossGDHighProbability.lean), with `gd` and `allowedAlgorithm` in [`SeparableLogisticLossGDExpectation`](../../LongTails/Setups/SeparableLogisticLossGDExpectation.lean).

**Necessary number of calls.** Here n is the sample count, R the exact maximum row norm, γ the exact maximum margin, ε the target average logistic loss, and δ the allowed failure probability. Every budget

$$T<\Big\lceil 2^{-100}\,\frac{R^2}{\gamma^2}\,(\log 2-\varepsilon)\,\min\Big\{n,\frac{\log(2/\varepsilon)}{\varepsilon}\Big\}\Big\rceil=\Omega\Big(1+\frac{R^2}{\gamma^2}(\log 2-\varepsilon)\min\Big\{n,\frac{\log(2/\varepsilon)}{\varepsilon}\Big\}\Big)$$

fails. Valid range: d ≥ n ≥ 5, R²/γ² ≥ 64, 0 < ε < log 2, 0 < δ < 1/1024. Each call returns the full gradient and the bit "loss ≤ ε"; GD freezes on a hit and returns its last state. The dataset may depend on the law and on T, but not on the realized draw. The bound does not grow with 1/δ. It exceeds one call only when the product above exceeds 2¹⁰⁰ ≈ 10³⁰.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository, 2026-12-09 (commit d6f958d3): lemma `exists_hard` in [`SeparableLogisticHardInstance.lean`](../../LongTails/Proofs/SeparableLogisticHardInstance.lean), behind the first branch of [`LogisticTargetLossLowerBound.result`](../../LongTails/Theorems/LogisticTargetLossLowerBound.lean). Special case: start at 0. | (R²/γ²)·min{n, log(1/(16ε))/ε}/2³⁴ for n ≥ 512, ε ≤ 1/512, one dataset for every η > 0 → (R²/γ²)(log 2 − ε)·min{n, log(2/ε)/ε}/2¹⁰⁰ | None: same order. The constant is 2⁶⁶ times smaller. | Start fixed at 0 → any joint law of (η, w₀), including w₀ scaled with η. Also n ≥ 5 and all ε < log 2. | Sure failure → failure probability ≥ δ (weaker conclusion, needed because the method is randomized) | Requires d ≥ n and δ < 1/1024. |
| Repository, 2026-12-09: [`LogisticTargetLossLowerBound.result`](../../LongTails/Theorems/LogisticTargetLossLowerBound.lean), branches with ε < 1/n². Special case: start at 0, deterministic step. | Ω(R²/(γ²√ε)) when R²/γ² ≥ ε^(-1/2), otherwise exp(Ω(min{R²/γ², n})) or exp(Ω((R/γ)^(2/3))) → Ω(nR²/γ²) | Worse: in the branch R²/γ² ≥ ε^(-1/2) the necessary count drops by the factor 1/(n√ε) > 1. This is unavoidable: the paired [upper theorem](../../LongTails/Theorems/SeparableLogisticLossGDHighProbability.lean) attains O(nR²/γ²) with a random start. | Same enlargement of the class | As above | The old dataset may depend on η; the classes are nested, so the bounds are consistent. |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105) (Apr 2025), Thm 3.2: all batch span methods, any fixed w₀, target a strict separator | For ε < log(2)/n and R = 1: min{log n/(8 log 2), 1/(30γ²)} → Ω(n/γ²) | For this GD family the necessary count grows by a factor of order max{n, n/(γ² log n)}. Their bound covers adaptive methods and is smaller for that reason. | Deterministic w₀ fixed before the dataset → random w₀ under a fixed dataset | None | Constant-step GD only. Their Thm 2.1 (adaptive steps, averaged output) reaches any ε in O(1/γ²) steps. |
| Crawshaw–Liu, [arXiv 2602.12471v2](https://arxiv.org/abs/2602.12471) (COLT 2026 camera-ready), Thm 3.10. Special case: w₀ = 0, d = 2, η ≥ max{n, 32γ⁻² log(3/γ)}, target loss 1/(8η) | Ω(n/γ + 1/γ²) → Ω(n/γ²) at a prescribed ε | Not comparable: their target is tied to η. | Large steps from 0 → every law of (η, w₀) | None | Needs d ≥ n ≥ 5; their bound holds in the plane. |

**Reduction check.** The zero-start bounds do not transfer by a change of variables. A nonzero start adds offsets ⟨w₀, xᵢ⟩ to every logistic score, and the algorithm may scale w₀ with η. No transfer can hold in general: for ε < 1/n² the paired upper theorem beats the zero-start lower bound by using a random start. For a random step alone (start at 0), `exists_hard` already gives the same order with failure probability one. The new work is therefore the random start: a four-row family with symmetric slopes, 128 orientations and a mesh of slopes, of which a fixed fraction (1/770) defeats each pair (η, w₀). Averaging over that list is the standard minimax step. The rare-row geometry is inherited from the December-9 repository proofs.

**Search coverage (2026-12-28 UTC).** I searched arXiv and PMLR for lower bounds on constant- or large-step GD for separable logistic regression with random or arbitrary initialization, and read theorem statements of Wu et al. ([2402.15926](https://arxiv.org/abs/2402.15926), Thm 1, Cor 2, Thm 3), Zhang et al., Crawshaw–Liu, Wen–Wen–Teng ([2610.01459](https://arxiv.org/abs/2610.01459)), Gong–Li ([2610.06675](https://arxiv.org/abs/2610.06675)) and Musat–Boumal ([2610.26748](https://arxiv.org/abs/2610.26748)) through HTML versions. All of these fix w₀ = 0 except Zhang et al. Thm 3.2; none randomizes the step or start. Not read: appendices, and Musat–Boumal App. E.1 on an η-dependent initialization. I did not run the build or the axiom audit, and I did not verify the companion note's diagnostic that the old three-row example is solved by a Gaussian start. The result entered the repository in commit 0d27ad72 (2026-12-28) together with its expectation sibling, which has the same budget. Note mismatches: it cites "Theorem 3.1" of Crawshaw–Liu (v2 numbers it 3.10), links a `LogisticTargetLossRefinedLowerBound` file absent from this checkout, and calls the order "conjectured" without a source.

## Conclusion

**The necessary budget is not larger than what was already known; what is new is that it survives arbitrary random starting points.**

The strongest baseline is the repository's own zero-start bound from 9 December 2026. It already gives the same order, and it already holds for one dataset against every step size:

| | necessary calls | algorithm class |
|---|---|---|
| `exists_hard` (2026-12-09) | Ω((R²/γ²)·min{n, log(1/ε)/ε}) | any step, start at 0 |
| this result | Ω((R²/γ²)(log 2 − ε)·min{n, log(2/ε)/ε}) | any joint law of step and start |

The enlargement matters when ε < 1/n². There, if also R²/γ² ≥ ε^(-1/2), a zero start with a fixed step provably costs at least R²/(γ²√ε) calls, while a random start reaches the target in O(nR²/γ²). So zero-start hardness does not carry over, and whether a random start could do even better was open. This theorem says no, which fixes the complexity of randomized-start constant-step GD at Θ(1 + (R²/γ²)(log 2 − ε)·min{n, log(2/ε)/ε}) for d ≥ n and δ < 1/1024.

The limits are real. The constant 2⁻¹⁰⁰ makes the statement purely asymptotic. It concerns constant-step GD only: adaptive steps reach any ε in O(R²/γ²) calls, so this is not a lower bound for the problem class. The comparison establishes the gain over the checked baselines; the search found no competing paper, which does not prove priority.

The claimable contribution is a matching lower bound for constant-step logistic GD under joint randomization of step and initialization, at the previously known order.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
