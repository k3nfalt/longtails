# Novelty review: SeparatorConstantStepLowerBound

[`result`](../../LongTails/Theorems/SeparatorConstantStepLowerBound.lean) (`NonConvergence spec budget`, [setup](../../LongTails/Setups/SeparatorConstantStep.lean), algorithm `gd` defined in the setup, instances in [`SeparatorConstantStepInstance`](../../LongTails/Proofs/SeparatorConstantStepInstance.lean)) proves the following. Take any `d ≥ 3`, `n ≥ 64`, and `R² ≥ 1024γ²`. Run full-batch GD on the mean logistic loss from `w₀ = 0`, with any constant step `η > 0`, freezing at the first separator. Then for every `b ≤ ⌊nR²/(16384γ²)⌋` there is a dataset with exact margin `γ` and exact radius `R` such that none of `w₀,…,w_b` strictly separates it.

**Necessary budget.** Here `n` is the sample count, `R = maxᵢ‖zᵢ‖`, `γ` is the exact margin, and `d` is the dimension. The bound is

  T_sep(η) > nR²/(16384γ²) = Ω(nR²/γ²)  for every η > 0.

The companion [`SeparatorConstantStepUpperBound`](../../LongTails/Theorems/SeparatorConstantStepUpperBound.lean) shows `⌊3nR²/γ²⌋` steps suffice at `η = 8 log(2en)/R²`. So `inf_η sup_data T_sep = Θ(nR²/γ²)`, with no logarithmic gap. The hard data depend on `η` and `b` but not on a random seed, since the method is deterministic. `allowedAlgorithm` enforces exactly this method: constant-step GD from zero that freezes at the first separator.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105](https://arxiv.org/abs/2504.04105) v2 (Apr 2025), Thm 3.2: lower bound for every batch first-order method (special case: constant-step GD) | Ω(min{log n, R²/γ²}) → Ω(nR²/γ²) | Larger by a factor of n, or of nR²/(γ² log n) when R²/γ² > log n | None | None (both measure first separation) | Applies only to constant-step GD, so it is narrower. Adaptive GD achieves Õ(R²/γ²) (same paper, Thm 2.1). |
| Crawshaw–Liu, [arXiv 2602.12471](https://arxiv.org/abs/2602.12471) v2, COLT 2026: first-classification lower bound (labelled Thm 3.10 in the HTML). It covers d ≥ 3 because 2-D instances embed by zero padding. | Ω(nR/γ + R²/γ²), only for large steps η ≥ max{n, 32γ⁻² log(3/γ)}/R² (in R = 1 units) → Ω(nR²/γ²) for every η > 0 | Larger by a factor of about min{n, R/γ} for d ≥ 3. Their d = 2 upper bound O(nR/γ + (R²/γ²) log(R/γ)) shows the gain cannot hold for d = 2. | Large steps only → all steps | None | Requires d ≥ 3, n ≥ 64, and R² ≥ 1024γ² |
| Tyurin, [arXiv 2412.08424](https://arxiv.org/abs/2412.08424) (Dec 2024), Thm 5.1: batch perceptron, i.e. the η → ∞ limit of GD. Not finite-η GD. | Ω(n) when R/γ = Θ(1) → Ω(nR²/γ²) at every finite η | Adds the factor R²/γ² | Perceptron limit only → every finite η | None | None beyond the gates above |
| Wen–Wen–Teng, [arXiv 2610.01459](https://arxiv.org/abs/2610.01459) v1 (1 Oct 2026, prior), Thm 1. It concerns the transition time τ, not first separation. | Θ((log η)^{min(n−2,d−2)}) as η → ∞, with constants depending on n and γ. They do not give an explicit polynomial n- or γ-dependence. | Not comparable: different quantity and asymptotic regime | They already refute η-independence (Crawshaw–Liu's conjecture) for n, d ≥ 3. This result refutes it at the polynomial level. | None | — |

**Reduction check and proof ancestry.** I found no substitution or composition of known theorems that gives Ω(nR²/γ²) for every η. Perceptron mistake bounds and the Zhang et al. lower bound lose the factor n, and Tyurin's bound loses `R²/γ²`. The new ingredient is a four-point 3-D instance. In it, an antipodal heavy pair oscillates at the edge of stability for Θ(R²/γ²) steps. The pair's sum direction is misaligned with the max-margin direction, so it keeps pushing a single light point toward misclassification. A separate symmetric instance covers small steps. The upper bound is the Novikoff/batch-perceptron potential argument (Wu et al., [arXiv 2402.15926](https://arxiv.org/abs/2402.15926), and Tyurin Thm 3.3), which is proof ancestry rather than a competitor.

**Search coverage.** On 2026-12-08 I searched arXiv and the web for large-step logistic GD, transition-time and separation lower bounds, and the companion note's citations. Gong–Li ([2610.06675](https://arxiv.org/abs/2610.06675)) and Musat–Boumal ([2610.26748](https://arxiv.org/abs/2610.26748)) state only upper bounds in their abstracts; I did not read their full texts. I could not see Crawshaw–Liu §4 or Zhang et al. Thm 3.2 verbatim (the HTML pages were truncated), so their thresholds come from partial readings. There are two discrepancies with the companion note. It cites Crawshaw–Liu "Lemma 3.1", whereas I found that lower bound labelled Thm 3.10. It also calls Wen–Wen–Teng "qualitative", although they explicitly disprove the conjecture. The result was introduced in commit `4d021e23` on 2026-12-08, and I found no subsequent work.

## Conclusion

**Yes: it is a new, matching lower bound for constant-step GD, but not a faster algorithm.** The strongest previous lower bounds that apply are listed below. Crawshaw–Liu's Ω(nR/γ + R²/γ²) holds only for large steps. Zhang et al.'s Ω(min{log n, R²/γ²}) holds for every batch method. This theorem proves a larger necessary budget for every step size:

| | necessary steps to separate (d ≥ 3, any constant η) |
|---|---|
| before | Ω(nR/γ + R²/γ²), large η only |
| now | Ω(nR²/γ²), matched by O(nR²/γ²) |

Together with the companion upper bound, this shows that tuning the step cannot beat the batch-perceptron rate when d ≥ 3. In d = 2, by contrast, Crawshaw–Liu obtain O(nR/γ + (R²/γ²) log(R/γ)).

The comparison establishes a strictly larger lower bound, by a factor of min{n, R/γ}. The literature search found no earlier Ω(nR²/γ²) bound. The closest prior work, Wen–Wen–Teng, gives only polylog-in-η growth with unspecified dependence on n and γ. The result does not improve the complexity of the problem class: adaptive or normalized GD separates in Õ(R²/γ²) steps. It holds only for zero initialization, constant steps, d ≥ 3, n ≥ 64, and R² ≥ 1024γ². Its constants (1/16384 against 3) are loose.

What can be claimed is a tight Θ(nR²/γ²) separation complexity for constant-step logistic GD in every dimension d ≥ 3. This gives a polynomial-level counterexample to Crawshaw–Liu's conjecture, although not the first refutation. The result matters because GD is a central method and because it separates the d = 2 and d ≥ 3 behaviour.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
