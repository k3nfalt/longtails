# Novelty review: constant-step logistic GD needs Ω(nR²/γ²) steps to separate (chain lower bound)

[`result`](../../LongTails/Theorems/SeparatorLogisticGDChainLowerBound.lean) proves the following. Fix any n, d, margin γ, radius R and step η. Zero-initialized constant-step GD on the average logistic loss ([setup and the only allowed algorithm, `gd`](../../LongTails/Setups/SeparatorLogisticGD.lean)) runs on some dataset with exact margin γ and exact radius R. On that dataset, every iterate up to the stated budget fails to strictly separate the data. The dataset may depend on η but not on b. One oracle call returns the gradient and a separation flag, so calls are iterations. The hard instance is in [`Proofs/SeparatorLogisticGDChain.lean`](../../LongTails/Proofs/SeparatorLogisticGDChain.lean).

**Simplified bound.** Notation:
- n is the number of points and d the dimension.
- R = maxᵢ‖yᵢxᵢ‖ is the radius and γ the maximum margin.
- η is the constant step size.

The proved budget ⌊m(R²/γ²)/2¹⁴⌋, where m = ⌊n / max(1, ⌈60n log(nR²/γ²)/(ηR²)⌉)⌋, gives

  T_sep ≥ Ω( (R²/γ²) · min{ n, ηR²/log(nR²/γ²) } ).

The bound requires R²/γ² ≥ 1024 and d ≥ log₄(R²/γ²). It also requires the theorem's condition R²/γ² ≤ 2ᵐ, which holds when n ≥ log₂(R²/γ²) and ηR² ≳ log(nR²/γ²)·log(R²/γ²). Otherwise the budget is 0. For ηR² ≥ 60n log(nR²/γ²), the bound is nR²/(2¹⁴γ²).

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Crawshaw–Liu, [arXiv 2602.12471](https://arxiv.org/abs/2602.12471) (v1 Feb 2026; v2 Jun 2026, COLT 2026). Lemma 3.11 / Thm 3.10. Same GD, same first-separation criterion. | Ω(nR/γ) for ηR² ≥ max{n, 32(R²/γ²)log(3R/γ)}, d ≥ 2 → Ω(nR²/γ²) for ηR² ≥ 60n log(nR²/γ²) | Lower bound larger by a factor of order R/γ. With the explicit constants, the gain is real once R²/γ² > 2²⁰. In the large-step regime it matches the O(nR²/γ²) upper bound up to a constant. | None | None | Needs d ≥ log₄(R²/γ²) rather than d ≥ 2, and n ≥ log₂(R²/γ²). Gives no improvement in d = 2, where O(nR/γ + (R²/γ²)log(R/γ)) holds (their Thm 2.1). |
| Tyurin, [arXiv 2412.08424](https://arxiv.org/abs/2412.08424) (AAAI 2025). Thm 5.1. Batch perceptron, i.e. the η→∞ limit. | Ω(n) at R, γ = Θ(1), limit algorithm only → Ω(nR²/γ²) at finite η | Adds the R²/γ² factor and applies to finite η. | Limiting perceptron → actual finite-step GD | None | Dimension condition as above |
| Wen–Wen–Teng, [arXiv 2610.01459](https://arxiv.org/abs/2610.01459) (v1, 1 Oct 2026, unrefereed). Thm 1, Cor. 2. | Θ((log η)^{min(n−2,d−2)}) for fixed n and γ ≤ γₙ, with unspecified constants. This bounds loss transition, not separation. → Ω(nR²/γ²) | Not comparable. Their result has no explicit (n, γ) dependence; ours has no growth in η. | None | None | Their bound holds for every d ≥ 3 at fixed n. Ours needs d growing like log(R²/γ²). |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105](https://arxiv.org/abs/2504.04105) (v2 Apr 2025). Thm 3.2: any batch first-order method. | Ω(min{R²/γ², log n}) → Ω(nR²/γ²) for constant-step GD only | Much larger, but only for one fixed method | None | None | This is not a problem-class bound. Their Thm 2.1 adaptive-step GD reaches small averaged-iterate loss after R²/γ² steps, but it needs loss values. Tyurin's normalized LR+GD (Thm 6.1) needs O(R²/γ² + log n/(η γ²)) steps. Both beat constant-step GD by a factor of about n. |

**Standard-reduction check.** I found no prior Ω(nR²/γ²) example for constant-step GD or for the batch perceptron. Embedding or rescaling the 2-D examples of Crawshaw–Liu and Tyurin gives only Ω(nR/γ) or Ω(n).

**Proof mechanism.** The new ingredients are:
- a chain dataset with an integer Gram matrix and an inverse with entries growing like 2ʲ;
- an odd-multiplicity parity argument that keeps batch-perceptron scores half-integral;
- a tracking bound from logistic GD to the perceptron lattice;
- point duplication, which converts any η into an effective step of order log(nR²/γ²).

**Proof ancestry.** The ancestry is limited. The batch-perceptron limit is due to Tyurin, and the matching upper bound is the Novikoff potential.

**Search coverage.** Searches on 2026-12-07 covered arXiv and the COLT, ICML, NeurIPS and AAAI proceedings on large-step logistic GD and batch-perceptron lower bounds.
- Read: the main statements of the papers above, plus Gong–Li ([2610.06675](https://arxiv.org/abs/2610.06675), Thm 2.2: upper bounds with prefactor ≍ nγ⁻⁴ in R = 1 units) and Musat–Boumal ([2610.26748](https://arxiv.org/abs/2610.26748): upper bound 4n/γ² and a d = 3 counterexample to η-uniform transition).
- Read only through summaries, not verbatim: Crawshaw–Liu Lemma 3.11 and their §4 conjecture. The conjecture was cross-checked through Wen–Wen–Teng's verbatim description of it.
- The companion note's citation of Zhang et al. as "JMLR 2026" is unverified; arXiv lists no venue.
- The result was introduced in commit 63a22490 on 2026-12-07. Wen–Wen–Teng and Musat–Boumal (October 2026) are therefore prior, and they had already broken the η-independent form of the conjecture in d ≥ 3.
- I did not run the build or the axiom audit.

## Conclusion

**Yes: this is a new and essentially tight lower bound for constant-step GD, not a faster algorithm.** The strongest prior lower bound for the same method and the same first-separation criterion is Crawshaw–Liu's two-dimensional instance, Ω(nR/γ).

| Large steps, ηR² ≥ 60n log(nR²/γ²) | First-separation iterations |
|---|---|
| Prior lower bound (Crawshaw–Liu) | Ω(nR/γ) |
| This theorem, for d ≥ log₄(R²/γ²) | Ω(nR²/γ²) |
| Known upper bound (Novikoff/Tyurin) | O(nR²/γ²) |

The theorem therefore settles the large-step worst case at Θ(nR²/γ²) up to a universal constant. It also refutes the polynomial form of Crawshaw–Liu's conjecture that the transition takes Õ(nR/γ + R²/γ²) steps in every dimension. The gain over the conjecture is a factor of about min(n, R/γ).

The comparison proves a strictly larger necessary budget. My literature search found no earlier construction of this order. However, other papers had already shown in October 2026 that the η-independence part of the conjecture fails for d ≥ 3. The new claim is the explicit (n, R/γ) scaling, not the first refutation of η-independence.

Limitations:
- The bound needs dimension of order log(R²/γ²); fixed d ≥ 3 is open.
- For moderate step sizes it is not tight.
- It says nothing about the problem class: adaptive or normalized GD finds a separator in about R²/γ² steps.

The contribution that can be claimed is a tight worst-case first-separation bound for a central algorithm, answering a recent COLT question in dimension of order log(R²/γ²).

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
