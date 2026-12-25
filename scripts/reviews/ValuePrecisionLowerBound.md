# Novelty assessment: ValuePrecisionLowerBound

[`result`](../../LongTails/Theorems/ValuePrecisionLowerBound.lean) proves a lower bound for the [setup](../../LongTails/Setups/ValuePrecisionStationarity.lean) (no algorithm is needed; the [hard instances](../../LongTails/Proofs/ValuePrecisionHardness.lean) are the construction). For every randomized algorithm making joint value-and-gradient queries anywhere in ℝ^d, and every call count strictly below the budget, there are an L-smooth f with f(x₀) − inf f ≤ Δ and an oracle, fixed before the seed is drawn, for which the outer probability of ‖∇f(output)‖ > ε exceeds the tolerance (any value in [0, 1/4]). Clean replies give a value within η of f and a repeatable vector within ε/8 of ∇f; the oracle may replace at most k replies arbitrarily.

**Necessary budget.** The Lean threshold is ⌊max{k + LΔ/(2²⁵ε²), k√(L·min(η,Δ))/(128ε)}⌋ + 1, so

$$\Omega\Big(k+\frac{L\Delta}{\varepsilon^2}+\frac{k\sqrt{L\min(\eta,\Delta)}}{\varepsilon}\Big)\ \text{calls},$$

with L the gradient-Lipschitz constant, Δ the initial gap, ε the gradient tolerance, η the clean value error and k the number of faulty replies. It requires L, ε > 0, η ≥ 0, LΔ/ε² ≥ 2²⁶ and d ≥ 2³²(1+⌊LΔ/(2²⁵ε²)⌋)⁴. The third term is new; it exceeds the first two only when √(L·min(η,Δ)) > 128ε and k is large enough. Its proof branch (`phases`) is one-dimensional, so the dimension condition serves only the LΔ/ε² term.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository: [`CorruptedFirstOrderLowerBound.result`](../../LongTails/Theorems/CorruptedFirstOrderLowerBound.lean), commit dc759af6, 2026-11-19. Stated for η = ε²/(128L); its hard oracle uses exact values, so it applies for every η ≥ 0. | Ω(k + LΔ/ε²) → Ω(k + LΔ/ε² + k√(L·min(η,Δ))/ε) | Larger necessary budget by a factor of order k√(L·min(η,Δ))/(ε(k + LΔ/ε²)) when that exceeds 1. Example: L = ε = 1, η = Δ, k = Δ gives Ω(Δ) → Ω(Δ^{3/2}). None: same order when η ≤ 2¹⁴ε²/L or k√(L·min(η,Δ))/ε ≤ LΔ/ε². | Fixed value precision ε²/(128L) → any η ≥ 0 as a parameter (nested: the old class is one value of η). | None | None: same regime and dimension condition. |
| Chewi–Bubeck–Salim, ALT 2023 ([arXiv 2209.07513v2](https://arxiv.org/abs/2209.07513v2), 18 Mar 2023), §2.1 Theorem 2. Special case only: k = 0, exact gradient-only oracle, d = 1, randomized. | Ω(√(LΔ)/ε) → Ω(k√(LΔ)/ε) at η ≥ Δ | Factor k for k ≥ 1, in the regime where values carry no information (η ≥ Δ). | Clean oracle → at most k arbitrary replies; exact gradient-only → values with error η < Δ, where Δ is replaced by η. | None | At k = 0 the new term vanishes, and with exact values their Theorems 5–6 give Θ(log(√(LΔ)/ε)) in d = 1, so the gradient-only bound does not transfer. Their bound needs no dimension or LΔ/ε² threshold. |
| Carmon–Duchi–Hinder–Sidford, Math. Program. 2020 ([arXiv 1710.11606v3](https://arxiv.org/abs/1710.11606v3)), Theorem 2. Special case only: k = 0. | Ω(LΔ/ε²) → same, plus the two k-terms | None at k = 0: same order. | Clean → faulty oracle (nested). | None | Quartic instead of T² log T dimension, as in the November repository result. |

**Reduction check.** The new term is obtained by a short composition, not a black-box citation: (i) take a Chewi–Bubeck–Salim-type periodic family with M ≍ √(LD)/ε phases whose gradient is a common vector of norm ≥ 2ε except on one phase-specific interval; (ii) scale the amplitude to D = min(η,Δ) so that the value 0 is a clean reply for every phase; (iii) answer (0, common vector) until k faults are spent, so a phase is revealed only after k+1 visits, and pigeonhole leaves at least half of the phases unseen when 4N ≤ Mk. Step (i) reuses the repository's [`StationarityPulse`](../../LongTails/Proofs/StationarityPulse.lean) family from [`SharpConfidenceStationarityLowerBound`](../../LongTails/Theorems/SharpConfidenceStationarityLowerBound.lean) (4e657446, 2026-12-12), where IID masks play the role of the k lies. Steps (ii)–(iii) are new here and elementary; I found no earlier statement of them. Proof ancestry: Carmon et al.'s chain and the repository delay prefix supply the first two terms.

**Search coverage.** 2026-12-25 UTC; the result was introduced in commit 2dc8734c the same day. I searched repository theorems, arXiv and proceedings for stationarity lower bounds under a bounded number of corrupted first-order replies, corruption-budget optimization, searching with lies, and noisy-value line-search analyses. I read the Chewi–Bubeck–Salim theorem statements through ar5iv (main text only). Nearest external work uses different models: [Zhang–Cutkosky, ICML 2025](https://proceedings.mlr.press/v267/zhang25o.html) (convex regret), [arXiv 2510.03072](https://arxiv.org/abs/2510.03072) (convex subgradients with an error-magnitude budget) and [Scheinberg–Xie, arXiv 2511.19411](https://arxiv.org/abs/2511.19411) (probabilistic accuracy); none was read beyond abstracts. Not verified: the note's motivating citations (Ma et al., TrainSDC), the classical searching-with-lies literature in detail, and the paired [upper bound](../../LongTails/Theorems/ValuePrecisionUpperBound.lean), which I did not build or audit. The [companion note](../../LongTails/Theorems/ValuePrecisionLowerBound.md) matches the Lean statement; its "constant-factor characterization" holds only in the stated regime, with a constant gap near 2⁴¹, and relies on that upper bound.

## Conclusion

**Yes, the necessary budget is polynomially larger than the earlier bound, but only in a fault model defined in this repository and by an elementary argument.**

The strongest earlier lower bound for this oracle is the repository's own November result, which the classical clean bound of Carmon et al. plus k wasted replies already implies.

| | Necessary calls |
|---|---|
| Before | k + LΔ/ε² |
| Now | k + LΔ/ε² + k√(L·min(η,Δ))/ε |

The gain appears when loss values are coarse (η well above ε²/L) and faults are numerous. With L = ε = 1 and η = Δ = k, the bound grows from order Δ to order Δ^{3/2}. With precise values, or when k√(L·min(η,Δ))/ε ≤ LΔ/ε², nothing changes.

The comparison proves that gain. The literature search found no competing statement, but that reflects the absence of this model outside the repository rather than a hard open question. The hard family is the one-dimensional gradient-search construction of Chewi, Bubeck and Salim, already formalized here on 2026-12-12; the additions are shrinking it below the value error and a pigeonhole count of k lies per phase.

The bound's interest therefore lies in matching the paired upper bound, which carries the technical weight and which I did not audit. What can be claimed is a complete converse, with no missing term, showing that each fault costs order √(L·min(η,Δ))/ε calls when loss values are accurate only to η.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
