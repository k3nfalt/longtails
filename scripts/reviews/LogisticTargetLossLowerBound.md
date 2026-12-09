# Novelty review: `LogisticTargetLossLowerBound`

[`OracleTemplate.LogisticTargetLossLowerBound.result`](../../LongTails/Theorems/LogisticTargetLossLowerBound.lean) proves the following ([setup](../../LongTails/Setups/LogisticTargetLoss.lean), [GD family](../../LongTails/Setups/SeparableLogisticLossGD.lean)). Take full-batch GD started at 0 with any positive constant step chosen from the public parameters `(n, R, γ, ε)`. Each call returns ∇L(w) and the bit [L(w) ≤ ε], and GD freezes at the first success. For every step η and every budget b ≤ D there is a dataset in ℝⁿ, depending on η and b, with exact radius R and exact margin γ, on which the output after b calls has empirical logistic loss > ε. So the minimax first-hit time is ≥ D+1 ([`bracket`](../../LongTails/Proofs/LogisticTargetComplexity.lean)).

**Necessary full-gradient calls.** Let κ = R²/γ² (≥64), n ≥ 5 the sample count, 0 < ε < log 2, and H = ε^{-1/2}, with c₁ = e^{-10³⁴}, c₂ = 2^{-18000}e^{-3·2^{42}}, c₃ = 2^{-18000}. Then

- ε ≥ 1/n²: Ω(κ(log 2−ε)·min(n, log(2/ε)/ε)), with constant 2^{-42};
- n < ε^{-1/2} and κ ≥ ε^{-1/2}: ≥ c₁κ/√ε;
- 2⁹¹log(ε^{-1/2}) ≤ n < ε^{-1/2} and max(2⁹¹log ε^{-1/2}, log³ε^{-1/2}) ≤ κ < ε^{-1/2}: ≥ c₂κ/√ε;
- middle row: ≥ c₃ε^{-1/4};
- small-κ and small-n rows: ≥ c₃exp(κ/2⁹⁴) and ≥ c₃exp(n/2⁹⁴).

Because of the constants, the bound is vacuous unless κ/√ε > e^{10³⁴}, or exceeds a comparable astronomical threshold in the other rows. These are order statements only.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Wu–Bartlett–Telgarsky–Yu, [COLT 2024, arXiv:2402.15926v2](https://arxiv.org/abs/2402.15926), Thm 3 (prior) | L(w_t) ≥ c₀(γ)/t on one fixed 2-D dataset, for monotone (stable-phase) trajectories only, so Ω(c₀(γ)/ε) with unspecified γ-dependence → Ω(κ/√ε) when n < ε^{-1/2} ≤ κ | Not comparable: their bound does not apply to edge-of-stability steps. This result covers every step, including the large steps behind the accelerated rate | Only stable-phase steps → all positive public steps | None | Dataset depends on η and b. Constants are astronomical |
| Crawshaw–Liu, [arXiv:2602.12471v2](https://arxiv.org/abs/2602.12471), [COLT 2026](https://proceedings.mlr.press/v336/crawshaw26a.html), Thm 3.10 (prior) | Ω(κ + n√κ) steps to reach loss O(1/η) (transition time), only for η ≥ Ω̃(n+κ), with 2-D hard instances → Ω(κ/√ε) for target loss ε over all steps | When n < ε^{-1/2} ≤ κ, the necessary count grows from κ + n√κ to κ/√ε, a factor ≥ min(ε^{-1/2}, √κ)/2 ≥ ε^{-1/4}/2 (up to c₁) | Large steps and transition time only → every step, target-loss first hit | None | Needs dimension n. In d = 2 their Thm 2.1 reaches ε in O(n√κ + κ log κ) calls, independent of ε |
| Wen–Wen–Teng, [arXiv:2610.01459](https://arxiv.org/abs/2610.01459), 1 Oct 2026 (prior; abstract only) | Worst-case transition time Θ((log η)^{min(n−2,d−2)}) for fixed n and small γ, per step → exp(κ/2⁹⁴) and exp(n/2⁹⁴), minimax over steps, to a target loss | Not comparable: different quantity and quantifiers. Within fixed-step instances their exponent may be larger | Transition time at fixed η → target loss over all η | None | Theorem body not read |
| Zhang–Wu–Lin–Bartlett, [arXiv:2504.04105](https://arxiv.org/abs/2504.04105), [JMLR 27](https://jmlr.org/papers/v27/25-1941.html): adaptive GD and a first-order lower bound | Problem class: O(κ)-step burn-in with adaptive steps; the lower bound is for finding a separator → method-specific Ω(κ/√ε) | Separation, not a class bound: constant-step GD needs a factor ~ε^{-1/2} more than adaptive GD when n < ε^{-1/2} ≤ κ | None (narrower: one method) | None | Adaptive GD uses risk values, which this oracle returns only as a threshold bit |

**Upper-bound gap.** Musat–Boumal ([arXiv:2610.26748v1](https://arxiv.org/html/2610.26748v1), 19 Oct 2026, Cor. 4.2 with K = 2) give O(κ·max(n, ε^{-1/2})) with a public step. This matches the two κ/√ε rows, where n < ε^{-1/2}, up to the constants. The paired repository theorem [`OracleTemplate.LogisticTargetLoss.result`](../../LongTails/Theorems/LogisticTargetLoss.lean) matches the low-accuracy row. In the middle row the lower bound is ε^{-1/4} against an upper bound of min(κ/√ε, e^{2κ+10}). In the exponential rows, the exponents match only up to a factor log n + log κ + log log(1/ε). Gong–Li ([arXiv:2610.06675](https://arxiv.org/abs/2610.06675), Cor. 2.3) give a comparable polylog^{O(κ log κ)} upper bound and state that they prove no lower bounds.

**Reduction check and proof ancestry.** I found no substitution or reduction that yields a target-loss lower bound minimized over the step: the prior lower bounds fix η, restrict to stable steps, or bound only transition time. The new ingredients are retargeting hard datasets across accuracies and, for κ > ε^{-3/2}, a Brouwer-based block-shooting construction that realizes one trajectory. The simplex covering lemma behind it is adapted from Atlas (proof ancestry only).

**Search coverage.** I searched on 2026-12-09 across arXiv, COLT/PMLR and JMLR, for large-step and adaptive logistic GD and for transition-time and first-order lower bounds. I read the theorem statements of Wu et al., Crawshaw–Liu (partly via extracted text), Musat–Boumal Cor. 4.2 and Gong–Li. I read only the abstract of Wen–Wen–Teng, and did not read Musat–Boumal's Section 5 and Appendix E counterexample verbatim. The companion note's citations are consistent with what I checked. The theorem entered the repository on 2026-12-09 (commit `ecc5eb82`); I could not date the earlier source PRs. The upper-bound literature is from October 2026, so priority within this fast-moving thread is less certain than the comparison itself.

## Conclusion

**Yes: this is the first lower bound I found showing that no public constant step lets GD beat the accelerated κ/√ε rate.**

The strongest upper bound is Musat–Boumal's constant-step rate, which builds on Wu et al. Previous lower bounds covered only stable steps (Wu et al.), only large-step transition time in two dimensions (Crawshaw–Liu), or one step at a time (Wen–Wen–Teng). This theorem minimizes over every positive step chosen from (n, R, γ, ε):

| Regime | Upper (prior) | Lower (this) |
|---|---|---|
| n < ε^{-1/2} ≤ κ | O(κ/√ε) | Ω(κ/√ε) |
| ε ≥ 1/n² | O(κ(log2−ε)min(n, log(2/ε)/ε)) (paired repo theorem) | same order |

So constant-step GD is pinned down in these regimes. It is provably slower than adaptive-step GD (whose burn-in is O(κ) steps; I did not verify its exact ε-dependence), and slower than constant-step GD restricted to two-dimensional data.

The limitations are real. The hidden constants, such as e^{-10³⁴}, make the bound meaningful only asymptotically, and the middle and exponential rows leave polynomial or logarithmic-exponent gaps. The result concerns one popular method, not the problem class. Priority is supported by my search but not certain, given the October 2026 papers I could not read in full.

What can be claimed is a new minimax-over-step lower bound for constant-step logistic GD that matches the best known upper bounds in the high-accuracy, large-κ and low-accuracy regimes.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
