# Novelty assessment: `EmpiricalLogisticExcessGDLowerBound`

[`OracleTemplate.EmpiricalLogisticExcessGDLowerBound.result`](../../LongTails/Theorems/EmpiricalLogisticExcessGDLowerBound.lean) proves the following. For every positive constant step η, and every call count up to the budget, zero-start GD fails on some admissible dataset. This GD freezes once the loss bit reports `F(w) ≤ ε`, and it fails the criterion empirical excess loss `F(w_b) − inf F ≤ ε` at the current iterate. The hard dataset has n signed rows in ℝⁿ, exact radius R and exact margin γ ([setup](../../LongTails/Setups/EmpiricalLogisticExcessGDLower.lean), [GD and oracle](../../LongTails/Setups/SeparableLogisticLossGD.lean)). At γ = 0 the call count is arbitrary, and there is an optional local version near any zero-margin center Z with ε < V(Z) − m(Z).

**Necessary full-gradient calls.** Parameters: n = sample count (and dimension), R = maximum row norm, γ = margin, ε = accuracy. The result requires 0 < ε < log 2 and n ≥ 128(1 + ½log(1/ε)), and either γ = 0 or (R/γ)² ≥ 2⁷⁶(1 + ½log(1/ε))³. Under these conditions:

- For γ > 0: `N ≥ Ω(1 + (R/γ)²(log 2 − ε)·min{max(n, ε^{-1/2}), log(2/ε)/ε})`.
- For γ = 0, R > 0, ε < (1 − 1/n)log 2: `N = ∞`.

The proved constants are 2⁻¹⁸⁰⁰⁰ when n < ε^{-1/2} and 2⁻³⁵ otherwise. The first branch is therefore vacuous unless (R/γ)²ε^{-1/2} ≥ 2¹⁸⁰⁰⁰.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository PR #298, positive-margin loss lower bound (open PR, not on `main`). Its proofs were imported in commit 940b37c6 (2026‑12‑07) and called through `positive_lower` in [`EmpiricalLogisticPositive.lean`](../../LongTails/Proofs/EmpiricalLogisticPositive.lean). | Ω(1 + (R/γ)²(log2−ε)·min{max(n,ε^{-1/2}), log(2/ε)/ε}) for every η → identical | None: same order. For γ > 0 we have inf F = 0, so excess equals loss. | Positive margin → also γ = 0, plus local windows | Loss → excess loss; identical when γ > 0 | Same regime restrictions |
| Wu–Bartlett–Telgarsky–Yu, [COLT 2024, Thm 3](https://arxiv.org/abs/2402.15926) | One fixed 2‑point dataset, γ < 0.1. For any η that keeps the loss non‑increasing, loss ≥ c₀(γ)/t, i.e. Ω_γ(1/ε) → bound above, for every η | Not comparable. Theirs grows faster in ε, but only for steps with monotone loss. This one covers all η, including the large unstable steps that their own Cor. 2 uses. | Monotone-loss steps → all positive steps | None | γ-dependence unspecified in theirs. This one needs n ≥ 128L and dimension n. |
| Crawshaw–Liu, [COLT 2026, Thm 3.10](https://arxiv.org/abs/2602.12471) (statement read only through a summary) | For d = 2 and η ≥ max{n, 32γ⁻²log(3/γ)}, time to reach loss O(1/η) is Ω(nR/γ + R²/γ²) → (R/γ)²·min{…} for all η | Larger necessary budget by a factor R/γ in n. Adds a dependence on ε, at least ε^{-1/2}. | Large steps only → all steps. Their d = 2 data embeds into the ℝⁿ class. | None | Their criterion is reaching the stable phase, not accuracy ε |

**Upper-bound gap.** Wu et al. Cor. 2 gives Õ((R/γ)²max(n, ε^{-1/2})). The companion theorem [`EmpiricalLogisticExcessGD`](../../LongTails/Theorems/EmpiricalLogisticExcessGD.lean) gives ⌈2¹⁷(R/γ)²Δ·min{max(n,H),M}⌉, so the two bounds are tight in order. The n ≥ 128L restriction is essential. For fixed small n, [Wen–Wen–Teng (2610.01459, Cor. 3)](https://arxiv.org/abs/2610.01459) and [Gong–Li (2610.06675, Cor. 2.3)](https://arxiv.org/abs/2610.06675) prove (log 1/ε)^{O(n)} upper bounds for constant-step GD. Adaptive-step GD ([Zhang–Wu–Lin–Bartlett, Thm 2.1](https://arxiv.org/abs/2504.04105)) needs only O((R/γ)²) steps, but for the averaged iterate. The lower bound therefore separates constant-step GD from the problem-class complexity rather than bounding the class.

**Reduction check.**
- The positive-margin branch is a direct substitution of PR #298's loss lower bound, since inf F = 0 when γ > 0.
- The global zero-margin branch is a norm-growth corollary. Because ‖∇F‖ ≤ R, every iterate satisfies ‖w_t‖ ≤ tηR. Take one zero row, rows ±√(R²−δ²)e₁ + δe₂, and n−3 copies of δe₂. On this dataset, convexity shows excess ≥ (1−1/n)log(1+e^{−δtηR}), which tends to (1−1/n)log 2 as δ → 0. This is the classical absence of a uniform rate when the minimizer is unbounded.
- Only the local threshold V(Z) − m(Z) uses new machinery. That machinery is the certificate envelope and the exact-radius perturbations along a common normal. Its mechanism is the same bounded drift.

**Search coverage (2026‑12‑07).**
- Searched arXiv and COLT/JMLR: Ji–Telgarsky 2018, Freund–Grigas–Mazumder 2018, Wu et al. 2024, Zhang et al. 2025/JMLR 2026, Crawshaw–Liu 2026, the three Oct‑2026 preprints, and Musat–Boumal 2610.26748.
- No lower bound over all steps in terms of ε was found.
- Crawshaw–Liu §3 and Zhang et al. §3 were read only through summaries. PR #298/#299 could not be opened (`gh` was unauthenticated).
- The companion note does not cite Crawshaw–Liu or Zhang et al. It also omits that the polylog upper bounds make the n ≥ 128L restriction necessary.

**Conclusion**

**Mostly no. The positive-margin rate was already proved in PR #298, and the zero-margin impossibility is a short standard argument.**

The positive-margin part needs no new work, because at γ > 0 excess loss equals loss. The result is then PR #298's bound, unchanged:

  `N ≥ Ω(1 + (R/γ)²(log2−ε)·min{max(n, ε^{-1/2}), log(2/ε)/ε})`, for every step, when n ≥ 128(1+½log(1/ε)).

Compared with the published lower bounds, this is stronger in quantifier. Wu et al. cover only monotone steps, and Crawshaw–Liu cover only large steps with d = 2. Credit for that, however, belongs to PR #298, not to this theorem.

At γ = 0, GD iterates have norm at most tηR. A zero-margin family whose near-minimizers need norm of order 1/δ therefore defeats any finite budget, which is the familiar no-uniform-rate effect of an unbounded minimizer. What is genuinely new is the local threshold V(Z) − m(Z), which says near which zero-margin datasets the obstruction persists. It refines a fixed-method behaviour and has no implications for the problem class. Adaptive-step GD already reaches loss ε in O((R/γ)²) steps at positive margin, and no lower bound is shown for general methods at γ = 0.

What can be claimed is a formalized endpoint result for constant-step GD: no uniform budget at zero margin, plus a local characterization. Neither improves complexity nor adds instances in a significant way. The novelty is limited rather than absent, because the local characterization does not appear in the literature.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
