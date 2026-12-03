# Novelty assessment: SeparableLogisticLossGDLowerBound

[`OracleTemplate.SeparableLogisticLossGDLowerBound.result`](../../LongTails/Theorems/SeparableLogisticLossGDLowerBound.lean) proves the following ([setup](../../LongTails/Setups/SeparableLogisticLossGD.lean), algorithm `gd p η` in the same setup). Take any constant step η > 0 chosen from the public (n, ε, γ, R). Full-batch GD starts at 0, gets the exact gradient plus the bit `F(w) ≤ ε` at each call, and freezes on success. For every such η there is a dataset of n labelled points in ℝⁿ, with exact margin γ and exact radius R, on which every iterate up to the public budget has empirical logistic loss above ε.

**Lower bound in the original parameters.** Write c = R²/γ² (inverse squared normalized margin), n for the sample size, and ε ∈ (0, log 2) for the target loss. One call is one full-gradient evaluation. The main branch says that for n ≥ 512, ε ≤ 1/512 and γ/R ≤ 7/10, at least

$$\Omega\Bigl(\tfrac{R^2}{\gamma^2}\,\min\{n,\ \log(1/\varepsilon)/\varepsilon\}\Bigr)$$

calls are needed. The public budget takes the maximum of this with several further terms:
- c(log 2 − ε)/2²⁰ when n ≥ 2 and γ/R ≤ 1/8.
- β·min{n, max(1, β log(2/ε))/ε}/2¹⁷ when γ/R ≥ 7/10, where β = 1 − 2γ²/R².
- (m−1)^{n−2}, where m ≈ log(1/(2nε)) / (400 n log(2²² n R²/γ²)), when 24(n−1)²γ² ≤ R².
- ⌊R²/(256γ²)⌋⁴ when 10 divides n, γ/R ≤ 2⁻¹²⁸ and ε ≤ (γ/R)¹⁷/65536.
- An attenuated term of order c·ε^{-1/2}/2¹⁸⁰⁰⁰ for n ≤ ε^{-1/2}. Its exponential loss factor exp(−O((log(1/ε))^{3/2}γ/R)) disappears when c ≳ log³(1/ε).

The companion [upper theorem](../../LongTails/Theorems/SeparableLogisticLossGD.lean) (same commit 193c905c, 2026‑12‑03) gives O(c·min{n, log(1/ε)/ε}) when n ≥ ε^{-1/2}. The main branch is therefore **Θ(c·min{n, log(1/ε)/ε}) with universal constants** when n²ε ≥ 1.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Crawshaw–Liu, [arXiv 2602.12471 v2](https://arxiv.org/abs/2602.12471) (Jun 2026), Thm 3.10. **Prior, special case**: η ≥ max{n, 32c·log(3√c)}, γ/R ≤ 1/6, d = 2, target 1/(8η) tied to η. | Ω(n√c + c) for those steps only. Gives nothing at fixed ε when η may be small. → Ω(c·min{n, log(1/ε)/ε}) for every η > 0 | n-term grows by a factor √c when √c ≤ n ≤ log(1/ε)/ε. E.g. c = √n, ε = 1/n: Ω(n^{5/4}) on restricted steps → Ω(n^{3/2}), matching the O(n^{3/2}) upper bound | Restricted large steps with an η-dependent target → all positive steps at a fixed public ε | None (the failure set is the same: all iterates before the budget) | Needs dimension ≥ 3 (setup uses d = n ≥ 512), n ≥ 512, ε ≤ 1/512. Its constant 2⁻³⁵ is very loose |
| Tyurin, [arXiv 2412.08424](https://arxiv.org/abs/2412.08424) (Dec 2024), Thm 5.1. **Prior, special case**: limit η → ∞, d = 2, c = Θ(1), separator target | Ω(n) → Ω(c·min{n, log(1/ε)/ε}) | Adds the factor c and covers finite steps | Batch-perceptron limit → every finite η | None | None beyond the above |
| Wen–Wen–Teng, [arXiv 2610.01459 v1](https://arxiv.org/abs/2610.01459) (1 Oct 2026), Thm 1 and Cor 2. **Prior**: fixed n and γ ≤ γₙ, η → ∞, target 1/(8η) | Θ_{n,γ}((log η)^{min(n−2, d−2)}) → (m−1)^{n−2}, m ≈ log(1/(nε))/(n log(n c)) | Same exponent n − 2. Gains explicit n, γ dependence and validity for all η at fixed ε | η-tied target → fixed ε, all steps | None | Needs 24(n−1)²γ² ≤ R². Constants are weaker |
| Wu–Bartlett–Telgarsky–Yu, [COLT 2024](https://proceedings.mlr.press/v247/wu24b.html), Thm 3. **Prior, special case**: η with monotone loss only, d = 2 | Ω_γ(1/ε), constant depending on γ → as above | Covers non-monotone (large) steps. Makes the n and c dependence explicit | Monotone-loss regime → all η | None | None |

**Reduction check.** Composing the rows above does not give the result. The closest attempt uses Crawshaw–Liu's bound (loss > 2/η for 1/(59γ²) steps), which transfers to a fixed ε only when η ≤ 2/ε. Even then it gives at most Ω(n√c + c), and no checked bound covers small steps at fixed ε. The c·n mechanism is genuinely new relative to Crawshaw–Liu's planar minority example: a rare row in a third coordinate, a persistent three-step oscillation of the majority, and integer minority masses of order max{1/n, ε/log(1/ε)}. The (log 1/ε)^{n−2} branch follows Wen–Wen–Teng's idea at fixed ε.

**Problem-class context.** Problem-class context is not a competitor. Zhang–Wu–Lin–Bartlett ([arXiv 2504.04105](https://arxiv.org/abs/2504.04105), Thm 2.1) show that adaptive-step GD reaches any ε after O(c) steps, measured on the averaged iterate. Their Thm 3.2 gives a lower bound for all first-order methods (I only saw a summary of it, not the statement). The theorem therefore shows that constant-step GD pays an extra factor min{n, log(1/ε)/ε} over the class minimax rate.

**Matching upper bound.** On the upper side, Musat–Boumal ([arXiv 2610.26748](https://arxiv.org/abs/2610.26748), Oct 2026, Thm 4.1) give O(c·max{n, ε^{-1/2}}). I saw only a summary of their Thm 4.1, not the statement.

**Search coverage.** Searched 2026‑12‑03 on arXiv, PMLR and web search, covering large-step and adaptive GD for logistic regression and perceptron lower bounds. Read verbatim: Wu et al. Thm 3, Zhang et al. Thms 2.1–2.2, Wen–Wen–Teng Thm 1, and Gong–Li ([2610.06675](https://arxiv.org/abs/2610.06675), which proves no lower bounds). Seen only as summaries: Crawshaw–Liu Thm 3.10, Tyurin Thm 5.1, and Musat–Boumal Thms 4.1, 5.1–5.2. I did not check the COLT 2026 version of Crawshaw–Liu that the note cites. The companion note is consistent with the Lean statement, and all its cited competitors predate the commit. I found no later work.

**Conclusion**

**Yes: this is a new and partly tight lower bound for constant-step GD, the most-used method on this problem, not just another analysis.** The strongest prior lower bound, Crawshaw–Liu's Ω(n/γ + 1/γ²), holds only for large steps tied to an η-dependent target in the plane. Here the bound holds for every step at a fixed public accuracy, and it matches the upper bound proved for this setup.

| | constant-step GD, worst case over datasets (n²ε ≥ 1) |
|---|---|
| best prior lower bound | Ω(n√c + c), large steps only |
| this result | Ω(c·min{n, log(1/ε)/ε}), every step |
| upper bound | O(c·min{n, log(1/ε)/ε}) |

Compared with the O(c) rate of adaptive-step GD, this shows that a constant step provably costs an extra factor min{n, log(1/ε)/ε}. That separation was not established before. When n < ε^{-1/2}, the bounds match only in partial windows: the lower terms carry very large constants or exponential attenuation, and the gap is unbounded when log c > ε^{-1/2}. The (log 1/ε)^{n−2} branch essentially transfers Wen–Wen–Teng's prior result to a fixed accuracy.

What can be claimed: the first lower bound at fixed accuracy, valid for every step size, that settles the worst-case iteration count of constant-step GD on separable logistic regression as Θ((R/γ)²·min{n, log(1/ε)/ε}) when n²ε ≥ 1. Confidence is medium because several competing theorem statements were checked only through summaries.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
