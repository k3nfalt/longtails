# Novelty assessment: LogisticTargetLoss

## Budget review on 14 December 2026

For the current [upper bound](../../LongTails/Theorems/LogisticTargetLoss.md), write $\kappa=(R/\gamma)^2$, $H=\varepsilon^{-1/2}$, $L=\log H$ and $G=2^{91}L$. When $n<H$, the public step $H/R^2$ suffices within $\lceil2144\kappa H\rceil$ calls if $\kappa\ge H$ or $\min(n,\kappa)\ge G$. Otherwise the choice between the rank and sample bounds depends only on whether $\kappa\le n$. The low-accuracy budget is unchanged.

In the middle row $G\le\min(n,\kappa)$ and $\kappa<\min(L^3,H)$. The scalar bound there is at most $2145\exp(2L)$. It has the same order as the generic scalar estimate of Musat and Boumal, Corollary 4.2, cited below. The public budget keeps the larger $\lfloor\exp(2\kappa+10)\rfloor$ in that row. The sharper comparison follows directly from the hitting-time estimate for the same step. The [paired comparison](../../LongTails/Proofs/LogisticTargetTable.lean) now bounds $\log T$ above and below by constant multiples of $L$ in that row. The rank and sample exponents still have gaps.

## Original review of 9 December 2026

The following assessment records the earlier budgets and literature search. The updated comparisons above refer to the sharper results for the optimal first-hit time.

**What is proved.** Full-batch logistic GD starts at 0 and uses one constant step chosen from (n, R, γ, ε) only. Each call returns the full gradient and the bit `loss ≤ ε`, and the method freezes at the first success. [`result`](../../LongTails/Theorems/LogisticTargetLoss.lean) shows that within the budget the output has empirical logistic loss ≤ ε on every instance. An instance is n signed rows in ℝⁿ with exact max norm R and exact max-margin γ. ([setup](../../LongTails/Setups/SeparableLogisticLossGD.lean), [steps](../../LongTails/Algorithms/LogisticTargetLoss.lean), [rank step](../../LongTails/Algorithms/SeparableLogisticBinomialRate.lean))

**Proved complexity.** Assume n ≥ 5, R²/γ² ≥ 64 and 0 < ε < log 2. Here n is the sample size, R the largest row norm, γ the margin, ε the target loss, and `ℓ = 512·n·(R²/γ²)·(1+½log(1/ε))`. The full-gradient calls are:

- n ≥ ε^{-1/2}: O((R²/γ²)(log 2 − ε)·min(n, ε⁻¹log(2/ε))).
- n < ε^{-1/2}, rank rows: ℓ^{R²/γ²+4}. These apply when R²/γ² < 2⁹⁰log(1/ε) ≤ n, or when R²/γ² ≤ n < 2⁹⁰log(1/ε).
- n < ε^{-1/2}, middle row: e^{2R²/γ²+10}. This applies when 2⁹⁰log(1/ε) ≤ min(n, R²/γ²) and R²/γ² < min(⅛log³(1/ε), ε^{-1/2}).
- n < ε^{-1/2}, sample row: ℓ^{2n+4}. This applies when n < 2⁹⁰log(1/ε) and n < R²/γ² < ε^{-1/2}.
- All other cases: ⌈2144(R²/γ²)ε^{-1/2}⌉.

The budget is this case split. It does not take the minimum over cases.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Musat–Boumal, [arXiv 2610.26748v1](https://arxiv.org/html/2610.26748v1) (19 Oct 2026), Cor. 4.2 via App. A (binary case). Step η = γ²T/32 after rescaling, which uses public parameters only | O((R²/γ²)·max(n, ε^{-1/2})) → the case formula above | Better only (i) when n > ε⁻¹log(2/ε), by a factor nε/log(2/ε), and (ii) in rank/sample rows when (exponent)·log ℓ < ½log(1/ε), e.g. ε < ℓ^{-2(R²/γ²+4)}. **Worse** by astronomical factors in the middle row (e^{2R²/γ²} ≥ ε^{-2⁹⁰}) and in rank rows when (R²/γ²+4)·log ℓ > ½log(1/ε) | None: same class (their ‖x‖ ≤ 1 and margin-γ class contains this one after scaling by R) | None. Both bound loss ≤ ε; their bound is at the fixed iterate T, which implies first-hit | Theorem budget is not min'ed with the κ/√ε bound that its own scalar step proves |
| Gong–Li, [arXiv 2610.06675v1](https://arxiv.org/html/2610.06675v1) (5 Oct 2026), Cor. 2.3(i) with Thm 2.2. Step η = 1/(εR²); exponent p = O(min(n, R²/γ²)·log(R²/γ²)) | O((R⁴/γ⁴)log(R²/γ²)(n+log²(R²/γ²))·log^p(1/ε)), valid for ε ≤ ε₀ = 1/Õ(R²/γ² + log n) → ℓ^{R²/γ²+4} or ℓ^{2n+4} | **Not uniform.** Example: n = 5, R²/γ² = 10⁶, ε = e^{-2·10⁸} gives e^{562} vs about e^{1070}. The theorem loses when n is large, since n^{R²/γ²+4} replaces their linear n | Covers ε ∈ (ε₀, log 2), but there Musat–Boumal already applies | None | Exponent R²/γ²+4 vs their p ≈ ν(1 + ln(18h·γ⁻²R²/ν)/ln ν) |
| Wu–Bartlett–Telgarsky–Yu, COLT 2024, [arXiv 2402.15926](https://arxiv.org/abs/2402.15926). Thm 1 (step 1/R²) and Cor. 2 | O((R²/γ²)ε⁻¹log²(2/ε)) and O((R²/γ²)max(n, ε^{-1/2}log(1/ε))) → row-wise bounds above | At most one log(2/ε) factor (low row, n ≥ ε⁻¹log²(2/ε)), plus a 1/(log 2 − ε) factor near the initial loss. The κε^{-1/2} rows remove the log in Cor. 2, but Musat–Boumal had already done so | None | None | Constant 2¹⁷ in the low row |
| Wen–Wen–Teng, [arXiv 2610.01459v1](https://arxiv.org/abs/2610.01459) (1 Oct 2026), Cor. 3. Valid only for γ/R ≤ γ_n, with non-explicit constants depending on (n, γ/R) | O_{n,γ/R}(log^{n−2}(1/ε)) → ℓ^{2n+4} | Worse as ε → 0 for fixed n, γ/R (exponent n−2 vs 2n+4); the theorem gives explicit constants | Covers every γ ≤ R/8, where their small-margin restriction may fail (γ_n not verified) | None | None |

**Reduction and mechanism.** The κε^{-1/2} rows follow from the Musat–Boumal constant-step analysis. The low row is a descent-lemma estimate that tracks Δ = log 2 − ε. The rank and sample steps use explicit binomial and interval counts. These play the same role as Gong–Li's bounded-depth hierarchy, which is proof ancestry, with different constants. I found no new phenomenon in this direction. The polylog(1/ε) behaviour under public constant steps is already in Gong–Li and Wen–Wen–Teng. The paired lower bound is a separate theorem and is not assessed here.

**Search coverage (2026-12-09).** I read the theorem statements of the four papers above, partly through fetched summaries; Theorem 4.1 of Musat–Boumal and γ_n of Wen–Wen–Teng were not verified. I checked Crawshaw–Liu (COLT 2026, d = 2) and Zhang et al. 2025 (adaptive steps, O(γ⁻²) calls) at abstract or theorem level. I did not check whether some small-step analysis already gives κε⁻¹log(1/ε). The result was introduced in commit d6f958d3 (2026-12-09), after all four papers, and no earlier repository theorem uses this setup. The companion note is accurate in citing Musat–Boumal's O(κ max(n,H)). It omits Gong–Li's Cor. 2.3 polylog bound and Wen–Wen–Teng's Cor. 3 as competing upper bounds, and it does not say that its rank and middle budgets can exceed κH. I ran no build or audit.

## Conclusion

**Mostly another analysis: the gains are confined to log factors and to targets ε far beyond any practical precision, and in parts of the parameter space the budget is worse than an existing public-step bound.**

The strongest baseline is Musat–Boumal Cor. 4.2 (Oct 2026). With a constant step built from public parameters, it reaches loss ε within O((R²/γ²)max(n, ε^{-1/2})) calls. For the polylogarithmic regime, the baseline is Gong–Li Cor. 2.3 with η = 1/(εR²).

| Regime | Best prior | This theorem |
|---|---|---|
| n ≥ ε⁻¹log²(2/ε) | (R²/γ²)ε⁻¹log²(2/ε) | (R²/γ²)ε⁻¹log(2/ε) |
| n < ε^{-1/2}, small n, ε → 0 | Gong–Li log^{O(n·log(R²/γ²)/log n)}(1/ε) | ℓ^{2n+4} |
| middle row, many rank-row cases | (R²/γ²)ε^{-1/2} | e^{2R²/γ²} or ℓ^{R²/γ²+4}, far larger |

The sample-row exponent can beat Gong–Li when n is small and R/γ is large. That requires ε below e^{-10⁸}-type values, and Wen–Wen–Teng's exponent n−2 is better asymptotically where it applies.

What can be claimed is an explicit, fully quantified constant-step GD upper bound, with fixed numerical constants, covering every ε < log 2. It removes one logarithm at low accuracy, and it improves the explicit log(1/ε) exponents in a corner where ε is astronomically small. The main mechanisms were already published in October 2026, so the gain is modest.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
