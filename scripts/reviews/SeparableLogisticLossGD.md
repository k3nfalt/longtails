# Novelty assessment: worst-case budget for tuned constant-step GD on separable logistic loss

[`OracleTemplate.SeparableLogisticLossGD.result`](../../LongTails/Theorems/SeparableLogisticLossGD.lean) proves the following. Take any n labelled rows in ℝⁿ with exact radius R and exact margin γ > 0, and any target 0 < ε < log 2. Zero-initialized GD then reaches empirical logistic loss ≤ ε within the stated number of full-gradient calls, using one constant step chosen from (n, ε, γ, R). The oracle also returns a bit for "loss ≤ ε", and GD freezes the first iterate where that bit is set ([setup](../../LongTails/Setups/SeparableLogisticLossGD.lean), [step choice](../../LongTails/Algorithms/SeparableLogisticLossGD.lean)). The output is a stopped iterate, not the last iterate of plain GD.

**Budget.** Write c = R²/γ² and δ = log 2 − ε.
- If c ≤ 2, the budget is 1.
- If δ ≤ 1/32, it is ⌈1024cδ⌉.
- If 2 < c ≤ 100/49, with β = 1 − 2/c, it is O(1 + β·min{n, max(1, β log(2/ε))/ε}).
- Otherwise, with ℓ = log(16c·max{n, 1/ε}):

  T = O( min{ c·log(2/ε)/ε, c·M, (nc + c²)(9cℓ + 2)^(n−2), nc + (257cℓ + 2)^(⌊8c⌋+1) } ).

  Here M = n when 9c·log(260cℓ) ≤ log n, and M = max{n, ε^(−1/2)} otherwise.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Musat–Boumal, [arXiv 2610.26748 v1](https://arxiv.org/abs/2610.26748) (19 Oct 2026, preprint), Cor. 4.2 at K = 2. Constant-step GD, plain gradient oracle. | O(c·max{n, ε^(−1/2)}) → O(c·n) when 9c·log(260cℓ) ≤ log n; O(c·log(2/ε)/ε) when n > log(2/ε)/ε | **Regime gains.** (i) If ε < n⁻² and the log n condition holds: factor 1/(n√ε). Example: c fixed, ε = n⁻³ gives cn^{3/2} → cn. (ii) If n > log(2/ε)/ε: factor nε/log(2/ε). Otherwise the bounds have the same order. | None | Worse: last iterate → first iterate with the success bit set | Needs a success-bit oracle. The steps can be astronomically large. Their Thm 5.1 gives an ε-free O(cn) bound, but its step depends on a trajectory gap that the setup does not provide. |
| Gong–Li, [arXiv 2610.06675 v1](https://arxiv.org/abs/2610.06675) (5 Oct 2026, preprint), Cor. 2.3. Step 1/ε; last iterate, monotone afterwards. | C·(log 1/ε)^p with C = Θ(c² log c·(n + log² c)) and p = O(min{r, c}·log c), r the data rank → table formula | In the log n regime, cn beats C(log 1/ε)^p by a factor ≥ c·log c·(log 1/ε)^p. At fixed n and c ≥ n, the polylog exponents are incomparable. | None. Their bound is rank-sensitive; this one is not. | Worse: last iterate → stopped iterate | Same success-bit oracle |
| Standard smooth-convex comparator: step 4/R², u = (log(2/ε)/γ)·w* | O(c·log²(2/ε)/ε) at the last iterate → O(c·log(2/ε)/ε) | Factor log(2/ε) wherever this term is the minimum, i.e. n > log(2/ε)/ε | None | Worse: stopped iterate | None beyond the success bit |
| Wen–Wen–Teng, [arXiv 2610.01459 v1](https://arxiv.org/abs/2610.01459) (1 Oct 2026), Cor. 3. Fixed n and γ. | O_{n,γ}((log 1/ε)^(n−2)) with implicit constants → (nc + c²)(9cℓ + 2)^(n−2) | Same exponent; the constants become explicit | None | Worse: stopped iterate | Same success bit |

**Reduction check.** The n-limited branch is not obtained by substituting into any of these theorems. It needs a new counting argument: nested intervals and a separator-decrement step that bounds the nesting depth by ⌊8c⌋ + 1.
- **Proof ancestry, not competitors.** Wu–Bartlett–Telgarsky–Yu ([COLT 2024](https://arxiv.org/abs/2402.15926), Thm 1) supply the split-comparator potential. Crawshaw–Liu ([COLT 2026](https://arxiv.org/abs/2602.12471), proof of Thm 2.1) supply the reciprocal-loss estimate after the stable phase begins.
- **Faster non-constant schedules.** Zhang–Wu–Lin–Bartlett ([arXiv 2504.04105](https://arxiv.org/abs/2504.04105), Thm 2.1) take about 1/γ² steps (with R ≤ 1), but their steps use loss values and they bound the averaged iterate. Kale et al. ([arXiv 2602.18946](https://arxiv.org/abs/2602.18946), Thm 3.3) use a gradient-only increasing schedule with rate exp(−Ω(t^{1/3})), but their constants depend on γ in an unspecified way. Constant-step GD is therefore not the best method for this problem class, and the result is a fixed-method analysis.

**Search coverage.** On 3 Dec 2026 I searched arXiv/JMLR/COLT for large-step and adaptive-step GD on separable logistic regression. Parts of Musat–Boumal Cor. 4.2/Thm 5.1, Gong–Li Prop. A.3 and Crawshaw–Liu Thm 3.10 were read only through summaries of truncated HTML. Gong–Li's constant inside p was not checked. The local history introduces the theorem on 2026-12-03 (commits 0498cb6c, 193c905c), so all four rows are prior work. The companion note credits the shrinking-margin O(c·max{n, ε^(−1/2)}) upper bound to Musat–Boumal, which agrees with this assessment. Its "matching" claims depend on the separate lower-bound theorem, which this report does not assess.

## Conclusion

**Yes, but only for constant-step GD and only in specific regimes: the proved worst-case iteration count beats every checked constant-step analysis there.**

The strongest baseline is Musat–Boumal's last-iterate bound O(c·max{n, ε^(−1/2)}). When ε < n⁻² and 9c·log(260c·log(16c/ε)) ≤ log n, which roughly means c ≲ log n / log log n, the budget drops to the sample-limited order:

|  | ε = n⁻³, c fixed |
|---|---|
| Musat–Boumal | c·n^{3/2} |
| Gong–Li | ≳ c²·n·(log n)^p |
| This result | 2144·c·n |

When n > log(2/ε)/ε, the c·log(2/ε)/ε branch also removes one logarithm from the classical small-step bound. Elsewhere the result matches known rates; it only gives explicit constants for the (log 1/ε)^(n−2) regime and refines the margin window near γ/R = 1/√2.

The costs are a success-bit oracle and a stopped iterate rather than a last iterate, plus enormous, finely tuned step sizes. For the problem class itself there is no gain: risk-adaptive GD needs about 1/γ² steps, though it uses loss values and bounds the averaged iterate. The claimable contribution is a sharper worst-case hitting-time bound for tuned constant-step GD in the many-sample, small-ε, moderate-margin regime, together with a new interval-nesting counting argument.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**: the gain concerns one deliberately restricted method, holds only in a narrow margin window, needs a stronger oracle, and weakens the output guarantee.
**Confidence: medium**
