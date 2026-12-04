# Novelty assessment: SeparableLogisticLossGDStaircaseLowerBound

[`result`](../../LongTails/Theorems/SeparableLogisticLossGDStaircaseLowerBound.lean) proves the following in the [setup](../../LongTails/Setups/SeparableLogisticLossGD.lean): for every valid `(n, R, γ, ε)` and every constant step `η > 0`, the zero-initialized GD algorithm `gd p η` from that setup, which freezes at the first query whose returned bit says the loss is at most ε, still has empirical logistic loss above ε after any budget up to the bound below. The failing dataset has exactly the stated radius and margin and is constructed in [StaircaseBudget](../../LongTails/Proofs/SeparableLogisticStaircaseBudget.lean).

**Proved budget (exact).** Here `n` is the sample size (data lie in ℝⁿ), `R` the exact maximum norm, `γ` the exact maximum margin, `ε < log 2` the target loss, `c = R²/γ²`, and `L = ln(1/(2nε))`:

T ≥ max over integers r with 2 ≤ r ≤ n−r and r + n²/((n−r)²−r) < c ≤ n−r of
( ⌊ L / (400 r ln(2²² r c / min{1, c − r − n²/((n−r)²−r)})) ⌋ − 1 )^(r−1).

The bound is zero unless `ε ≲ e^{−25000}/n`. At the largest admissible depth, the exponent of `ln(1/ε)` is `⌈c⌉−3`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| PR #298 lower bound `OracleTemplate.SeparableLogisticLossGDLowerBound.result`, term `SeparableLogisticRepeatedBudget.term` (branch `agent/logistic-uniform-081825`, commit `8cc85e9c`, 2026-12-04 06:28 UTC; **prior** but unmerged) | For each 2 ≤ r ≤ n−1, put k = n−r, b = k(c−1)−2r, s = 2rk/(b+√(b²−4r²c)), and a = (1−s)/(r−1). If 2r√c ≤ b and s < 1, the bound is (m−1)^(r−1), with m ≈ (L/100 − ln(1024 max{r, c/r, 1/a}))/(2(r−1) ln(1/a)). → the selected bound above | **Worse.** The condition s < 1 is algebraically equivalent to c > r + n²/((n−r)²−r), so the threshold is the same. In a high-precision grid check over every admissible (n, c, r) tested, the earlier term's per-level length was at least 2.56 times larger, and it was never smaller. | None. The earlier side condition 2r√c ≤ (n−r)(c−1)−2r is weaker than c ≤ n−r. For example, at n = 13 and c = 11, the selected bound has depth 2 only, while the earlier term reaches depth 6. | None | The selected theorem is a cleaner stand-alone statement. In the earlier PR theorem, this term sits in the final `else` branch, but the earlier branches give far larger budgets wherever this theorem is nonzero (checked analytically). |
| PR #298, the same theorem's arbitrary-rank branch (commit `63ee0e69`, 2026-12-04 10:54 UTC; **prior**, unmerged) | For c > 6, k = ⌊c⌋−1, n ≥ 2³⁰k⁴, and nε < log 2: ⌊cn/2⁴⁴ + (ln(2/ε)/v)^(k−2) + (X/v)^(k−1)⌋, where v = 2¹⁸k(1+ln 4k) and X = ln(2/ε)/ln(4/max{ε, c−C_k(n)}). This branch has a matching upper bound for fixed k. → the selected bound | Same exponent `⌈c⌉−3`. The selected per-level denominator 400r·ln(2²²rc/q) is smaller than 2¹⁸k(1+ln 4k)·ln(4/q), so the gain is a factor of roughly `[10³ min{ln k, ln(1/q)}]^(r−1)`. This is a constant for fixed depth and does not close the PR's own upper/lower gap. | Covers n < 2³⁰k⁴, but row 1 already covers that range. | None | No `cn` term and no `L^(k−2)` term. |
| Wen–Wen–Teng, [arXiv:2610.01459v1](https://arxiv.org/abs/2610.01459) (2026-10-01), Thm 1 and Prop 13 | Transition time ≥ c_k (ln η)^(min{n,d}−2) for γ ≤ γ̄_k, with constants that are not explicit, and only for sufficiently large η → the selected bound | Not comparable. Their result bounds transition time at large η, not queries to reach ε minimized over all η > 0. | Their result needs a small margin. The selected bound is explicit in (n, c) with the threshold C_r(n), but row 1 already has this. | None | None |

**Standard-reduction check.** The construction (identical helper rows, firing schedule) reuses PR #298's firing/schedule/shadowing modules unchanged and WWT's copied-sample device. The genuinely different ingredient is the helper-row geometry `SeparableLogisticCopiedHelper` and the two-dimensional moderate-step branch. However, PR #298's `SeparableLogisticRepeatedGeometry` already reaches the same threshold. Gong–Li ([arXiv:2610.06675v1](https://arxiv.org/abs/2610.06675), Thm 2.2) prove only upper bounds and state that lower bounds are open. Zhang–Wu–Lin–Bartlett ([arXiv:2504.04105v2](https://arxiv.org/abs/2504.04105), Thms 2.1 and 3.2) show that adaptive-step GD reaches any ε in O(c) steps, measured at the averaged iterate. That makes constant-step GD's polylog cost a fixed-method question rather than a problem-class bound.

**Search coverage (2026-12-04).** I searched arXiv, COLT proceedings, and web results on large-step logistic GD and edge of stability, and read the theorem statements of WWT, Gong–Li, and Zhang et al. I also read all PR #298 branch commits in local Git history. I did not build either PR's Lean proofs; the PR #298 proofs contain no `sorry`. **Note discrepancy:** the companion note says PR #298's general-depth lower bound "needs 24r² ≤ c" (term A) and claims r ≥ 5 is new. It overlooks the earlier terms `B` (RepeatedBudget) and `W` (HotBudget) of the same theorem, as well as the `63ee0e69` arbitrary-rank branch.

## Conclusion

**No—the earlier PR #298 lower bound already gives a larger budget wherever this one is nonzero.** Both results concern constant-step GD from zero on separable logistic data, with exact margin and radius, and quantify over every step η.

| | per-level length at depth r | threshold | sample condition |
|---|---|---|---|
| PR #298 `RepeatedBudget` (8cc85e9c) | ≈ L/(200(r−1) ln((r−1)/(1−s))) | c > r + n²/((n−r)²−r) | 2r√c ≤ (n−r)(c−1)−2r |
| This theorem | L/(400 r ln(2²² r c/q_r)) | same | r ≤ n−r and c ≤ n−r |

Here L = ln(1/(2nε)). The thresholds coincide exactly. In high-precision checks the earlier term is always at least 2.56 times longer per level, and its sample condition admits more depths.

Relative to published literature, an every-step lower bound with exponent `⌈c⌉−3` that jumps at `c = r + n²/((n−r)²−r)` does appear to be new: WWT's lower bound is asymptotic in η and requires a small margin. But that novelty belongs to the earlier, still-unmerged PR #298, written in this same repository about five hours before this commit. The remaining uncertainty is that I did not compile PR #298, and its verification is reported as unfinished. If its proof failed, this theorem would carry the general-depth claim.

What can be claimed is an independent, simpler-to-state proof of a threshold staircase lower bound that the repository had already obtained with larger constants.

**Verdict: NO IMPROVEMENT**
**Confidence: medium**
