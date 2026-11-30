# Novelty assessment: `HolderNoiseLevelAllocation`

[`result`](../../LongTails/Theorems/HolderNoiseLevelAllocation.lean) proves the following. Take any L-smooth f with initial gap Δ, on a separable Hilbert space. Give it an unbiased, IID, paired same-sample oracle whose centered noise e = g − ∇f satisfies E‖e‖² ≤ σ² and E‖e(x)−e(y)‖² ≤ M‖x−y‖^{2ν}, with 0 < ν ≤ 1 ([setup](../../LongTails/Setups/HolderNoiseNonconvex.lean)). Then a uniformly random iterate of the selected [dyadic variance-reduced configuration](../../LongTails/Algorithms/HolderNoiseLevelAllocation.lean) satisfies **E‖∇f(x_out)‖ ≤ ε**. All parameters are known.

**Proved budget.** Here L is the smoothness constant, Δ the initial gap, σ² the noise variance, (M, ν) the Hölder constant and exponent of the noise increments, and ε the target. One call is one paired query. Universal constants are suppressed:

$$
N=O\Big(\min\Big\{1+\tfrac{L\Delta+\sigma^2}{\varepsilon^2}+\tfrac{L\Delta\sigma^2}{\varepsilon^4},\;
\log^2\!\big(2+\tfrac{L\Delta}{\varepsilon^2}\big)\Big[1+\tfrac{L\Delta+\sigma^2}{\varepsilon^2}+\tfrac{\Delta}{\varepsilon^3}\max(B_-,B_+)\Big],\;
1+\tfrac{L\Delta+\sigma^2}{\varepsilon^2}+\tfrac{\Delta}{\varepsilon^3}\,\tfrac{B_\nu}{|\nu-1/2|^{2}}\Big\}\Big),
$$

where B₋ = M(L/ε)^{1−2ν} and B₊ = M^{1/(2ν)}σ^{2−1/ν}. B_ν is B₋ for ν < 1/2 and B₊ for ν > 1/2, and the third entry is absent at ν = 1/2. The Lean constants are 512(1−2^{ν−1/2})^{−2} and 256((1−2^{1/2−ν})^{−1}+(1−2^{−1/2})^{−1})². Both are Θ(|ν−1/2|^{−2}). Only the third entry is new.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository [`HolderNoiseMinimaxUpper`](../../LongTails/Theorems/HolderNoiseMinimaxUpper.lean) (commit c870310f, 17 Nov 2026), identical setup | min of the first two entries → N | Removes the log²(2+LΔ/ε²) factor from the variance-reduced branch when ν ≠ 1/2 and \|ν−1/2\| ≳ 1/log(2+LΔ/ε²), provided that branch is the minimum. Example: L=M=σ=Δ=1, ν=1/4 goes from ε^{−7/2}log²(1/ε) to ε^{−7/2}; ν=3/4 goes from ε^{−3}log²(1/ε) to ε^{−3}. | None (same class) | None (same uniform-iterate output, all parameters known) | Constant blows up like \|ν−1/2\|^{−2}; no change at ν = 1/2. |
| Minibatch SGD, [Ghadimi–Lan 2013, Cor. 2.2](https://arxiv.org/abs/1309.5549), plus Jensen; full class | O(1+(LΔ+σ²)/ε²+LΔσ²/ε⁴) → N | Factor ≍ \|ν−1/2\|²·R^{−1} (ν<1/2) or \|ν−1/2\|²·R^{−1/(2ν)} (ν>1/2), with R = Mε^{2ν}/(L^{2ν}σ²); a gain when that ratio is ≫ 1 and σ ≥ ε. This gain was already present, up to log², in the previous row. | None | None | Paired same-sample queries and the Hölder increment condition |
| [Fradin et al., arXiv:2512.18713v2, Thm. 4.2](https://arxiv.org/abs/2512.18713), p=q=2, δ=√M, combined with SGD; **ν = 1 only** | min{SGD, O(σ²/ε²+(L+√M)Δ/ε²+√MΔσ/ε³)} → N at ν=1 | None: same order. The repository's [`MixedRelativeSmoothNonconvex`](../../LongTails/Theorems/MixedRelativeSmoothNonconvex.lean) was also already log-free at ν = 1. | Exponent 1 → ν ∈ (0,1]; the fractional range is credited to the previous row | None | None at ν = 1 |

**Standard-reduction check.** The batch sizes b_j ∝ √(V_j/c_j) are Giles' classical MLMC allocation ([2008, Thm. 3.1](https://people.maths.ox.ac.uk/gilesm/files/OPRE_2008.pdf); [2015 Acta Numerica, Thm. 1](https://people.maths.ox.ac.uk/gilesm/files/acta15.pdf)). Here level j is visited c_j = 2^{J−1−j} times and has increment variance V_j ≈ M(2^jε/L)^{2ν}. The critical exponent ν = 1/2 is exactly Giles' β = γ case, where log² is unavoidable for this scheme. The old dyadic proof already shows that each iterate's error chain touches every level at most once ([moments](../../LongTails/Proofs/HolderNoiseLevelAllocationMoments.lean)). Given that, the error bound is Σ V_j/b_j and the cost is Σ c_j b_j, which is precisely the MLMC variance/cost pair. What remains is a two-sided geometric-sum estimate ([rates](../../LongTails/Proofs/HolderNoiseLevelAllocationRates.lean)). I find no new mechanism. The previous repository note predicted this step for ν > 1/2, and the companion note calls the allocation classical. Proof ancestry: SPIDER/SNVRG nested differences, normalized descent, and MLMC allocation.

**Lower-bound gap.** With ν ≠ 1/2 fixed, B₋/S = R and B₊/S = R^{1/(2ν)} (I checked this algebraically). So N now matches the repository's [lower bound](../../LongTails/Theorems/HolderNoiseMinimaxLowerBound.lean) up to ν-dependent constants. That lower bound requires LΔ ≥ 64ε² and dimension ≳ (LΔ/ε²)³σ²/ε². Previously a log² gap remained. At ν = 1/2 the log² gap persists.

**Search coverage.** On 30 Nov 2026 UTC I searched arXiv, proceedings and the web for variance reduction under Hölder or fractional mean-square noise increments, and for MLMC allocation in stochastic optimization. I read Fradin et al.'s assumptions and Thm. 4.2 from the v2 HTML; the step-size part was only summarized. I also checked [Jiang et al., arXiv:2610.13799v2](https://arxiv.org/abs/2610.13799), whose average-smoothness assumption has exponent 1 only. I found no paper with ν < 1 for this oracle. Ghadimi–Lan and Giles' theorem numbers are cited from prior repository reviews and the companion note, not re-read. The companion note agrees with the Lean statement. It claims no priority. The result was introduced in commit c73d52b5 (30 Nov 2026).

**Conclusion**

**The rate exponents are unchanged; the only gain is removing a squared logarithm from this repository's own earlier bound, using the classical MLMC sample allocation.** The strongest baseline is the identical-setup theorem `HolderNoiseMinimaxUpper`, which already gave the fractional-ν rates and the SGD cap. The relevant comparison, on its variance-reduced branch and with ν ≠ 1/2:

$$
\log^2\!\big(2+\tfrac{L\Delta}{\varepsilon^2}\big)\Big[\cdots+\tfrac{\Delta}{\varepsilon^3}B_\nu\Big]\;\longrightarrow\;\cdots+\tfrac{\Delta}{\varepsilon^3}\,\tfrac{B_\nu}{|\nu-1/2|^{2}}.
$$

The gain survives only when |ν−1/2| ≳ 1/log(2+LΔ/ε²) and the variance-reduced branch beats SGD. At ν = 1/2 nothing changes, and at ν = 1 the result only matches Fradin et al.

The comparison does prove a gain: it closes the log² gap to the companion lower bound away from ν = 1/2, which is a clean tightness statement. But the mechanism is a direct transfer of Giles' MLMC allocation to the existing dyadic estimator. The critical-case logarithm, which is the open question, is left untouched. No prior paper treats ν < 1, so priority is not in question; the substantive fractional-ν novelty belongs to the earlier theorem.

The claimable contribution is a log²-factor sharpening that makes the Hölder-noise upper bound order-tight for fixed ν ≠ 1/2 in the lower bound's high-dimensional regime.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
