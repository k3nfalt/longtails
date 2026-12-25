# Novelty assessment: CoarseValueStationarityLowerBound

[`result`](../../LongTails/Theorems/CoarseValueStationarityLowerBound.lean) proves `NonConvergence` for the [high-dimensional setup](../../LongTails/Setups/HighDimensionalCoarseValueStationarity.lean) over the [joint oracle model](../../LongTails/Setups/CoarseValueStationarity.lean): every randomized algorithm with unrestricted queries and output (no `allowedAlgorithm` restriction; hard instances in [chain](../../LongTails/Proofs/CoarseValueChain.lean) and [pulse](../../LongTails/Proofs/CoarseValuePulse.lean)) returns a point with ‖∇f‖ > ε with outer probability above 1/4 on some admissible instance, at every call count strictly below the budget.

**Necessary budget.** With L the gradient-Lipschitz constant, Δ ≥ f(x₀) − inf f, ε the gradient tolerance, k the number of arbitrarily replaced joint (value, gradient) replies, and η the absolute error of clean value reports (clean gradients are a fixed map within ε/8 of ∇f):

  N = Ω( k + LΔ/ε² + k·√(L·min{η,Δ})/ε ),

exactly `max(k + ⌊LΔ/(2²⁵ε²)⌋, ⌊k√(L min{η,Δ})/(128ε)⌋) + 1`, valid for L, ε > 0, η ≥ 0, LΔ/ε² ≥ 2²⁶ and d ≥ 2³²(1+⌊LΔ/(2²⁵ε²)⌋)⁴. The third term is nonzero only if k ≥ 1 and √(L min{η,Δ})/ε ≥ 128. The paired [upper bound](../../LongTails/Theorems/CoarseValueStationarity.lean) is ⌈10⁵(1 + LΔ/ε² + k(1+√(L min{η,Δ})/ε))⌉ in every dimension, so on the valid range all terms match up to universal constants (about 2⁴² in the LΔ/ε² term), with no logarithmic gap.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository `LongTails.Theorems.CorruptedFirstOrderLowerBound.result` ([file](../../LongTails/Theorems/CorruptedFirstOrderLowerBound.lean), commit `dc759af6`, 2026-11-19). Special case η = ε²/(128L). | Ω(k + LΔ/ε²) → Ω(k + LΔ/ε² + k√(L min{η,Δ})/ε) | Larger necessary budget when k√(L min{η,Δ})/ε ≫ k + LΔ/ε², i.e. η ≫ ε²/L and k ≫ √(LΔ)/ε·√(Δ/min{η,Δ}). At η ≥ Δ and k = LΔ/ε²: (LΔ/ε²)^{3/2} instead of LΔ/ε². None: same order when η ≲ ε²/L or k ≲ √(LΔ)/ε. | Fixed value precision ε²/(128L) → every η ≥ 0 (nested: old class is one η). The first term is the old delay-plus-chain adversary re-proved for all η. | None | Same dimension and large-gap restrictions. |
| Carmon–Duchi–Hinder–Sidford, [arXiv:1710.11606v3](https://arxiv.org/abs/1710.11606v3), Math. Program. 2020, Theorem 2. Special case k = 0. | Ω(LΔ/ε²) → same at k = 0 | None at k = 0. | Clean oracle → ≤ k replaced replies with η-coarse values (nested). | None | Worse: needs d ≳ (LΔ/ε²)⁴ instead of their smaller dimension; tiny constant. |
| Chewi–Bubeck–Salim, [ALT 2023](https://proceedings.mlr.press/v201/chewi23a.html), Theorem 2. Special case k = 0, d = 1, exact gradients only, success probability 1/2. | Ω(√(LΔ)/ε) → Ω(LΔ/ε² + k√(LΔ)/ε) for η ≥ Δ in high dimension | Not comparable as stated: their bound is per clean search; the new term multiplies a search cost at gap min{η,Δ} by the fault count k. | No faults → k faults; no values → η-coarse values. Their Theorem 5 (Ω(log(1/ε)) with exact values) shows exact values break the search bound, so the η-dependence is not in their paper. | None | Their bound holds in d = 1; the selected theorem is only stated for huge d, although its pulse instance is one-dimensional. |

**Reduction check.** The first term is the earlier repository bound (itself k uninformative replies plus Carmon et al.). The new term has a short derivation that I checked by hand: take the Chewi–Bubeck–Salim hidden-window family (constant slope ≥ 2ε outside one of M windows, periodic so the range is bounded) rescaled to gap D = min{η,Δ}, which gives M ≍ √(LD)/ε windows and |f| ≤ η, so the value 0 is always a clean report; let the oracle answer the common pair on the first k visits to the hidden window; then a reference transcript with N calls can visit more than k times at most N/(k+1) windows, so N < M(k+1)/4 leaves at least half the windows undetected for every seed. This is the pigeonhole in [`CoarseValueMask`](../../LongTails/Proofs/CoarseValueMask.lean). The scale M ≍ √(LD)/ε rather than LD/ε² is forced by boundedness below, and the matching upper bound confirms it. Proof ancestry: Carmon et al.'s chain, Chewi et al.'s §2.1 windows, and the repository's [`StationarityPulse`](../../LongTails/Proofs/StationarityPulse.lean) (2026-12-12).

**Search coverage.** 2026-12-25 (UTC): web and arXiv searches for lower bounds with a count budget of adversarial oracle replies, inexact values with exact gradients, and Rényi–Ulam-style optimization. I read Chewi et al. Theorems 2–6 and §2.1 (about the first half of the ar5iv text verbatim). Carmon et al. Theorem 2 was not re-fetched today; I rely on the repository's 2026-11-19 verification. Seen only at abstract level, with different models: [Singer–Vondrák, NeurIPS 2015](https://proceedings.neurips.cc/paper_files/paper/2015/file/393c55aea738548df743a186d15f3bef-Paper.pdf) (erroneous value oracles, convex), [arXiv:2510.03072](https://arxiv.org/abs/2510.03072) (convex nonsmooth, total error budget), [arXiv:2606.19553](https://arxiv.org/abs/2606.19553) (biased derivatives). I found no prior bound for this fault-count model, which originates in this repository. The [companion note](../../LongTails/Theorems/CoarseValueStationarityLowerBound.md) agrees with the Lean statement and correctly attributes the chain term. Its phrase "minimax ... up to universal factors" holds only on the large-gap, high-dimension range. No build or axiom audit was run. The theorem was introduced in commit `2abb6bc1` (2026-12-25), and no later work exists.

## Conclusion

**It adds one genuinely new necessary term, k√(L min{η,Δ})/ε, but that term comes from a short combination of known constructions inside a model defined by this repository.**

The strongest earlier lower bound for the same fault model is the repository's own `CorruptedFirstOrderLowerBound`, which is the classical Carmon et al. bound plus k wasted replies:

| | necessary calls |
|---|---|
| before (η = ε²/(128L) only) | k + LΔ/ε² |
| now (every η ≥ 0) | k + LΔ/ε² + k√(L min{η,Δ})/ε |

The gain is real whenever values are coarser than one descent step and faults are numerous. For example with gradient-only information (η ≥ Δ) and k = LΔ/ε² faults, the necessary budget rises from order LΔ/ε² to order (LΔ/ε²)^{3/2}. When η ≲ ε²/L or k ≲ √(LΔ)/ε nothing changes.

What is established: the bound is proved for all randomized algorithms, it covers every term of the paired upper bound, and I found no earlier statement of it. What limits it: the new term follows in a few lines from Chewi–Bubeck–Salim's hidden-window family, rescaled so that the coarse values reveal nothing, plus a counting argument over the k faults. The setting needs LΔ/ε² ≥ 2²⁶ and dimension of order (LΔ/ε²)⁴. The fault-count oracle has no external literature to be measured against, so "tight" means tight for the repository's own model. The harder and more valuable half of the pair is the upper bound, which is not assessed here.

The claim that can be made is a complete matching converse showing that each fault costs order 1 + √(L min{η,Δ})/ε calls; it is not a new lower-bound technique.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
