# Novelty assessment: high-confidence stationarity under second-moment strong growth (upper bound)

[`StrongGrowthConfidenceUpperBound.result`](../../LongTails/Theorems/StrongGrowthConfidenceUpperBound.lean) ([setup](../../LongTails/Setups/StrongGrowthConfidence.lean), [algorithm](../../LongTails/Algorithms/StrongGrowthConfidence.lean)) proves: for differentiable f on ℝᵈ (any d) with L-Lipschitz gradient, finite infimum f⋆ and f(x₀)−f⋆ ≤ Δ, and an IID, jointly measurable, unbiased gradient oracle with E‖g(x,ξ)−∇f(x)‖² ≤ B‖∇f(x)‖², a robust normalized-step method with trajectory selection and validation returns one point X with P(‖∇f(X)‖ ≤ ε) ≥ 1−δ. The setup has no `allowedAlgorithm` restriction, no function values, and all of L, B, Δ, ε, δ are known to the method.

**Proved budget** (from `budget`; valid for L,ε > 0, B ≥ 0, 0 < δ ≤ 1/16, ε² ≤ LΔ; constant 2⁸⁸; the second term is 0 at B = 0):

  N = O( (1+B)·LΔ/ε² + (√(LΔ)/ε)·log(1/δ)/log(1+1/B) ) single-sample gradient calls.

Every call is counted (training 2n²·k·b, validation 2n²·k·b, padding queries at x₀). Since (1+B)·log(1+1/B) ≥ 1, the bound is at most O((1+B)(LΔ/ε² + (√(LΔ)/ε)·log(1/δ))).

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Expected SGD under strong growth, [Vaswani–Bach–Schmidt, AISTATS 2019, Thm 3](https://proceedings.mlr.press/v89/vaswani19a.html) (statement recalled, not re-fetched), converted by Markov, O(log(1/δ)) restarts and majority-of-block-means validation. **Derived conversion, not a published theorem.** | O((1+B)(LΔ/ε²)·log(1/δ) + log²(1/δ)/log(1+1/B)) → O((1+B)LΔ/ε² + (√(LΔ)/ε)·log(1/δ)/log(1+1/B)) | Factor ≥ ½·min(log(1/δ), √(LΔ)/ε). E.g. B = 1, δ = exp(−√(LΔ)/ε): (LΔ/ε²)^{3/2} → LΔ/ε². None: same order when δ is a constant. | None (same class). | Expected squared norm at a random iterate → one certified point at confidence 1−δ; the previous output is convertible only at the cost shown. | Plain SGD → batched robust estimates, normalized steps, validation; constant 2⁸⁸. |
| Normalized SGD, [Hübler–Fatkhullin–He, AISTATS 2025, arXiv:2410.13849v3, Thm 4](https://arxiv.org/pdf/2410.13849v3) (verified from the PDF: conditional σₜ, term 12(η_max‖∇F(x₁)‖+C_T·L)·log(1/δ)/Ση). With batches ⌈64(1+B)⌉, σₜ ≤ ‖∇ₜ‖/8 is absorbed; η = cε/(L·log(1/δ)). **Derived specialization.** | O((1+B)(LΔ/ε²)·log(1/δ)) for the average gradient norm, plus the same selection/validation cost → same N as above | Same factor ≥ ½·min(log(1/δ), √(LΔ)/ε) once a single point is produced. | None; Thm 4 already allows gradient-dependent noise. | Weighted trajectory average → single returned point. | As above. |
| Per-step accurate estimates with a union bound over steps (folklore construction; **reviewer-derived, no source theorem**). | O((1+B)LΔ/ε² + (LΔ/ε²)(log(1/δ)+log(LΔ/ε²))/log(1+1/B)) → N | Confidence term LΔ/ε² → √(LΔ)/ε, and the log(LΔ/ε²) factor disappears. None when log(1/B) ≥ log(1/δ)+log(LΔ/ε²) (both O(LΔ/ε²)). | None. | None. | None beyond the constant. |
| Repository: [`SharpConfidenceStationarityUpperBound.result`](../../LongTails/Theorems/SharpConfidenceStationarityUpperBound.lean), commit 4e657446, 2026-12-12 (prior to this result, c7d221de, 2026-12-25). | Not comparable: uniform variance σ². Its bound has the analogous search term (√(LΔ)/ε)·log(1/δ)/log(1+√(LΔ)/σ). | Not comparable: neither class contains the other (strong growth allows unbounded variance; bounded variance allows noise at stationary points). Substituting the local envelope σ² ≲ B·LΔ into its (1+σ²/ε²)·LΔ/ε² term gives B(LΔ/ε²)², worse, and its global oracle hypothesis fails anyway. | Incomparable classes. | No log³ log(1/δ) selection overhead here. | — |

[Attia–Koren, ICML 2023](https://arxiv.org/html/2302.08783v2) is a special-case baseline only: its affine noise bound holds "with probability one" (checked in the introduction; formal Theorem 1 not read verbatim), so it does not cover second-moment strong growth. [arXiv:2609.30499](https://arxiv.org/pdf/2609.30499) (Assumption 8.1, Thm 8.2, seen in search excerpts only) uses a moment of order p > 2 and objective-gap bounds.

**Reductions and mechanism.** Restarts, batching, union bounds and substitution into the repository's bounded-variance theorem all lose the factors displayed above; clipping is not a black-box fix because it breaks unbiasedness. Proof ancestry: normalized steps, majority centers and selection come from the repository's `HighProbabilityStationarity` (2026-11-20) and `SharpConfidenceStationarity` theorems; the additions are an exponential-moment bound on violations weighted by the local gradient scale and a selection rule mixing the first n qualifying iterates with n random ones. My own unverified sketch suggests that counting violations without weights would cost an extra (LΔ/ε²)·log(LΔ/ε²)/log(1+1/B).

**Search coverage.** 25 December 2026 UTC: arXiv, PMLR, NeurIPS/ICML/ICLR listings and repository theorems, searching high-probability guarantees under strong growth, relative/multiplicative/affine noise and confidence lower bounds. No result with only a second-moment relative bound and logarithmic confidence was found. The companion note's formulas match the Lean statement; its baseline costs are derivations, not published bounds, and its "oral-level" language is advocacy. I did not run the build or audit the paired lower bound's proof.

## Conclusion

**Yes — the proved total complexity is better whenever high confidence is requested; at constant confidence nothing changes.**

The strongest applicable baselines are expected-accuracy SGD under strong growth, or Hübler–Fatkhullin–He's normalized SGD, each boosted to a single certified point. With T = LΔ/ε²:

| | calls |
|---|---|
| boosted baselines | (1+B)·T·log(1/δ) + log²(1/δ)/log(1+1/B) |
| per-step union bound | (1+B)·T + T·(log(1/δ)+log T)/log(1+1/B) |
| this theorem | (1+B)·T + √T·log(1/δ)/log(1+1/B) |

The confidence price becomes an additive term of order √T instead of a multiplier on T. For B = 1 and δ = exp(−√T) the count drops from T^{3/2} to T; the gain is at least ½·min(log(1/δ), √T) over the boosted baselines. It vanishes for constant δ, for B = 0, and when log(1/B) exceeds log(1/δ)+log T.

Two caveats temper this. The baselines are conversions I and the note derived, because no published theorem targets a single high-confidence point under second-moment strong growth; a missed paper could change priority. The mechanism adapts the repository's own December 2026 bounded-variance results to relative noise, and the 2⁸⁸ constant makes the statement purely asymptotic, with all parameters known.

What can be claimed is a new upper bound for a standard noise model that removes the multiplicative log(1/δ), matched in order by the companion `StrongGrowthConfidenceLowerBound` in high dimension (statement read, proof not audited here).

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED** — **Confidence: medium**
