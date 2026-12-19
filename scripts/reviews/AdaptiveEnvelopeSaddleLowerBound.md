# Novelty review: AdaptiveEnvelopeSaddleLowerBound

[`result`](../../LongTails/Theorems/AdaptiveEnvelopeSaddleLowerBound.lean) ([setup](../../LongTails/Setups/EnvelopeSaddle.lean), [matching algorithm](../../LongTails/Algorithms/AdaptiveSaddle.lean)) proves the following. The setup's shape `ℓ` satisfies `ℓ ≥ 0`, is nondecreasing, and has `ℓ(s)/s` nonincreasing. The instances are `C³` functions on `ℝᵈ` with `‖D³f(x)‖ ≤ cℓ(‖∇f(x)‖)` and `f(0) − inf f ≤ Δ`, where `c` and `Δ` are hidden. The tuned complexity must satisfy `T ≤ B`, and the gap must satisfy `Δ ∈ [2⁻ᴷε²/δ, 2ᴷε²/δ]`. On this class, every randomized algorithm that sees full `(f,∇f,∇²f)` replies fails at every budget below `1+⌊max(B/2³³⁰, ⌈log₂(K+1)⌉/16)⌋`. The algorithm is allowed to know `ℓ,η,B,K,d,ε,δ`. Failure means its probability of returning a point with `‖∇f‖ ≤ ε` and `∇²f ⪰ −δI` is below `1−η`, for any `η ≤ 1/2`.

**Bound in original parameters.** Let `L = cℓ` and let `u` solve `uL(u) = δ²`. Set `t = min(ε,u)` and `T = Δ√(L(t)/t³)`. The theorem shows that the following number of calls is necessary:

  N ≥ Ω( B + log(1+K) ),  B ≥ 2³⁴ (and Ω(1) below the cutoffs), valid when d ≥ 4B⁴ or B ≤ ⌈log₂(K+1)⌉.

For a Lipschitz Hessian (`ℓ` constant, `L₂ = cℓ`), `T = max(Δ√L₂ ε^{-3/2}, ΔL₂²δ⁻³)`. Note that `K ≈ log₂(Δ_max/Δ_min)/2`, so the second term is doubly logarithmic in the gap range. The constants are astronomical. The `B` branch is vacuous unless `B ≥ 2³³⁰`, which forces `d ≥ 2¹³²²`. The scale branch needs `K ≥ 2¹⁵`. Nothing is proved when `B > ⌈log₂(K+1)⌉` and `d < 4B⁴`. The companion [upper theorem](../../LongTails/Theorems/AdaptiveEnvelopeSaddle.lean) uses `3(2¹⁵B + 3⌈log₂(K+1)⌉)` calls, so the class cost is `Θ(B + log K)` up to roughly a `2³⁴⁵` factor.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| [Carmon–Duchi–Hinder–Sidford, Thm 2, p=2](https://arxiv.org/abs/1710.11606) (Math. Prog. 2020). *Special case:* constant `ℓ`, gradient criterion only. | Ω(Δ√L₂ ε^{-3/2}). Scaled to Δ = ε²/δ and T = B, this gives Ω(B) → Ω(B + log K) | Adds the log K term. On the overlap, the polynomial term is the same order. | Constant `ℓ` → any admissible shape. Gradient criterion → joint `(ε,δ)` criterion. | Known `L₂,Δ` → hidden `c,Δ` within the band | Also needs d ≥ 4B⁴. Constants are far worse. |
| [Arjevani et al., Thm 6 noiseless](https://arxiv.org/abs/2006.13476) (COLT 2020; zero-respecting only). [Chen et al., §6.1, Thm 4.2](https://arxiv.org/abs/2610.16832) (v2, 19 Oct 2026; full jets, randomized per intro; adds gradient/L₁ bounds). *Special case:* constant `ℓ`. | Ω(ΔL₂²δ⁻³) → Ω(B + log K) | Same polynomial order on the overlap | Curvature hardness extended from constant `ℓ` to all shapes. For ℓ(s)=s, Ω(Δc/δ) is shown at Δ = ε²/δ. | As in row 1 | Same as row 1. Chen et al. is the closest polynomial precedent for unrestricted algorithms. |
| Repo [`PointwiseHessianStationarityLowerBound.result`](../../LongTails/Theorems/PointwiseHessianStationarityLowerBound.lean) (2026-11-17). *Special case:* affine `ℓ = L₀ + L₁s`, gradient criterion. | Ω(Δ√(L₀+L₁ε)/ε^{3/2}), expected ‖∇f‖ ≤ ε → Ω(B + log K) | Adds the curvature and log K terms | Affine → general shape. Expectation criterion → probability criterion. Neither criterion implies the other. | As in row 1 | The prior result also has no gap band |
| [Jiang–Marumo–Jiang–Takeda, Thms 4.1, 5.1](https://arxiv.org/abs/2612.08428) (v1, 4 Dec 2026). *Restricted:* trust-region classes, first-order stationarity. | Multiplicative price Ω(1 + min(log κ_M, log κ_D)) → additive Ω(log log κ_D) at fixed T | Not comparable: one is a ratio for restricted methods, the other an additive cost for all methods | Restricted TR methods → all randomized algorithms | Different criterion: joint second-order | Here the additive term is only doubly logarithmic |

**Reduction check.** The `B` branch is the known Ω(T) chain lower bound. The new work is making it hold for every envelope shape: two superposed arctan/spline chains on shared hidden axes keep the relative third-derivative bound where the gradient is small. The `log K` branch is an elementary noiseless binary search over `⌊K/4⌋` disjoint geometric windows in one dimension. Its only non-routine point is the profile design that gives identical replies outside each window. Chewi–Bubeck–Salim ([Thm 2.6, v2](https://arxiv.org/abs/2209.07513); the note cites "Theorem 5") and [Carmon–Hinder](https://arxiv.org/abs/2402.10898) supply the information-theoretic template. Their scales are fixed or their oracle is stochastic, so neither yields this bound.

**Search coverage.** I searched on 2026-12-19 UTC: arXiv, COLT, and the repository's lower-bound theorems. I read the theorem statements via fetched summaries, which were not verbatim for 2612.08428, 2610.16832, and 2607.10741. Lemma-level randomization in Chen et al. and Arjevani et al. Appendix G.2 are unverified. Concurrent PR #342 was not inspected.

**Conclusion**

**The polynomial term is essentially known; the genuinely new piece is a doubly-logarithmic cost of not knowing the scale.**

The strongest baselines already prove the following for constant shape `ℓ`: Carmon et al. give Ω(Δ√L₂ε^{-3/2}) for randomized full-derivative methods, and Chen et al. (Oct 2026) give Ω(ΔL₂²δ⁻³). On the overlap this result proves

  Ω(B) (prior, constant ℓ) → Ω(B + log log(Δ_max/Δ_min)) (here, any shape).

It is matched by the companion `O(B + log K)` upper bound.

What is new: the Ω(T) hardness holds for every envelope shape under the joint second-order criterion. This partially answers Fang–Marumo–Takeda's (2607.10741, §7) question whether relative-smoothness terms are necessary, but only at the calibration `Δ = ε²/δ` and with constants requiring `B ≥ 2³³⁰`. The additive `log K` term is also new. It is proved by binary search over scales, holds even in one dimension, and dominates only when the gap range exceeds `2^{2^{Ω(B)}}`.

The comparison establishes a sharp class characterization. The literature search finds no prior result with the same statement, but the fetched sources were partly summarized and the concurrent PR #342 was not inspected. The modesty is concrete: the new term is doubly logarithmic with an elementary mechanism, and the polynomial term extends known chain constructions. What can be claimed is a `Θ(B + log K)` characterization of scale-adaptive second-order stationarity under envelope smoothness.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
