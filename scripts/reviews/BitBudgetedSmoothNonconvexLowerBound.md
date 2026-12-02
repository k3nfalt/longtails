# Novelty assessment: BitBudgetedSmoothNonconvexLowerBound

[`result`](../../LongTails/Theorems/BitBudgetedSmoothNonconvexLowerBound.lean) is a `NonConvergence` statement on [HighDimensionalBitBudgetedSmoothNonconvex](../../LongTails/Setups/HighDimensionalBitBudgetedSmoothNonconvex.lean), which restricts [BitBudgetedSmoothNonconvex](../../LongTails/Setups/BitBudgetedSmoothNonconvex.lean). It says that every randomized algorithm fails to reach `∫‖∇f(x̂)‖ ≤ ε` on some L-smooth f with gap Δ when it has at most `⌊(1+d/B)LΔ/(2⁷²ε²)⌋` queries. The algorithm is unrestricted. The instance depends on the algorithm and the budget but not on the seed. The hard instance is built in [BitBudgetInstance](../../LongTails/Proofs/BitBudgetInstance.lean) and [BitBudgetLowerBound](../../LongTails/Proofs/BitBudgetLowerBound.lean). Each query consists of a point x and an arbitrary adaptive encoder e. The reply is `e(f(x),∇f(x)) ∈ {0,…,2^B−1}`.

**Proved necessary budget:**

  N = Ω( (1 + d/B) · LΔ/ε² ),

where d is the dimension, B the number of bits per reply, L the gradient-Lipschitz constant, Δ = f(x⁰) − inf f and ε the target expected gradient norm. Gradients are exact. The bound is stated only when both of the following hold:

- 2⁷²ε² ≤ LΔ;
- d ≥ 1024⌊LΔ/(2⁶⁵ε²)⌋(⌊log₂d⌋+2), that is, d ≳ (LΔ/ε²)·log d.

The regime is nonempty (`regime_nonempty`). The companion [upper bound](../../LongTails/Theorems/BitBudgetedSmoothNonconvexUpperBound.lean) uses quantized gradient descent (GD) with `⌈5d/B⌉⌈6LΔ/ε²⌉` queries, valid for all parameters and with a deterministic accuracy guarantee. In the regime above the two bounds therefore agree up to a universal constant (≤ 31·2⁷³).

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Carmon–Duchi–Hinder–Sidford, [arXiv:1710.11606](https://arxiv.org/abs/1710.11606) (Math. Prog. 2020), randomized lower bound. Its oracle returns the full (f, ∇f), so the bound transfers to B-bit replies, which are weaker. | Ω(LΔ/ε²) → Ω((1+d/B)LΔ/ε²) | Larger by a factor of order 1+d/B. Example: B=1 gives a factor of d. | None (same function class) | None | Needs d ≳ (LΔ/ε²)·log d. With B ≥ d there is no gain. |
| Information counting on quadratics, e.g. Kim, [arXiv:2606.00703](https://arxiv.org/abs/2606.00703) v1 (May 2026), Thm 1. Its proof does not use σ, so it should also give the σ=0 case (not stated in the paper). Combined with the row above. | Ω(LΔ/ε² + d/B) → Ω((1+d/B)LΔ/ε²) | A sum becomes a product. The gain factor is of order min(d/B, LΔ/ε²) when B ≤ d. Example: B=1 and d ≈ T log T with T = LΔ/ε² gives Ω(T log T) → Ω(T² log T). | Kim's class is strongly convex quadratics with Gaussian noise (see the last column); both classes reach the smooth class only by rescaling | None | Same dimension restriction. Kim's product-form Thm 3, Ω(σ²d²/(ε²B)), is statistical and vanishes at σ=0. |
| Huang–Chen–Yin–Yuan, [arXiv:2206.03665](https://arxiv.org/abs/2206.03665) v2 (NeurIPS 2022), Thm 1 | (1+ω)LΔ/ε² rounds against a compressor chosen by the adversary → Ω((1+d/B)LΔ/ε²) against any encoder the algorithm chooses | Not comparable: different oracle and cost units (rounds with an ω-compressor, not bits) | Covers biased, adaptive encoders that depend on the history and are chosen by the algorithm; Huang et al.'s bound covers only zero-respecting algorithms facing a worst-case unbiased compressor | None | Single node and exact gradients, whereas Huang et al. allow n ≥ 2 workers with noise σ |

**Reduction check.** Combining the full-information bound with the information bound gives only the sum. The note's heuristic says Carmon-type chains cost only about d/T bits per stage. A memory- or communication-to-query transfer, as in Basu et al.'s Thm 7, exists only for convex problems, and I did not find a nonconvex analogue. The product therefore does not follow from a standard reduction. The new mechanism is a hidden workspace well with a random centre (Ω(d) bits per stage), combined with a fibre-counting bound over 2^{Bn} possible reply sequences.

**Proof ancestry.** Xia–Yuan, [arXiv:2610.19652](https://arxiv.org/abs/2610.19652) v2 (Nov 2026), §5.2, supplies the moving-centre well, the gating, and the fixed per-stage accounting. Their per-stage cost comes from linear measurements of scalar function values. Here one gradient reveals a whole direction, so the per-stage cost must come from the bit bottleneck, which their argument does not provide. The note cites their bound as "Theorem 2.3, Ω(d·min{ΔH,L₀²}/ε²)". The main theorem I could verify is Thm 2.1, Ω(dL₀²·min{ΔH,L₀²}/ε⁴), so the note's citation should be checked. Basu–Jiang–Kerger–Molinaro, [arXiv:2308.11153](https://arxiv.org/abs/2308.11153), Defs. 4–5, supply the oracle model. For convex problems with this oracle, d² is only conjectured (their Conj. 2), and Basu–Kerger–Molinaro, [arXiv:2511.02082](https://arxiv.org/abs/2511.02082), prove it only for restricted query families.

**Search coverage.** I searched arXiv and the web on 2026-12-02 for bit-limited, quantized, binary-oracle and compressed-communication lower bounds for nonconvex stationarity. The search covered Mayekar–Tyagi ([arXiv:2001.09032](https://arxiv.org/abs/2001.09032)), which is stochastic and convex, as well as the papers above. I found no prior product bound for exact gradients. Forward citations of the 2023–2026 papers could not be enumerated. The result entered this repository on 2026-12-02 (commit 31c54746).

**Conclusion**

**Yes: under this oracle, the proved necessary query count is a product rather than a sum, and it matches the upper bound.** In this model each query returns only B bits about the exact (f, ∇f), through an encoder the algorithm chooses. The best lower bound I could assemble from prior work combines Carmon et al.'s full-information bound with a simple information-counting bound:

| | necessary queries |
|---|---|
| prior (combined) | Ω(LΔ/ε² + d/B) |
| this result | Ω((1 + d/B)·LΔ/ε²) |

The improvement holds when B ≤ d and d ≳ (LΔ/ε²)·log d. Example: for 1-bit replies it is a factor of about min(d, LΔ/ε²). With B ≥ d, or in lower dimension, nothing new is claimed.

The product is not obtained by composing known theorems. It needs a construction in which each of the roughly LΔ/ε² stages costs Ω(d) bits even against an adaptive encoder that sees the full gradient. Product-form bounds for compressed nonconvex optimization (Huang et al. 2022) assume a compressor chosen by the adversary, and Kim's bound vanishes without noise. The comparison therefore establishes the gain. Priority rests on a search of very recent literature, which is less certain. The constants are far apart (2⁻⁷² against 30).

What can be claimed: a tight Θ((1+d/B)LΔ/ε²) characterization, in high dimension, of smooth nonconvex stationarity under a general B-bit exact first-order oracle. The tightness comes from the lower bound; the matching quantized-GD upper bound is routine.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
