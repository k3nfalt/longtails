# Novelty assessment: HolderSmoothNonconvexLowerBound

**What is proved.** In [the theorem](../../LongTails/Theorems/HolderSmoothNonconvexLowerBound.lean) (setup [HighDimensionalHolderSmoothNonconvex](../../LongTails/Setups/HighDimensionalHolderSmoothNonconvex.lean) over [HolderSmoothNonconvex](../../LongTails/Setups/HolderSmoothNonconvex.lean); hard instance in `LongTails/Proofs/AgingChain*.lean` and [HolderLowerBound](../../LongTails/Proofs/HolderLowerBound.lean)), the setting is any randomized algorithm with exact value and gradient queries. For every budget `b ≤ T`, there is a function with a `(H,ν)`-Hölder gradient and `f(x⁰) − inf f ≤ Δ` on which the output fails `E‖∇f(x̂)‖ ≤ ε`. The hard instance depends on the algorithm and on `b`, but not on the seed. There is no `allowedAlgorithm` restriction.

**Complexity.** Here `H` is the Hölder constant, `ν∈(0,1]` the Hölder exponent, `Δ` the initial gap, `ε` the gradient-norm accuracy and `d` the dimension.

```
T = ⌊ X / (2^{72/ν} · (1 + log(1+X))^{2(1+ν)/ν}) ⌋,   X = Δ H^{1/ν} ε^{-(1+ν)/ν},
```

The theorem's `valid` condition requires `T ≥ 1` and `d ≥ 2^70 (T+1)^8`. So the lower bound is `Ω(2^{-72/ν} X / log^{2(1+ν)/ν}(1+X))` queries in polynomial dimension. The companion GD upper bound (Yashtini 2016; repository [upper bound](../../LongTails/Theorems/HolderSmoothNonconvexUpperBound.lean)) uses `⌊2Δ(2H)^{1/ν}ε^{-(1+ν)/ν}⌋+1` queries. The remaining gap is `2^{O(1/ν)} log^{2(1+ν)/ν}(1+X)`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Carmon–Duchi–Hinder–Sidford, [arXiv:1710.11606](https://arxiv.org/abs/1710.11606) (Math. Program. 2020), Thm 2 with p=1 (randomized), transferred to `ν<1` through the bounded-gradient interpolation `‖∇h(x)−∇h(y)‖ ≤ (2G)^{1−ν}L^ν‖x−y‖^ν` (my derivation; the chain has `G ≍ √T`, Lemma 3) | `Ω(X^{2ν/(1+ν)}) = Ω(Δ^{2ν/(1+ν)} H^{2/(1+ν)} ε^{-2})` → `Ω(2^{-72/ν} X / log^{2(1+ν)/ν}(1+X))` | Accuracy exponent rises from `2` to `(1+ν)/ν` for `ν<1`. The gain factor is `X^{(1−ν)/(1+ν)} / (2^{72/ν} log^{2(1+ν)/ν}(1+X))`, so the new bound is stronger once `X^{(1−ν)/(1+ν)} ≳ 2^{72/ν}(1+log(1+X))^{2(1+ν)/ν}`. Example: at `ν=1/2` this needs `X^{1/3} ≳ 2^{144} log^6 X`, an astronomically large but nonempty regime. | None: same instance class and oracle | None | Dimension `d ≥ 2^70(T+1)^8`, versus polynomial in `T` for the chain. Constant `2^{-72/ν}` and a polylog loss. |
| Same paper, Thm 2 at `ν = 1` (direct) | `Ω(ΔHε^{-2})` → `Ω(ΔHε^{-2} / (2^{72} log^4(1+X)))` | Worse: by `2^{72} log^4(1+X)` | None | None | Larger dimension requirement |

**Reduction check and mechanism.** Rescaling the Lipschitz-gradient chain cannot reach the exponent `(1+ν)/ν`, because its gradient grows like `√T` away from the path (derivation above). Kornowski, [arXiv:2609.17780](https://arxiv.org/abs/2609.17780) (v1, 15 Sep 2026), Thm 3.1, gives `Ω(ΔL²/(δε³))` for Goldstein stationarity, but its hard instance is nonsmooth and the bound covers zero-respecting algorithms only. It therefore gives no Hölder-gradient bound. Randomized smoothing of that instance would add dimension factors, so I did not verify this route. Cutkosky–Mehta–Orabona ([arXiv:2302.03775](https://arxiv.org/abs/2302.03775)) assume stochastic oracles, which does not transfer to the exact-oracle setting. The genuinely new step is a robust zero-chain whose gradient is bounded by `O(√log N)`, whose gradient-Lipschitz constant is `O(log N)`, and whose gradient is `Ω(log^{-3/2} N)` everywhere off the chain end. It uses mode-gated soft-min, `√age` aging scales and a clamp/penalty. The random-embedding and wall argument is inherited from Carmon et al.'s randomized proof and from the repository's chain lower bounds. The convex smoothed-max lower bounds of Guzmán–Nemirovski ([arXiv:1307.5001](https://arxiv.org/abs/1307.5001)) are proof ancestry only. Cartis–Gould–Toint (SIAM J. Optim. 30, 2020, [arXiv:1811.01220](https://arxiv.org/abs/1811.01220)) prove a Hölder upper bound for regularization methods. Their sharpness theorem (§5) is for Lipschitz derivatives and a method class, not an oracle lower bound. I did not check their 2017 OMS Hölder example.

**Search coverage.** Searches on 2026-12-03 covered arXiv, the web and proceedings, including Zhou [2606.05438], Zhou–Sugiyama–Suzuki [2610.02791], Zaman–Mukherjee [2609.12785] and Wu et al. [2609.28238]. All of these cover Lipschitz higher derivatives, Hölder Hessians or stochastic upper bounds, and none gives a Hölder-gradient lower bound. Several readings relied on fetched summaries of truncated sections. COLT 2026 and older Russian-language literature were not checked. The result was introduced in commit `27e9076c` on 2026-12-03. The companion note dates its literature check "2026-12-05", which is after that commit. I did not verify its 2610.16295 citation. I did not run the build or the axiom audit.

## Conclusion

**Yes: for every fixed `ν<1`, this raises the best lower bound I could find from accuracy exponent `2` to the exponent that gradient descent attains.**

The strongest applicable baseline is the Carmon–Duchi–Hinder–Sidford chain, transferred to Hölder gradients by the standard bounded-gradient interpolation. Same class, oracle and criterion:

| | lower bound |
|---|---|
| rescaled chain | `Δ^{2ν/(1+ν)} H^{2/(1+ν)} ε^{-2}` |
| this result | `2^{-72/ν} ΔH^{1/ν}ε^{-(1+ν)/ν} / log^{2(1+ν)/ν}(1+X)` |

The gain is the polynomial factor `X^{(1−ν)/(1+ν)}`, up to the `2^{72/ν}` constant and polylog. It becomes visible only for extremely large `X`, and it requires dimension of order `T^8`. At `ν=1` the result is weaker than Carmon et al. by `log^4`. Combined with gradient descent, it determines the high-dimensional complexity up to `2^{O(1/ν)}` and polylog factors, but not uniformly as `ν→0`.

The comparison proves the gain over the standard reduction. Priority is less certain: no prior or concurrent Hölder-gradient lower bound turned up, but the search could not cover COLT 2026 or unposted work. The new bounded-gradient zero-chain is the substantive technical step. The claimable contribution is the first near-tight randomized lower bound I found for stationarity under Hölder gradients with `ν<1`.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
