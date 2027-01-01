# Novelty assessment: CorruptedStochasticStationarityUpperBound

The [theorem](../../LongTails/Theorems/CorruptedStochasticStationarityUpperBound.lean) proves the following. Take any differentiable `f : ℝᵈ → ℝ` with `L`-Lipschitz gradient and `f(x₀) − inf f ≤ Δ`. Each call returns one fresh unbiased stochastic gradient with variance at most `σ²`, and along every consistent transcript at most `k` replies are replaced arbitrarily by a causal adversary ([setup](../../LongTails/Setups/CorruptedStochasticStationarity.lean)). The [clipped, normalized mini-batch method](../../LongTails/Algorithms/CorruptionClippedSearch.lean) with a uniformly random output iterate then returns `X` with `E‖∇f(X)‖ ≤ ε`.

**Complexity.** For `L, ε > 0`, `Δ, σ ≥ 0`, `k ∈ ℕ` and any `d`, where `ε` is the expected-gradient-norm target:

  `N = O( (1 + LΔ/ε²)(1 + σ²/ε²) + k·( √(1 + LΔ/ε²) + σ²/ε² ) )` gradient calls.

The clipping radius, batch size and round count use all of `L, Δ, σ, ε, k`. No setup restriction on the algorithm is imposed. Below, `S = 1 + LΔ/ε²` and `v = σ²/ε²` are shorthand only.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Randomized-iterate SGD, [Ghadimi–Lan, SIAM J. Optim. 2013, Cor. 2.2](https://arxiv.org/abs/1309.5549). Special case `k = 0` only. | `O((1+LΔ/ε²)(1+σ²/ε²))` → the same at `k = 0` | None: same order on the overlap `k = 0` | No corruption → `k` arbitrary unbounded replacements. One such reply breaks the conditional-moment step of plain SGD. | None: both give an expected bound for a random iterate | Needs known `k`. Constant `2⁴²`. |
| Per-step robust aggregation: mini-batch SGD whose every batch tolerates all `k` faults (batch `≍ (k+1)(1+σ²/ε²)`). Folklore reduction, counted here by me, not a published theorem. Direct competitor. | `O((k+1)(1+LΔ/ε²)(1+σ²/ε²))` → `O((1+LΔ/ε²)(1+σ²/ε²) + k(√(1+LΔ/ε²) + σ²/ε²))` | Factor at least of order `min{k, √(1+LΔ/ε²)}` for `k ≥ 1`. Example `k = LΔ/ε² = σ²/ε² = T`: `T³` → `T²`. | None: same class | None | None found |
| [Jiang–Bai–Li, arXiv 2610.18555 v1 (13 Oct 2026, prior, preprint), Thm 4](https://arxiv.org/abs/2610.18555): clipped SGD, same causal count-`q` model. | Not comparable: convex objective gap, `O((q + log(1/δ))(LR²/ε + σ²R²/ε²))` | Not comparable: different criterion | Incomparable: convex with distance `R` → nonconvex with gap `Δ` | Theirs: last iterate, high probability. Here: random iterate, expectation only. | Theirs allows heavy tails (`p < 2`). |
| Repository [`CorruptedFirstOrderDescent.result`](../../LongTails/Theorems/CorruptedFirstOrderDescent.lean) (commit `dc759af6`, 2026-11-19, prior). Special case `σ = 0` with a stronger oracle. | `O(1 + LΔ/ε² + k)` joint value–gradient calls → `O(1 + LΔ/ε² + k√(1+LΔ/ε²))` gradient-only calls at `σ = 0` | Worse by up to `√(1+LΔ/ε²)` in the `k` term at `σ = 0`; this is forced without values by the paired lower bound | Repeatable accurate clean gradients plus values → nonrepeatable noisy gradients, no values | Deterministic pathwise output → expectation only | Weaker oracle here (an advantage), weaker output guarantee |

**Reduction check.** No standard reduction gives the bound. Per-step robust means are multiplicative in `k`. Declaring each touched batch lost on top of a `σ = 0` solver costs `(1+v)(S + k√S)`, which carries `kv√S` in place of `kv` (the note's count, rechecked here). Convex clipped-SGD analyses do not convert to nonconvex stationarity. The specific step is the path estimate: normalized moves bound every reachable gradient by `O(R + εA/R)`, so `k` faults cost `O(kR/m)` in total, and one radius `R ≍ ε(√S + v)` pays for both clipping bias and destroyed batches. Proof ancestry: clipping bias bounds and normalized SGD with biased estimates ([Cutkosky–Mehta, ICML 2020](https://arxiv.org/abs/2002.03305); [Hübler–Fatkhullin–He, arXiv 2410.13849](https://arxiv.org/abs/2410.13849)); these supply the direction inequality but no corruption accounting. The Ghadimi–Lan and Cutkosky–Mehta theorem references are cited from memory, not re-read.

**Search coverage.** Searched 2026-12-25 (UTC): arXiv, PMLR, NeurIPS and general web for corruption-budget, outlier-robust, Byzantine and contaminated stochastic optimization. Jiang–Bai–Li was read in its HTML version. [van Erven et al., COLT 2021](https://proceedings.mlr.press/v134/vanerven21a.html) (convex regret, additive `O(k)`) and [Gösgens–Van Parys, arXiv 2510.03072](https://arxiv.org/abs/2510.03072) (noiseless nonsmooth convex) were read at abstract level only. An OPT 2022 workshop paper on GD with a corruption budget (OpenReview `gNpieWW7xFR`) was inaccessible. PRs 347, 348 and 352 cited by the note are not theorems in this checkout and were not verified. The companion note matches the Lean statement but does not cite Jiang–Bai–Li or van Erven et al., which already use the count-budget model. The result was introduced in commit `68df31fc` (2026-12-25). I ran no build or axiom audit.

## Conclusion

**Yes: with `k` arbitrarily corrupted replies among noisy gradients, the proved call bound is additive in `k`, a polynomial gain over the natural robust baseline.**

The strongest applicable competitor I could construct is mini-batch SGD with a robust mean at every step, since no published stationarity guarantee for this model was found:

| | gradient calls |
|---|---|
| robust mean at every step | `O((k+1)·S·(1+v))` |
| this result | `O(S(1+v) + k(√S + v))` |

The gain is at least of order `min{k, √S}`, and it reaches `T` when `k = S = v = T`. At `k = 0` nothing improves on classical SGD. At `σ = 0` the bound is worse than the repository's `O(S + k)` value-assisted result, which uses a stronger oracle.

The corruption-count model itself is not new: it appears in robust online learning and in the October 2026 convex clipped-SGD paper of Jiang, Bai and Li. What those results do not give is gradient-norm accuracy for nonconvex objectives. The paired repository lower bound shows the order is necessary when `LΔ/ε² ≥ 2²⁶` and the dimension is very large, so tightness is not established in low dimension.

The comparison proves a gain over the reduction. The search establishes only that I found no prior theorem; the baseline is my own count, and one workshop paper was unreadable. The guarantee holds in expectation for a random iterate, needs `k`, `σ`, `L`, `Δ` in advance, and has a constant `2⁴²`. The claimable contribution is the first found nonconvex stationarity bound under a hard corruption count with stochastic noise, of order `S(1+v) + k(√S + v)`.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
