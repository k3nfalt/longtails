# Novelty assessment: ValuePrecisionUpperBound

The [theorem](../../LongTails/Theorems/ValuePrecisionUpperBound.lean) proves the following. Take any differentiable `f : ℝᵈ → ℝ` with `L`-Lipschitz gradient and `f(x₀) − inf f ≤ Δ`. A clean joint reply gives a value within `η` of `f(x)` and `g(x)`, where `g` is a fixed map with `‖g − ∇f‖ ≤ ε/8`. Along every reachable history an adaptive adversary may replace at most `k` replies arbitrarily. The deterministic [block-and-rollback method](../../LongTails/Algorithms/PrecisionDescent.lean) then returns a point with `‖∇f‖ ≤ ε` on every seed and fault pattern ([setup](../../LongTails/Setups/ValuePrecisionStationarity.lean)).

**Complexity.** `L` is the smoothness constant, `Δ` the initial gap, `ε` the gradient-norm target, `η` the clean value error and `k` the number of corrupted calls:

  `N = O(1 + LΔ/ε² + k·(1 + √(L·min{η, Δ})/ε))` joint value–gradient calls.

The public statement requires `L, ε > 0`, `η ≥ 0`, `LΔ ≥ 2²⁶ε²` and `d ≥ 2³²(1 + ⌊LΔ/(2²⁵ε²)⌋)⁴`. The proof (`execution_accuracy` in `Proofs/PrecisionExecution.lean`) uses only `L, ε > 0` and `η ≥ 0`; the other two restrictions are inherited from the lower-bound setup. Updates and stopping use `L, Δ, ε, η, k`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository: `LongTails.Theorems.CorruptedFirstOrderDescent.result`, [file](../../LongTails/Theorems/CorruptedFirstOrderDescent.lean), commit `dc759af6`, 2026-11-19 (prior). **Special case only: `η ≤ ε²/(128L)`.** | `O(1 + LΔ/ε² + k)` → `O(1 + LΔ/ε² + k(1 + √(Lη)/ε))`, which is `O(1 + LΔ/ε² + k)` on the overlap | None: same order on the overlap; the constant is larger (16384 against 16) | Clean value error `≤ ε²/(128L)` → any `η ≥ 0`. Instances whose loss reports are coarser than one descent step become covered; the classes are nested. | None: both return a point certified for every history | The public statement adds `LΔ ≥ 2²⁶ε²` and the dimension threshold, which the earlier theorem does not need. `Δ` and `η` now enter the updates. |
| GD with step `1/L` ([Nesterov, *Lectures on Convex Optimization*, 2018, §1.2.3](https://link.springer.com/book/10.1007/978-3-319-91578-4)), each query repeated `2k+1` times with a majority vote on the fixed clean vector. Folklore reduction, checked here; direct competitor for every `η`. | `O((k+1)(1 + LΔ/ε²))` → `O(1 + LΔ/ε² + k(1 + √(L·min{η,Δ})/ε))` | Factor at least `min{k+1, √(LΔ)/ε}/3` for all `k ≥ 1` and `LΔ ≥ ε²`, because `√(L·min{η,Δ})/ε ≤ √(LΔ)/ε`. Example `k = LΔ/ε² = T`, `η = Δ/√T`: `T²` → `T^{5/4}`. None at `k = 0`. | None: same class | None | Uses the scalar reply for `η < Δ` and needs known `Δ`, `η`; replication uses neither. For `η ≥ Δ` the scalars play no role in accept/return decisions. |
| [Scheinberg–Xie, arXiv 2511.19411 v1, 24 Nov 2025 (prior)](https://arxiv.org/abs/2511.19411v1), Theorems 3 and 6: line search with a corrupted zeroth-order oracle | Not comparable: high-probability hitting time `O(ε⁻²)` with an accuracy floor of order `√(L(ε_f + δ₀ε_c))` (my reading of their Inequality 2) | Not comparable | Incomparable classes: their corruption occurs with a per-query probability and the value error is bounded a.s.; here a hard count `k` of unbounded adversarial replacements | Theirs is a first-hitting iterate, not a returned certified point | They need no known `k`, `L` or repeatable gradients |

**Reduction check.** Running the earlier repository method at the coarser target `ε' = √(128Lη)` yields only an `ε'`-stationary point with no reduced gap, so it does not compose into the new bound; replication gives the multiplicative bound above. A single global restart block yields the `η ≥ Δ` endpoint `T + k√T` (anticipated as a heuristic count in the [earlier review](CorruptedFirstOrderDescent.md)), but I found no standard route to the intermediate `k√(Lη)/ε` term: the new ingredients are the window inequality in `Proofs/PrecisionBlocks.lean` (a block of `Θ(m²)` normalized moves tolerates `m = Θ(1 + √(Lη)/ε)` faults even at a large incoming gradient) and depth-indexed absolute value thresholds. Proof ancestry: the descent lemma, normalized steps, median/majority voting, and the stack potential of the earlier repository theorem.

**Search coverage.** Searched 2026-12-25 (arXiv, PMLR, NeurIPS, general web): corruption-budget first-order methods, Byzantine/normalized GD, faulty-oracle query complexity, noisy line search. [Gösgens–Van Parys, arXiv 2510.03072 v1](https://arxiv.org/abs/2510.03072) bound `Σ‖eₖ‖² ≤ γ²` for nonsmooth convex objectives, which is incomparable. Chang et al., "Gradient Descent: Robustness to Adversarial Corruption" (OPT 2022) was read in abstract only (PL functions); Berahas–Cao–Scheinberg and the searching-with-lies literature were not re-read. The result was introduced in commit `2dc8734c` (2026-12-25); no later work exists. The companion note agrees with the Lean budget, with two caveats: its `Θ` claim relies on the paired [lower bound](../../LongTails/Theorems/ValuePrecisionLowerBound.lean) and holds only in the high-dimensional regime, and its "gradient-only" endpoint is formally the joint oracle at `η ≥ Δ`, not a separate oracle model. I ran no build or axiom audit.

## Conclusion

**Yes: it covers coarse loss reports that the earlier result could not, at a proved cost polynomially below replication.**

Two baselines matter. The earlier repository theorem already gives `O(T + k)` with `T = LΔ/ε²`, but only when clean values are accurate to `ε²/(128L)`. For coarser values the only applicable method I could identify is gradient descent with every query repeated `2k+1` times.

| | calls |
|---|---|
| GD + replication, any `η` | `O((k+1)(1+T))` |
| earlier theorem, `η ≤ ε²/(128L)` only | `O(1 + T + k)` |
| this result, any `η ≥ 0` | `O(1 + T + k(1 + √(L·min{η,Δ})/ε))` |

Against replication the gain is at least a factor of order `min{k+1, √T}` and never a loss in order; for instance `k = T`, `η = Δ/√T` goes from `T²` to `T^{5/4}`. Against the earlier theorem nothing improves where both apply. The paired lower bound from the same commit, `max{k + T/2²⁵, k√(L·min{η,Δ})/(128ε)}`, shows the new fault term is unavoidable up to constants in high dimension.

Two limits remain. The model inherits a known hard fault budget and repeatable clean gradients, and a loss report coarser than one descent step alongside `ε/8`-accurate gradients is motivated only by a rounding example. The comparison proves the gain over replication; the literature search found no competing guarantee but does not establish priority, and Chang et al. and the fault-tolerant search literature are unchecked.

The claimable contribution is a deterministic `O(LΔ/ε² + k(1 + √(L·min{η,Δ})/ε))` bound that interpolates between the precise-value and value-free cases under `k` adversarial reply corruptions, tight in high dimension.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
