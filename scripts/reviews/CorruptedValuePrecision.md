# Novelty assessment: CorruptedValuePrecision

The [theorem](../../LongTails/Theorems/CorruptedValuePrecision.lean) proves that for every differentiable `f : ℝᵈ → ℝ` with `L`-Lipschitz gradient and `f(x₀) − inf f ≤ Δ`, the deterministic [probe–block–stack method](../../LongTails/Algorithms/PrecisionRecovery.lean) returns one point with `‖∇f‖ ≤ ε` on every execution, when clean replies give the value within `η` and a fixed vector map within `ε/8` of the gradient, and at most `k` joint replies are arbitrary ([setup](../../LongTails/Setups/CorruptedValuePrecision.lean)).

**Complexity.** For `L, ε > 0`, `Δ, η ≥ 0`, `k ∈ ℕ`, any `d` (`L` smoothness, `Δ` initial gap, `ε` gradient-norm target, `η` clean value error, `k` number of corrupted calls), from the budget `⌈2²¹(1 + LΔ/ε² + k(1 + √(L·min{η,Δ})/ε))⌉`:

  `N = O(1 + LΔ/ε² + k·(1 + √(L·min{η,Δ})/ε))` joint value–gradient calls.

The updates use `L, ε, k, η` and also `Δ` (through `min{η,Δ}` and the choice of the value-free branch when `η > Δ`). No `allowedAlgorithm` restriction is used; none is needed. Boundary cases: `k = 0` gives the usual `O(1 + LΔ/ε²)`; `η ≤ ε²/L` gives `O(1 + LΔ/ε² + k)`; `η ≥ Δ` gives `O(1 + LΔ/ε² + k√(LΔ)/ε)`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| GD with step `1/L` ([Nesterov 2018, §1.2.3](https://link.springer.com/book/10.1007/978-3-319-91578-4)) with each gradient query repeated `2k+1` times and majority-voted. Folklore reduction; valid for every `η` because it ignores values. Direct competitor on the full setup. | `O((k+1)(1 + LΔ/ε²))` → `O(1 + LΔ/ε² + k(1 + √(L·min{η,Δ})/ε))` | Since `√(L·min{η,Δ})/ε ≤ √(LΔ)/ε`, the gain is at least a factor `≍ min{k+1, √(LΔ)/ε}` when `LΔ/ε² ≥ 1`, and `≍ min{k+1, LΔ/ε²}` when `η ≤ ε²/L`. None at `k = 0`. | None: same class | None: both certify a single returned point on every history | Replication needs no values and does not use `Δ` or `η` in updates. Both need known `k` and repeatable clean vectors. |
| Repository: `LongTails.Theorems.CorruptedFirstOrderDescent.result`, [file](../../LongTails/Theorems/CorruptedFirstOrderDescent.lean), commit `dc759af6` (2026-11-19, prior). **Special case only:** clean value error `≤ ε²/(128L)`. | On that special case: `O(1 + LΔ/ε² + k)` → `O(1 + LΔ/ε² + k)` | None: same order on the overlap. Outside it the earlier theorem gives no bound at accuracy `ε` (rerun at a coarser target it only certifies `‖∇f‖ ≲ √(Lη)`). | Value tolerance `ε²/(128L)` → any `η ≥ 0`; nested classes. New instances: losses logged more coarsely than one gradient step can resolve. | None | New updates use `Δ`; constant `2²¹` vs `16`. Cost rises to `k√(L·min{η,Δ})/ε` as values coarsen. |
| [Cao–Berahas–Scheinberg, arXiv 2205.03667 v3 (1 Jul 2023)](https://arxiv.org/abs/2205.03667), Oracle 0.1 / Remark 2.4 (bounded adversarial value noise `ε_f`), Thm 4.11; similarly [Berahas–Cao–Scheinberg, arXiv 1910.04055 v2](https://arxiv.org/abs/1910.04055). **Applies only at `k = 0`-type reliability and `ε ≳ √(Lη)`.** | Not comparable: `O(LΔ/ε²)`-type iteration bounds, only above an accuracy floor of order `√(L ε_f)`, for a best iterate with high probability | Not comparable | Incomparable: their gradients may be unreliable with a per-query probability but errors are bounded; here `k` replies are arbitrary and unbounded, clean vectors are repeatable, and accuracy below `√(Lη)` is certified. | Theirs: min over iterates; here: one returned point | Their methods need no `k` and no repeatability. |

The probabilistic-corruption model of [Scheinberg–Xie, arXiv 2511.19411 v1](https://arxiv.org/abs/2511.19411) (each value corrupted with probability `δ₀`, error bounded by `ε_f + ε_c` a.s.) is likewise incomparable and is not tabulated.

**Reduction check.** Three routine routes were tried and none gives the bound: replication is multiplicative in `k`; the earlier threshold method cannot run when `η > ε²/(128L)` because repetition cannot shrink a persistent value error; treating `≍ Lη/ε²` steps as one verifiable "macro-step" of the earlier method gives roughly `LΔ/ε² + k·Lη/ε²` (my heuristic count, not a published bound), a factor `√(Lη)/ε` worse in the `k` term. The `η > Δ` branch (shrunken normalized steps, `O(LΔ/ε² + k√(LΔ)/ε)`) is a comparatively simple gradient-only argument; the substantive mechanism is the `η ≤ Δ` branch: medians of `≍ √(Lη)/ε` value probes, blocks of that many normalized steps whose loss per fault is bounded relative to the local gradient scale, and a stack potential that charges each discarded block to a fault. Proof ancestry: the descent lemma, majority voting, and the stack-and-vote scheme of `CorruptedFirstOrderDescent`.

**Lower bound and motivation.** The paired `LongTails.Theorems.CorruptedValuePrecisionLowerBound.result` ([file](../../LongTails/Theorems/CorruptedValuePrecisionLowerBound.lean), same commit) proves `Ω(k + LΔ/ε² + k√(L·min{η,Δ})/ε)` for randomized methods, but only for `LΔ/ε² ≥ 2²⁶` and `d ≥ 2³²(1+⌊LΔ/(2²⁵ε²)⌋)⁴`. The oracle model (a worst-case count of arbitrary replies, exactly repeatable clean vectors, persistent adversarial value error) originates in this repository; its motivation is silent-fault and coarse-logging scenarios, not an established benchmark model.

**Search coverage.** Searched 2026-12-25 (arXiv, PMLR, general web): corrupted/Byzantine/faulty first-order oracles, noisy line-search and trust-region methods, robust online optimization, recent zeroth-order lower bounds. Read verbatim: oracle definitions of Cao–Berahas–Scheinberg, Berahas–Cao–Scheinberg, Scheinberg–Xie, and [Sangsiri–Tao, arXiv 2605.03313](https://arxiv.org/abs/2605.03313) (bounded-norm perturbations, convex; not this model). Not verified verbatim: Thm 4.11 of 2205.03667, the nonconvex theorem of 1910.04055, and Thm 5.1 of [Zhang–Cutkosky, ICML 2025](https://proceedings.mlr.press/v267/zhang25o.html) (online convex regret). The searching-with-lies literature was not examined. The result was introduced in commit `26a82f13` (2026-12-25). The [companion note](../../LongTails/Theorems/CorruptedValuePrecision.md) agrees with the Lean statement; its Scheinberg–Xie citation ("Theorem 2") appears to point to the stochastic-oracle theorem rather than the corrupted-oracle one. No build or axiom audit was run for this review.

## Conclusion

**Yes: when some calls are corrupted, the proved total complexity beats the only applicable prior method, and it extends the repository's earlier result to coarse function values.**

The strongest prior guarantee covering the whole setup is gradient descent with every query repeated `2k+1` times; the earlier repository theorem is better but needs values accurate to `ε²/(128L)`. With `T = LΔ/ε²`:

| | calls |
|---|---|
| GD + replication (any `η`) | `O((k+1)(1+T))` |
| earlier repository bound (`η ≤ ε²/(128L)` only) | `O(1 + T + k)` |
| this result (any `η`) | `O(1 + T + k(1 + √(L·min{η,Δ})/ε))` |

For `k = T` and `η = Δ/√T` this is `T^{5/4}` against `T²` for replication; the theorem's own value-free branch would give `T^{3/2}`. The gain disappears at `k = 0`, and whenever `T` dominates `k√T` the old and new bounds are both `O(T)`. On the earlier theorem's own regime nothing improves.

The paired lower bound shows every term is necessary in high dimension with `T ≥ 2²⁶`, so coarse values are provably worth a factor up to `√(Δ/η)` in the corruption term. What remains uncertain is priority and relevance: the search found no competing bound, but the model was defined in this repository, relies on exactly repeatable clean gradients and known `k, η, Δ`, and the fault-tolerant search literature was not checked.

The claimable contribution is a tight-order `Θ(LΔ/ε² + k(1 + √(L·min{η,Δ})/ε))` characterization, in high dimension, of how value precision trades against adversarially corrupted calls, with the upper bound valid in every dimension.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
