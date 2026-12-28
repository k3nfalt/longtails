# Novelty assessment: CoarseValueStationarity

[`result`](../../LongTails/Theorems/CoarseValueStationarity.lean) proves that, for every differentiable `f : ℝᵈ → ℝ` with `L`-Lipschitz gradient and `f(x₀) − inf f ≤ Δ`, the deterministic [block-stack-and-vote method](../../LongTails/Algorithms/CoarseValueSearch.lean) returns a point with `‖∇f‖ ≤ ε` on every execution when at most `k` joint value–gradient replies are replaced arbitrarily and clean replies give the value within `η` and a fixed map `g` with `‖g − ∇f‖ ≤ ε/8` ([setup](../../LongTails/Setups/CoarseValueStationarity.lean)).

**Complexity.** For `L, ε > 0`, `Δ, η ≥ 0`, `k ∈ ℕ`, any `d` (`L` smoothness, `Δ` initial gap, `ε` gradient target, `k` number of corrupted calls, `η` value precision of clean replies):

  `N = O(1 + LΔ/ε² + k·(1 + √(L·min{η,Δ})/ε))` joint calls (Lean constant `100000`).

Updates use `L, ε, k, η, Δ`; there is no `allowedAlgorithm` restriction. For `η > Δ` the method ignores the scalar replies, so the bound `O(1 + LΔ/ε² + k√(LΔ)/ε)` also holds with gradients only.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| GD with step `1/L` ([Nesterov 2018, §1.2.3](https://link.springer.com/book/10.1007/978-3-319-91578-4)) with each query repeated `2k+1` times and a majority over the fixed clean vector (folklore reduction, checked in the [earlier review](CorruptedFirstOrderDescent.md)). Direct competitor on the full setup. | `O((1+k)(1 + LΔ/ε²))` → `O(1 + LΔ/ε² + k(1 + √(L min{η,Δ})/ε))` | Factor `≍ min{k+1, (LΔ/ε²)/(1+√(L min{η,Δ})/ε)}`, which is at least `min{k+1, √(LΔ)/ε}` when `LΔ ≥ ε²`. Example `k = LΔ/ε² = T`: `T²` → `T^{3/2}` at `η ≥ Δ`, `T^{5/4}` at `η = Δ/√T`. None at `k = 0`. | None: same function class | None: both certify the returned point on every history | None at `η ≥ Δ` (gradient-only on both sides). For `η < Δ` the gain beyond `k√(LΔ)/ε` uses the scalar reply. Both need known `k` and repeatable clean gradients. |
| Repository [`CorruptedFirstOrderDescent.result`](../../LongTails/Theorems/CorruptedFirstOrderDescent.lean) (commit `dc759af6`, 2026-11-19, prior). Special case only: requires `η ≤ ε²/(128L)`. | On that overlap: `⌈16LΔ/ε²⌉ + 5k + 4` → `O(1 + LΔ/ε² + k)` | None: same order; constants worse by more than `10³` | Value precision `ε²/(128L)` → any `η ≥ 0`; nested classes. Newly covered: coarse or absent values. | None | `Δ` now enters the updates (previously only the budget). |
| [Scheinberg–Xie, arXiv 2511.19411 v1](https://arxiv.org/abs/2511.19411) (24 Nov 2025, prior), corrupted zeroth-order oracle with bounded error and corruption probability | Not comparable: high-probability iteration bound under per-call corruption probabilities | Not comparable | Incomparable: probabilistic corruption with a.s. bounded value error versus `k` adaptive unbounded replacements | Not comparable | Their model needs neither known `k` nor repeatable gradients |

**Reduction check.** No standard reduction gives the bound. Rescaling the earlier theorem to `ε' = √(128Lη)` only yields an `ε'`-stationary point. Grouping `B ≍ 1 + Lη/ε²` steps into one super-step of the earlier stack and charging a block per fault gives roughly `LΔ/ε² + k(1 + L min{η,Δ}/ε²)` (my sketch, also stated in the note, not a published bound). The new ingredient is the window estimate showing that `B` fixed-length normalized steps survive `≍ √B` faults, combined with checkpoint medians over `≍ √B` repeated values. Proof ancestry: the descent lemma, normalized steps, majority/median voting, and the earlier repository stack potential. The paired repository [`CoarseValueStationarityLowerBound.result`](../../LongTails/Theorems/CoarseValueStationarityLowerBound.lean) (same commit) states failure below `1 + max{k + ⌊LΔ/(2²⁵ε²)⌋, ⌊k√(L min{η,Δ})/(128ε)⌋}` for `LΔ/ε² ≥ 2²⁶` and `d ≥ 2³²(1+⌊LΔ/(2²⁵ε²)⌋)⁴`; I read its statement, not its proof, and ran no build.

**Search coverage.** Searched 2026-12-25 (UTC): arXiv, PMLR/ICML, OpenReview and general web for corrupted, faulty or Byzantine first-order oracles, corruption budgets, searching with lies, and noisy-value line search. Closest items: [Zhang–Cutkosky, ICML 2025](https://proceedings.mlr.press/v267/zhang25o.html) (convex regret `‖u‖G(√T + k)`, bounded gradients); [Gösgens–Van Parys, arXiv 2510.03072](https://arxiv.org/abs/2510.03072) (nonsmooth convex, abstract only read); [Turan et al., arXiv 2009.13725](https://arxiv.org/abs/2009.13725) (random corruption, acute-angle condition); [Berahas–Cao–Scheinberg, SIOPT 2021](https://arxiv.org/abs/1910.04055) (bounded value noise, no faults; abstract only). None gives a stationarity bound under a fault count. Unverified: Chang et al. (OPT 2022; OpenReview blocked, so the note's "Theorem 5" is unconfirmed), Scheinberg–Xie Theorem 3 verbatim (their oracle definitions are in §1.1, not §3.2 as the note says), the note's Altenbernd et al. citation, and the fault-tolerant query-complexity literature. The result was introduced in commit `2abb6bc1` (2026-12-25); no later work exists. The note's formulas agree with the Lean statement.

## Conclusion

**Yes: the proved total complexity is polynomially better than the only applicable prior method, and it covers value precisions the earlier repository theorem excluded.**

The strongest applicable baseline on the full setup is gradient descent with `(2k+1)`-fold replication. With `T = LΔ/ε²` and `s = √(L·min{η,Δ})/ε ≤ √T`:

| | calls |
|---|---|
| GD + replication | `O((1+k)(1+T))` |
| earlier repository theorem (only `η ≲ ε²/L`) | `O(1 + T + k)` |
| this result (any `η ≥ 0`) | `O(1 + T + k(1+s))` |

The cost per fault drops from `T` to `1 + s`. With gradients alone (`η ≥ Δ`) and `k = T`, the total falls from `T²` to `T^{3/2}`; a value accurate to `Δ/√T` gives `T^{5/4}`. There is no gain at `k = 0`; for `k ≲ √T` every precision already gives order `T`, so the new `η`-dependence is invisible; and on the accurate-value overlap the order is unchanged with much worse constants.

What is established is the gain over replication and over a naive block reduction. What is uncertain is priority: the search found no competing fault-count stationarity bound, but that is not proof, and the corruption-count model with repeatable clean gradients comes from this repository a month earlier, with only silent-fault motivation. The tightness claim depends on the paired lower bound, which needs `T ≥ 2²⁶` and dimension of order `T⁴`.

The claimable contribution is a deterministic `O(LΔ/ε² + k(1 + √(L·min{η,Δ})/ε))` stationarity bound under `k` adversarial replies, including the gradient-only rate `LΔ/ε² + k√(LΔ)/ε`.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
