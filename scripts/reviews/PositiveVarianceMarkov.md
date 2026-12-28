# Novelty assessment: PositiveVarianceMarkov

[The theorem](../../LongTails/Theorems/PositiveVarianceMarkov.lean) proves that [normalized minibatch SGD with one burn-in per batch](../../LongTails/Algorithms/MarkovNonconvexBurnInBatches.lean) returns a uniformly random pre-update iterate `X` with `E‖∇f(X)‖ ≤ ε`, for every `L`-smooth nonconvex `f` with `f(x₀) − inf f ≤ Δ` and one stationary Markov stream with `sup_z TV(κᵗ(z,·),π) ≤ 2e^{−t/τ}`, whose replies have stationary mean `∇f(x)` and stationary variance at most `σ²` at each fixed point ([setup](../../LongTails/Setups/PositiveVarianceMarkov.lean), which only changes `valid` in [MarkovSmoothNonconvex](../../LongTails/Setups/MarkovSmoothNonconvex.lean)).

**Proved budget:** `⌈8LΔ/ε²⌉·(⌈τ log 16⌉ + ⌈1024τσ²/ε²⌉)` deterministic calls, discarded replies included, i.e.

  **O( τ·(1 + LΔ/ε²)·(1 + σ²/ε²) )**

for all `L, Δ, σ, ε > 0`, `τ ≥ 1` and every dimension. The algorithm must know `L, Δ, σ, τ, ε`. `σ = 0` is excluded as a parameter value only; zero-variance instances are admissible for any `σ > 0`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository: `LongTails.Theorems.MarkovNonconvexBurnInBatches.result` ([file](../../LongTails/Theorems/MarkovNonconvexBurnInBatches.lean), commit `2eef45c4`, 2026-11-26). Same algorithm, same oracle, same output, literally the same budget expression, stated for `σ ≥ 4096ε`, `LΔ ≥ 2²⁶ε²`, `d ≥ 2⁴⁰(1+τLΔσ²/ε⁴)⁴`. Extended by the reduction below. | `O(τ·max(LΔ/ε², 2²⁶)·max(σ²/ε², 2²⁴))` = `O(τ(1+LΔ/ε²)(1+σ²/ε²))` → `O(τ(1+LΔ/ε²)(1+σ²/ε²))` | None: same order. Only the universal constant improves outside the old range (up to about `2⁵⁰` when `LΔ ≲ ε²`, `σ ≲ ε`). | `valid` restrictions `σ ≥ 4096ε`, `LΔ ≥ 2²⁶ε²`, huge `d` → none. The instance class for given parameters is unchanged; the removed restrictions were not used by the earlier proof. | None | None |
| **Special case, statewise noise** `‖g(x,z)−∇f(x)‖² ≤ σ²` for every `z`: Beznosikov et al., [NeurIPS 2023 / arXiv 2305.15938](https://arxiv.org/abs/2305.15938), Lemma 1 eq. (6) (batch error `≤ C₁τσ²/n` from any initial law) + GD with step `1/L`, batch `n = ⌈2C₁τσ²/ε²⌉`, no burn-in | `O((1+LΔ/ε²)(1+τσ²/ε²))` → `O(τ(1+LΔ/ε²)(1+σ²/ε²))` | **Worse** on this overlap by `τ(1+σ²/ε²)/(1+τσ²/ε²)`: a full factor `τ` when `σ² ≤ ε²/τ`; same order when `σ ≥ ε`. | Statewise bound → stationary second moment only (already achieved by the 2026-11-26 theorem for `σ ≥ 4096ε`) | None | Weaker criterion: theirs is `E‖∇f‖² ≤ ε²`. Their Corollary 2 itself is `Õ(τ(LΔ/ε² + LΔσ²/ε⁴))` expected calls, same order up to logs. |
| **Special case, finite chains**, stationary variance: Sun–Wei, [NeurIPS 2025](https://proceedings.neurips.cc/paper_files/paper/2025/file/1cdbce34681a3aaa0154b300706743d8-Paper-Conference.pdf), Lemma 4.1(1) + minibatch GD (as reconstructed in the earlier [repository review](MarkovNonconvexBurnInBatches.md); not re-read today) | `O((1+LΔ/ε²)(1+τσ²/(√π_min ε²)))` → `O(τ(1+LΔ/ε²)(1+σ²/ε²))` | Better by `1/√π_min` when `σ ≥ ε`; worse by up to `τ` when `τσ² ≤ √π_min ε²` | Finite state space → general measurable state space | None | Needs worst-start geometric TV mixing |

**Reduction check.** The result follows from the 2026-11-26 theorem by standard steps: replace `σ` by `max(σ, 4096ε)` and `Δ` by `max(Δ, 2²⁶ε²/L)` (both assumptions are upper bounds, so the instance stays admissible), and pad with dummy coordinates (`f̃(x,y)=f(x)`, reply `(g,0)`) to meet the dimension threshold; smoothness, gap, mixing, moments and the output gradient norm are unchanged. More directly, the earlier proof's lemma `trajectory_budget` ([file](../../LongTails/Proofs/MarkovNonconvexBurnInBatchesTrajectory.lean)) already assumes only `τ ≥ 1`, `ε > 0`, the batch-size and burn-in inequalities; the new [proof module](../../LongTails/Proofs/PositiveVarianceMarkovUpper.lean) repeats the earlier `accuracy` proof with the positivity facts re-derived. No new mechanism. Proof ancestry (normalized-SGD alignment, stationary batch covariance, TV transfer of a bounded score) is inherited from that theorem.

**Search coverage.** Searched 2026-12-25 UTC; the theorem entered in commit `507c33cb` the same day. I read Beznosikov et al. A3, A4, Lemma 1, Theorem 3 and Corollary 2 (ar5iv text; appendices not read). For Podzorova, Spitsyn, Chezhegov and Beznosikov ([NeurIPS 2026 poster](https://neurips.cc/virtual/2026/poster/149977), presented 2026-12-10) I could verify only the abstract (non-convex MLMC-SGD under "bounded stochasticity", high probability); the note's formula `T + τv + τTv` for it is unverified, and no paper PDF was found. Sarkar et al. ([arXiv 2606.26316](https://arxiv.org/abs/2606.26316), PL only) and Peng ([arXiv 2607.25785](https://arxiv.org/abs/2607.25785), compact domain) were seen only through abstracts. The companion note is consistent with the Lean statement and itself says the upper theorem "reuses the existing algorithm and analysis"; its `Θ(τT(1+v))` claim relies on the paired lower bound, which is not assessed here.

**Conclusion**

**No new guarantee: this is the repository's November burn-in theorem restated on a wider parameter range.**

The strongest baseline is the repository's own `MarkovNonconvexBurnInBatches.result` (2026-11-26). It uses the same algorithm, the same oracle model and output, and the identical budget formula:

| | Range stated | Order of calls |
|---|---|---|
| 2026-11-26 theorem + monotonicity and padding | all `L,Δ,σ,ε>0`, `τ≥1`, all `d` | `τ(1+LΔ/ε²)(1+σ²/ε²)` |
| This theorem | same | `τ(1+LΔ/ε²)(1+σ²/ε²)` |

The old restrictions (`σ ≥ 4096ε`, `LΔ ≥ 2²⁶ε²`, huge dimension) came from the paired lower bound and were never used by the upper-bound proof. Removing them changes only universal constants, and the reduction is elementary.

The newly stated low-noise bound `O(τLΔ/ε²)` is also not an improvement over published work where that work applies. When the noise is bounded in every chain state, Beznosikov et al.'s batch lemma with plain minibatch gradient descent gives `O(LΔ/ε² + τLΔσ²/ε⁴)`, which is smaller by a factor up to `τ` once `σ² ≤ ε²/τ`. Whether the extra `τ` is unavoidable under stationary-only variance is a question for the companion lower bound, not something this theorem establishes.

What remains uncertain is only the content of the NeurIPS 2026 high-probability paper, which I could not read; it concerns statewise-bounded noise and cannot make this theorem more novel. What can be claimed is an explicit, cleanly stated upper half of a tight pair on all positive parameters; any novelty of the pair lies in the lower bound.

**Verdict: ALREADY KNOWN OR STANDARD COROLLARY**
**Confidence: high**
