# Novelty assessment: SeparatorConstantStepUpperBound

[`result`](../../LongTails/Theorems/SeparatorConstantStepUpperBound.lean) proves the following. Take data `z₁,…,zₙ ∈ ℝ^d` (labels absorbed) with exact margin `γ` and exact radius `R`, with `d ≥ 3`, `n ≥ 64` and `R² ≥ 1024γ²`. Run full-batch GD ([`gd`](../../LongTails/Setups/SeparatorConstantStep.lean)) on the mean logistic loss from `w₀ = 0`, with constant step `η = 8 log(2en)/R²`. Each oracle call returns the gradient and a separation flag, and the iterate freezes once it separates. Within `⌊3nR²/γ²⌋` calls, the output strictly separates every point (`Separates`, [setup](../../LongTails/Setups/SeparatorConstantStep.lean)).

**Complexity:** `O(nR²/γ²)` gradient calls. Here `n` is the sample count, `R = maxᵢ‖zᵢ‖` and `γ` is the max-margin value. The bound has no logarithmic or initialization term because `w₀ = 0`. Before tuning, the proof gives `T_sep ≤ 2nR²/γ² + 8n log(2en)/(ηγ²)` for every `η > 0`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Wu–Bartlett–Telgarsky–Yu, [arXiv:2402.15926](https://arxiv.org/abs/2402.15926) v2, COLT 2024: Lemma 9 (gradient-potential bound for every `η>0`, `w₀=0`), plus the substitution below | `≤ 4nR²/γ²` → `⌊3nR²/γ²⌋` | None: same order (the constant changes from 4 to 3) | None | None: both give the first separating iterate under the same gradient oracle | The Lean result adds the gates `d ≥ 3`, `n ≥ 64` and `R² ≥ 1024γ²`. |
| Batch perceptron, Novikoff (1962), restated as Tyurin [arXiv:2412.08424](https://arxiv.org/abs/2412.08424) Thm 3.3. This is the `η→∞` limit of logistic GD (Thm 3.2, under a non-degeneracy assumption). | `nR²/γ²` → `⌊3nR²/γ²⌋` | None: same order | None | None | Not the same algorithm: the perceptron needs per-sample misclassification indicators, which the gradient+flag oracle does not supply. |
| Normalized logistic GD: Tyurin, Thm 6.1; also [Zhang–Wu–Lin–Bartlett, arXiv:2504.04105](https://arxiv.org/abs/2504.04105) Thm 2.1 | `R²/γ² + 2log(2n−1)/(η̃γ²)` → `⌊3nR²/γ²⌋` | Worse by a factor of about `n` once the normalized step `η̃ ≳ log n/R²` | None | None | Normalized GD needs a different oracle: Tyurin's version needs the scalar `(1/n)Σσ(−⟨w,zᵢ⟩)`, and the adaptive step in Zhang et al. needs the loss value. It is also outside the constant-step family. |

**Substitution check.** Rescale so that `R = 1`. GD with step `η` on data `z` maps to GD with step `ηR²` on `z/R`, whose margin is `γ/R`. Suppose an iterate `w` does not separate. Then some score is `≤ 0`, so `G(w) = (1/n)Σσ(−⟨w,zᵢ⟩) ≥ 1/(2n)`. If none of the first `T` iterates separates, Lemma 9 gives

`y ≤ 2n(√2 + 2 ln y + η')`, where `η' = ηR²` and `y = η'Tγ²/R²`.

Take `η' = 8 log(2en)`, the Lean choice. The map `y ↦ y − 4n ln y` is increasing for `y > 4n`, so for `n ≥ 64` this forces `y ≤ 4nη'`, that is, `T ≤ 4nR²/γ²`.

The Lean proof runs the same Novikoff-type argument as Lemma 9: `⟨w,u⟩` grows, and the iterate stays within distance `O(log n + ηR²)/γ` of an anchor point. It adds a limiting argument to handle the exact margin. There is no new mechanism. An older route through smooth convex GD gives `O(n log²n · R²/γ²)`.

**Search coverage** (2026-12-08). I searched arXiv and the web for constant-step logistic GD and separation and perceptron bounds. I read Lemma 9 and Theorem 1 of Wu et al. and Theorems 3.2, 3.3, 5.1 and 6.1 of Tyurin in the PDFs. I did not verify Tyurin's AAAI 2025 venue (arXiv lists none) or Zhang et al. Theorem 2.1 in full.

The theorem was introduced in commit `4d021e23` on 2026-12-08. The companion note itself calls this bound folklore and cites the same two sources, so it agrees with this assessment. The claimed novelty of the pair rests on the companion lower bound, which this report does not assess.

## Conclusion

**No: this is a known bound, reproved for a theorem pair.** The strongest relevant baseline is Lemma 9 of Wu–Bartlett–Telgarsky–Yu (COLT 2024), a Novikoff-type potential bound valid for every step size. With the same step `η = 8log(2en)/R²`, a direct substitution already gives

| | First-separation steps |
|---|---|
| Wu et al. Lemma 9 + substitution | `≤ 4nR²/γ²` |
| This theorem | `≤ 3nR²/γ²` |

These hold under the same data assumptions, the same gradient oracle and the same output criterion. Tyurin's batch-perceptron bound `nR²/γ²` has the same order.

No parameter regime gains. The Lean statement is narrower, since it adds the gates `d ≥ 3`, `n ≥ 64` and `R² ≥ 1024γ²`. Normalized or loss-adaptive GD reaches `O(R²/γ² + log n/(η̃γ²))`, which is about `n` times faster, but it needs a different oracle and is not a constant-step method.

What can be claimed is a formal, log-free `O(nR²/γ²)` upper bound for tuned constant-step logistic GD. It is useful as the matching half of the companion `Ω(nR²/γ²)` lower bound, but it is not a new mathematical result.

**Verdict: ALREADY KNOWN OR STANDARD COROLLARY**
**Confidence: high**
