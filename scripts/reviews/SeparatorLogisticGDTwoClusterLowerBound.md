# Novelty assessment: SeparatorLogisticGDTwoClusterLowerBound

[`result`](../../LongTails/Theorems/SeparatorLogisticGDTwoClusterLowerBound.lean) proves the following. Take constant-step GD from `w₀ = 0` on the mean logistic loss, which freezes once the separation flag is set ([setup and `gd`](../../LongTails/Setups/SeparatorLogisticGD.lean); `allowedAlgorithm` admits only `gd p`). For every `η > 0`, `n ≥ 8`, `d ≥ 2` and `R²/γ² ≥ 16`, and for every `b ≤ budget`, some planar dataset with exact margin `γ` and radius `R` is not strictly separated after `b` steps. The hard instances are in [ShortPoint](../../LongTails/Proofs/SeparatorLogisticGDShortPoint.lean) and [Flow](../../LongTails/Proofs/SeparatorLogisticGDFlow.lean).

**Simplified bound.** Here `n` is the number of samples, `γ` the margin, `R` the radius, `η` the step size, and `c = R²/γ²`. For `n ≥ 8` and `c ≥ 16`, GD needs at least

  `Ω( nR/γ + [n log n /(ηγ²)]·1{ηR² ≤ (n/2)·log((n−3)/2)} )` steps.

This follows from the budget `max(⌊n√c/8⌋, ⌊3nc(log((n−3)/2) − ηR²/n)/(16ηR²)⌋)`. When `ηR² ≤ (n/2)log((n−3)/2)`, the second term is at least `(3/32)·n log((n−3)/2)/(ηγ²)`. Outside the gate `n ≥ 8, d ≥ 2, c ≥ 16`, the budget is 0.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Crawshaw–Liu, COLT 2026 (PMLR 336), [arXiv 2602.12471v2](https://arxiv.org/abs/2602.12471), Lemma 3.1 (inside Thm 3.1). Prior: v1 dated 12 Feb 2026. Same GD, same first-separation criterion. | `Ω(nR/γ)` (stated as `n/(16γ)` with `R = 1`), only for `η ≥ max(n, 32c·log(3√c))` → `Ω(nR/γ + n log n/(ηγ²))` for every `η > 0` (indicator as above) | In their step range: none, same order. For `ηR² < max(n, 32c log(3√c))`, `Ω(nR/γ)` is new. For `ηR² ≤ (n/2)log((n−3)/2)`, the larger `n log n/(ηγ²)` holds; it exceeds `nR/γ` when `ηR² ≲ √c·log n`. | Step-size range `η ≥ η₁` → all `η > 0`. `γ ≤ 1/6` → `c ≥ 16`. | None | Needs `n ≥ 8` (theirs: `n ≥ 6`). Does not reproduce their `Ω(1/γ²)` loss-transition bound, which concerns a different criterion. |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105), Thm 3.2. Prior (2025). Covers every first-order batch method, hence constant-step GD at every `η`. | `min(ln n/(8 ln 2), 1/(30γ²))` (`R = 1`, `d ≈ 1/(5γ²)`) → `Ω(nR/γ + n log n/(ηγ²))` | For GD specifically, larger by a factor of at least `n√c/min(log n, c)` (always `> 1` here) in every valid regime. Not a class-level improvement. | Hard instance: dimension `≈ c/5` → dimension 2 | None | Restricted to one algorithm (GD). Their bound covers all batch methods and is matched by adaptive-step GD at `O(1/γ²)`. |
| Tyurin, AAAI 2025, [arXiv 2412.08424](https://arxiv.org/abs/2412.08424), Thm 5.1 (read via summary, unverified verbatim). Prior. | `Ω(n)` for the batch perceptron (`η → ∞`), with `R/γ = Θ(1)` → as above | Adds the `√c` factor and covers finite `η` | `η → ∞` limit → every `η > 0` | None | None found |

**Standard-reduction check and proof ancestry.** The `nR/γ` term reuses the Crawshaw–Liu dataset `(γ,−γ)` together with `n−1` copies of `(γ,q)`. A monotone potential `D = ⟨w, e₁−e₂⟩` removes their step-size restriction. The companion note calls this a routine extension, and I agree.

The small-step term does not follow by substituting into any checked theorem. It uses an imbalanced antipodal two-cluster instance and an exact score identity, which shows that the heavy cluster's score climbs to `log n` before the lone point can be classified. Wu–Bartlett–Telgarsky–Yu, COLT 2024, Thm 3 gives only an `Ω(1/t)` *loss* lower bound for monotone GD with `n = 2`; that is a different criterion and has no `n` or `log n` factor.

The matching upper bound comes from the folklore Novikoff-type argument (Wu et al. 2024, Lemma 9; formalized as `F` in [`SeparatorLogisticGDUpperBound`](../../LongTails/Theorems/SeparatorLogisticGDUpperBound.lean)):

  `2nc + 8nc·log(2en)/(ηR²)`.

For `ηR² ≲ log n` this gives a two-sided bound of `Θ(n log n/(ηγ²))`. The upper bound was added in the same commit (63a22490, 2026-12-07), so it is not prior repository work.

**Search coverage (2026-12-07).** I checked arXiv and proceedings versions of Crawshaw–Liu (v2 PDF read directly), Zhang et al. (PDF), Wu et al. COLT 2024 (PDF), Tyurin (HTML summary), and the subsequent-to-CL but pre-commit papers Gong–Li ([2610.06675](https://arxiv.org/abs/2610.06675); no lower bounds, and silent on moderate steps) and Wen–Wen–Teng ([2610.01459](https://arxiv.org/abs/2610.01459); transition time only, `η → ∞`). I also searched for separation-time lower bounds at small steps and found none. Older implicit-bias and risk-bound papers (Soudry et al.; Ji–Telgarsky; Schliserman–Koren 2023) were checked only through abstracts and snippets.

There is one mismatch with the companion note. It cites "Lemma 3.11", but in the v2 PDF the result is Lemma 3.1.

## Conclusion

**Mostly a sharpening for one method in its slow regime: it adds a new, tight small-step lower bound for constant-step GD, but no problem-class result.**

The strongest relevant baseline is Crawshaw–Liu's `Ω(nR/γ)` separation-time lower bound, which holds only for very large steps. This theorem extends that term to every `η > 0`, which the note itself calls a routine extension. The genuinely new part is a second, small-step term:

| regime (`n ≥ 8`, `R²/γ² ≥ 16`) | prior GD separation lower bound | this result | upper bound |
|---|---|---|---|
| `ηR² ≲ log n` | `min(log n, R²/γ²)` (all batch methods) | `Ω(n log n/(ηγ²))` | `O(n log n/(ηγ²))` (folklore) |

So small-step GD provably needs `Θ(n log n/(ηγ²))` steps to find a separator in the worst case, including the `log n` factor. The comparison establishes that this bound is stronger than every checked prior GD lower bound in that regime. The literature search did not find this bound published, but absence of evidence does not settle priority.

The gain is modest for a concrete reason. It concerns a fixed method in a regime already known to be slow: large-step and adaptive-step GD separate faster. The bound confirms that a folklore upper bound is tight rather than revealing new behaviour, and it leaves the class-level complexity unchanged. What can be claimed is a tight worst-case characterization of small-step logistic GD's time to first separation, plus an all-step-size version of the known `nR/γ` bound.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
