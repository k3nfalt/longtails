# Novelty review: `SeparatorLogisticGDUpperBound`

[`result`](../../LongTails/Theorems/SeparatorLogisticGDUpperBound.lean) proves the following for constant-step gradient descent `gd p` ([setup](../../LongTails/Setups/SeparatorLogisticGD.lean), with `allowedAlgorithm A := A = gd p`) on the mean logistic loss, started at `w₀ = 0`, using one full gradient per step. On **every** dataset of `n` points, with exact margin `γ` and exact radius `R`, the iterate strictly separates the data (`⟨w, zᵢ⟩ > 0` for all `i`, deterministically) within `⌊min(F, P)⌋` steps if `d = 2`. In every other dimension the budget is `⌊F⌋`. This holds for every `η > 0`.

**Complexity.** Notation:
* `c = R²/γ² ≥ 1`;
* `η` is the step size;
* `n` is the number of points;
* the cost unit is one gradient (plus separation-flag) call, so the budget is the number of GD iterations.

```
d = 2:  T = O( min{ nc + nc·log(2n)/(ηR²) ,  n√c + c·log(1+c) + nc·log(nc+ηR²)/(ηR²) } )
d ≠ 2:  T = O( nc + nc·log(2n)/(ηR²) )
```

The `d ≠ 2` case (`F`) is the folklore bound, and the note says it is not new. The contribution under review is the planar term `P`, proved in [`SeparatorLogisticGDPlanar.lean`](../../LongTails/Proofs/SeparatorLogisticGDPlanar.lean). It was introduced in commit `63a22490` on 2026-12-07.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Folklore Novikoff potential for constant-step GD (Wu–Bartlett–Telgarsky–Yu, COLT 2024, [2402.15926](https://arxiv.org/abs/2402.15926)). Their transition bound τ ≤ (60/γ²)·max{η, n, …}, quoted as eq. (8) of [2610.06675](https://arxiv.org/abs/2610.06675), gives separation only once ηR² ≳ n. Lemma 9 was cited by the note and not rechecked. Any `d`, every η. | `O(nc + nc·log n/(ηR²))` → `O(n√c + c log(1+c) + nc·log(nc+ηR²)/(ηR²))` for `d = 2` | Better for `d = 2` when `ηR² ≥ √c·log(nc)` and `n ≥ √c·log(1+c)`: the bound drops from `Θ(nc)` to `O(n√c)`, a factor `√c`. More generally it gains a factor `min(√c, n/log c, ηR²/log(nc))`. No gain when `ηR² ≲ log(nc)`. | None: same class restricted to `d = 2` | None | Only `d = 2`. For `d ≥ 3` the budget is unchanged. |
| Crawshaw–Liu, COLT 2026, [2602.12471v2](https://arxiv.org/abs/2602.12471) (v1 dated 2026-02-12), Thm 2.1 / Lemma 2.9. Applies to `d = 2` and `ηR² ≥ max(n, 32c·log 256c)` only, after rescaling `z/R`, `ηR²`. Since η ≥ n, the loss bound 1/(8η) implies separation. | `2 + 4n√c + 280c·log(2c)` → `O(n√c + c log(1+c))` on their range | None: same order on their range. | Step range `ηR² ≥ max(n, 32c log 256c)` → all `η > 0`. This adds the moderate band `log(nc) ≲ ηR² < max(n, 32c log 256c)` with `O(n√c + c log c + nc log(nc)/(ηR²))`. | None. Their result is the loss-based transition time; this result is first separation only, and is weaker there. | No post-separation loss rate. The constants are larger. |
| Gong–Li, [2610.06675v1](https://arxiv.org/abs/2610.06675) (2026-10-05, preprint), Thm 2.2 with rank `r ≤ 2`, so `p = 0`. Requires `η ≥ η₀ = Õ(c + log n)`. Separation also needs `η ≳ n`. | `C = O(c² log c·(n + log² c))` → `O(n√c + c log c)` | `n c^{3/2}`-type gain in its range | Requires `η ≥ η₀` → all η | None | Gong–Li covers any rank and polylog-in-η for `d ≥ 3`, which this result does not. |
| Problem-class baseline with a stronger oracle: adaptive-step GD `η_t = η·(−ℓ⁻¹)'(L(w_t))` (Zhang–Wu–Lin–Bartlett, [2504.04105](https://arxiv.org/abs/2504.04105), Thm 2.1). Any `d`. | Averaged iterate has `L ≤ e^{−γ²η/4}` after `c` steps (for `R = 1`). With `η ≈ 4c·log(2n)` this gives separation within `O(c)` → `O(n√c + c log c + …)` | Worse: by a factor about `n/√c + log c` | Not comparable: it needs loss values, which are absent from this oracle | Their output is an averaged iterate; here it is the current iterate. | This result needs no loss oracle, but it is restricted to constant-step GD. |

**Reduction check.** No rescaling or duplication maps the moderate band onto Crawshaw–Liu's large-step range, because the dataset is fixed and the rescaling `(z/R, ηR²)` preserves `ηR²`. The new ingredients are:
* the energy cap on the perpendicular component `q² ≤ 4η²R² + K·A` (`Frame.cap`);
* the count of super-heavy steps.

These replace Crawshaw–Liu's large-η phase analysis. The planar one-sidedness argument and the Novikoff increment are proof ancestry from Crawshaw–Liu and the perceptron literature. I did not run the build or the comparator audit.

**Search coverage.** I searched on 2026-12-07 (UTC) for arXiv, COLT/PMLR, and related constant-step and adaptive logistic-GD work. Coverage of the sources:
* Crawshaw–Liu, Gong–Li and Zhang et al. were read in part. Some lemma statements, including Crawshaw–Liu Lemma 2.9 and Zhang et al. Thm 3.2, are known only from summaries.
* Wu et al.'s Lemma 9, Tyurin ([2412.08424](https://arxiv.org/abs/2412.08424)), Wen–Wen–Teng ([2610.01459](https://arxiv.org/abs/2610.01459)) and Musat–Boumal ([2610.26748](https://arxiv.org/abs/2610.26748)) were not checked line by line.

The companion note's claims agree with the Lean statement and with the sources I checked. The note correctly marks `F` as folklore.

## Conclusion

**Yes, but only for constant-step GD on planar data in a moderate step-size band: there it separates in about `n√c` steps instead of `nc`.** The strongest prior planar bound is Crawshaw–Liu's (COLT 2026). It needs `ηR² ≥ max(n, 32c log 256c)`. Below that threshold, only the folklore bound was available:

| step band (`d = 2`) | previous | this result |
|---|---|---|
| `√c·log(nc) ≤ ηR² < max(n, 32c log 256c)` | `O(nc)` | `O(n√c + c log c)` |
| `ηR² ≥ max(n, 32c log 256c)` | `O(n√c + c log c)` | same order |
| `ηR² ≲ log(nc)` | `O(nc log n/(ηR²))` | same order |

Some gain survives the shared terms whenever `c ≫ 1` and `n ≫ log c`. The full `√c` factor needs `n ≥ √c·log c`. For example, with `ηR² = √c·log(nc)` and `n ≥ c`, the bound improves by a factor `√c`. Repository two-dimensional lower bounds (`SeparatorLogisticGDTwoClusterLowerBound`) show this is tight up to logarithms when `n ≳ √c log c`. I found no earlier planar bound for this band, but the search cannot prove priority.

The gain is method-specific and narrow. It holds only in `d = 2`, and the companion chain lower bound shows it fails once `d ≳ log c`. For the underlying task of finding a separator, adaptive-step GD already needs only `O(c)` steps in any dimension, although it uses loss values that this oracle does not provide. So what can be claimed is an extension of Crawshaw–Liu's planar rate for constant-step GD to every step size, with a new perpendicular-energy argument. It does not improve the problem-class complexity.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
