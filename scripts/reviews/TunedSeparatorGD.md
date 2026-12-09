# Novelty assessment: TunedSeparatorGD (upper bound)

[`OracleTemplate.TunedSeparatorGD.result`](../../LongTails/Theorems/TunedSeparatorGD.lean) proves the following. Full-batch logistic GD starts at 0 and uses the constant step η = 8 log(2en)/R². It freezes at the first strict separator ([algorithm](../../LongTails/Algorithms/TunedSeparatorGD.lean)). After ⌊3n(R/γ)²⌋ calls, the output strictly separates every dataset with exactly n rows, radius R and maximum margin γ ([setup](../../LongTails/Setups/TunedSeparatorGD.lean)). This holds for every realization when d ≥ 3, n ≥ 128 and R ≥ 8γ > 0.

**Complexity.** Each call returns the full mean-logistic gradient together with a bit that says whether the query point strictly separates the data. Here n is the number of examples, R = maxᵢ‖yᵢxᵢ‖ and γ is the maximum unit margin. The bound is

  T = O(nR²/γ²)   (exactly ⌊3nR²/γ²⌋; no logarithmic factors).

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Wu, Bartlett, Telgarsky, Yu, [COLT 2024, PMLR 247](https://proceedings.mlr.press/v247/wu24b.html), Thm 1 (phase-transition time), with η = 1.5n/R² | 90nR²/γ² → 3nR²/γ² | None: same order (constant 90 → 3) | None. Wu et al. need only ‖yᵢxᵢ‖ ≤ R and margin ≥ γ, in any d and for n ≥ 2, so their class is broader. | None. Both steps use only n and R, and both bounds certify first separation. | This result additionally needs d ≥ 3, n ≥ 128, R ≥ 8γ, and exact R and γ. |
| Standard small-step convex GD (η = 4/R², comparator bound f(w_T) ≤ f(u) + ‖u‖²/(2ηT); my own derivation with u = (ln(2n/ln 2)/γ)·u*, where u* is a unit max-margin direction) | O(nR² log²n/γ²) → 3nR²/γ² | Removes a log²n factor for all n ≥ 128 | None | None | Same as above |
| Crawshaw–Liu, [COLT 2026, PMLR 336](https://proceedings.mlr.press/v336/crawshaw26a.html), Thm 2.1, **d = 2 only** (does not apply, since this setup needs d ≥ 3), with η ≥ max(n, 32(R/γ)² log(256R²/γ²))/R² | O(nR/γ + (R²/γ²) log(R/γ)) → not applicable | Not comparable: the dimension ranges are disjoint (in d = 2 the planar bound is smaller) | — | — | — |
| Tyurin, [arXiv 2412.08424](https://arxiv.org/abs/2412.08424) v1 (Dec 2024), Thm 6.1, Normalized LR+GD, **stronger oracle** | O(R²/γ² + R² log n/(ηγ²)) → 3nR²/γ² | Worse by a factor of n, but the oracles differ. Normalized LR+GD scales each step by β_t, the inverse of the mean sigmoid weight, and the gradient-plus-bit oracle does not supply β_t. | None | None | This result's oracle is weaker (no sigmoid-weight or loss information). |

**How the Wu et al. bound reduces to this setup.** Rescale by z ↦ z/R, w ↦ Rw, so that η′ = ηR² and γ′ = γ/R. Wu et al. Thm 1 then gives some s ≤ τ = (60/γ′²)·max{η′, n, e, ((η′+n)/η′)·ln((η′+n)/η′)} with L(w_s) ≤ 1/η′.

- With η′ = 1.5n and n ≥ 2, τ = 90nR²/γ².
- At step s, L(w_s) ≤ 2/(3n) < ln 2/n, which forces every logistic term below ln 2. So every margin is positive.
- The frozen GD follows the same trajectory until it first separates. Hence it outputs a separator within 90nR²/γ² calls.

So the public theorem is a constant-factor sharpening of a one-line corollary of Wu et al. (2024).

**Proof ancestry.** The Lean proof is a Novikoff-style potential argument. It uses ‖w − αu‖² together with the fact that some sigmoid weight is at least 1/2 before separation. This resembles the proof of Tyurin's Thm 6.1. The proof module also establishes an all-step bound, T ≤ 2nc + 8nc·log(2en)/(ηR²) with c = R²/γ². That bound covers small steps ηR² ≪ n, where Wu et al.'s separation corollary is unavailable. However, the public theorem certifies only the tuned step.

**Later and parallel work.** Gong–Li ([arXiv 2610.06675](https://arxiv.org/abs/2610.06675) v1, 5 Oct 2026, Thm 2.2) bound the transition time by C(ln η)^p, where their stated constant is C = O(γ′⁻⁴ ln(γ′⁻²)·[n + ln²(γ′⁻²)]) with γ′ = γ/R. That stated bound therefore already carries a factor of order nR⁴/γ⁴ and does not beat O(nR²/γ²). Zhang–Wu–Lin–Bartlett's adaptive steps use loss values, and I did not check them in detail.

**Search coverage.** On 2026-12-08 I read the theorem statements in Wu et al. (COLT 2024), Tyurin (arXiv v1), Crawshaw–Liu (COLT 2026, arXiv v2) and Gong–Li (arXiv v1). I also ran a web search on first-separation and phase-transition bounds. Wen–Wen–Teng (arXiv 2610.01459) and the full Zhang et al. JMLR paper were not checked. Git history dates the theorem to commit be91f4a6 (2026-12-08); an unmerged commit from 2026-12-07 (63a22490) contains the earlier repository chain.

**Mismatch with the companion note.** The [companion note](../../LongTails/Theorems/TunedSeparatorGD.md) credits order nc to repository PR 303 and contrasts the result with the planar bound. It never mentions that Wu et al. Thm 1 already gives O(nR²/γ²) first separation in every dimension. The genuinely new content of the pair lies in the separate [lower-bound theorem](../../LongTails/Theorems/TunedSeparatorGDLowerBound.lean), which is not assessed here.

## Conclusion

**No: the upper bound is a known rate with a better constant, not a new complexity result.** The strongest baseline is Wu, Bartlett, Telgarsky and Yu (COLT 2024), Theorem 1. With step 1.5n/R², their phase-transition bound forces the mean loss below ln 2/n, and hence strict separation, for the same constant-step full-batch GD started at zero.

| | first-separation calls |
|---|---|
| Wu et al. 2024 (any d, n ≥ 2, inequality bounds on R and γ) | ≤ 90 nR²/γ² |
| This theorem (d ≥ 3, n ≥ 128, R ≥ 8γ, exact R and γ) | ≤ 3 nR²/γ² |

Both methods use the same oracle and output and need the same tuning information, n and R. The selected theorem improves only the universal constant and covers a strictly smaller class. It does beat the textbook small-step analysis by a log²n factor, but that baseline is not the strongest one. The proof's all-step-size estimate extends to steps much smaller than n/R², where Wu et al.'s corollary does not apply. That estimate is a method-specific refinement, and the public theorem does not state it.

What can be claimed is a formalized, constant-sharpened O(nR²/γ²) first-separation bound for tuned constant-step logistic GD. The meaningful novelty of the pair lies in its companion lower bound, not in this upper bound.

**Verdict: ALREADY KNOWN OR STANDARD COROLLARY**
**Confidence: high**
