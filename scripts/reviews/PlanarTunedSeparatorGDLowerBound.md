# Novelty review: PlanarTunedSeparatorGDLowerBound

[`OracleTemplate.PlanarTunedSeparatorGDLowerBound.result`](../../LongTails/Theorems/PlanarTunedSeparatorGDLowerBound.lean) is stated for planar separable data (`d = 2`, `n ≥ 128`, `R ≥ 8γ`, exact radius `R`, exact margin `γ`) and for **every** constant step `η > 0` chosen from `(n,d,γ,R)`. For each such step, zero-initialized full-batch logistic GD that freezes on a separation bit ([setup](../../LongTails/Setups/PlanarTunedSeparatorGD.lean), [GD family](../../LongTails/Setups/TunedSeparatorGD.lean)) fails on some dataset to output a strict separator within any budget `b ≤ ⌊max(nR/(8γ), R²/(1024γ²))⌋`. The upper-bound companion uses the [algorithm](../../LongTails/Algorithms/PlanarTunedSeparatorGD.lean) `η = n/γ²`.

**Necessary full-gradient calls.** Here `n` is the number of rows, `R` the maximum row norm and `γ` the margin:

  Ω( nR/γ + R²/γ² ),  for d = 2, n ≥ 128, R/γ ≥ 8.

The hard instance may depend on `η` and `b` but not on a seed, since the oracle is deterministic. The `allowedAlgorithm` restriction enforces exactly the constant-step GD update with freezing and current-iterate output, so it matches the claim. The upper companion gives `O(nR/γ + (R²/γ²) log n)`, which leaves a `log n` gap.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Crawshaw–Liu, COLT 2026 (PMLR 336; [arXiv 2602.12471](https://arxiv.org/abs/2602.12471) v1 Feb 2026, v2 Jun 2026), Lemma 3.1 (first separation; arXiv HTML anchor 3.11). Restricted to `ηR² ≥ max(n, 32(R²/γ²) log(3R/γ))`. Rescaled from `R = 1` | Ω(nR/γ) for large steps only → Ω(nR/γ + R²/γ²) for every η > 0 | Adds the `R²/γ²` term. This changes the order only when `R/γ ≥ 128n`, by a factor of about `R/(128nγ)` | Large-step range → all `η > 0` | None: both bound the first-separation time of the same frozen iterate | Needs `n ≥ 128` (theirs: `n ≥ 6`) and exactly `d = 2` (theirs embeds into any `d ≥ 2`) |
| Crawshaw–Liu, Theorem 3.1 / Lemma 3.2 (prior) | Ω(R²/γ²) for the time until `F(w_t) ≤ 1/(8η)`, large `η` → same order for **first separation**, all `η` | Not comparable: different criterion. On their instance GD separates quickly (their §1, and App. B as noted by the companion) | Loss-threshold criterion → weaker separation criterion, so the new bound is the harder statement | None | None beyond row 1 |
| Repository PR 303 (commit `63a22490`, 2026-12-07, branch `agent/separator-04abe5f2`, unmerged), `SeparatorLogisticGDTwoClusterLowerBound.result`: per fixed `η`, `max(n√c/8, 3nc[log((n−3)/2) − ηR²/n]/(16ηR²))` with `c = R²/γ²` | Optimized over `η` (the second term vanishes once `ηR² ≥ n log((n−3)/2)`): Ω(nR/γ) → Ω(nR/γ + R²/γ²) | Same as row 1: the gain appears only for `R/γ ≥ 128n` | Fixed `η` as a parameter → `η` chosen by the algorithm | None | Loses PR 303's `Ω(nc log n/(ηR²))` small-step profile |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105](https://arxiv.org/abs/2504.04105) v2 (Apr 2025), Thm 3.2: any span-type first-order method, `Ω(min(log n, 1/(30γ²)))` with `R = 1` | Not comparable: their hard instance has `d ≈ 1/(5γ²)`, not 2, and its `1/γ²` term needs `n ≥ 2^{Θ(R²/γ²)}` | Not comparable | Incomparable: a problem-class bound in growing dimension versus a GD-only bound in the plane | None | Covers only constant-step GD, not all first-order methods |

**Reduction check.** The `nR/γ` term is the Crawshaw–Liu/Tyurin short-point instance extended to all steps. PR 303's own note calls that extension routine. The small-step `R²/γ²` regime (`ηR² ≤ 384`) is PR 303's two-cluster bound specialized to `n ≥ 128`. The genuinely new ingredient is the large-step oscillation instance ([PlanarSeparatorWitness.lean](../../LongTails/Proofs/PlanarSeparatorWitness.lean), [PlanarSeparatorOscillation.lean](../../LongTails/Proofs/PlanarSeparatorOscillation.lean)). On that instance one of two row types is misclassified at every iterate up to time `R²/(1024γ²)`. It adapts the signed-score estimate of repository PR 294, which I did not inspect. Rescaling and composing the cited theorems does not yield this instance.

**Search coverage (2026-12-08).** I searched arXiv and PMLR for lower bounds on logistic-GD separation or transition time. I read Crawshaw–Liu (camera-ready PDF, §§1–3), Zhang et al. (Section 3 only as a summary; PMLR ICML 2025 version listed), Tyurin [2412.08424](https://arxiv.org/abs/2412.08424) (Ω(n) only in the `η → ∞` perceptron limit), Tyurin [2512.11587](https://arxiv.org/abs/2512.11587), and Gong–Li [2610.06675](https://arxiv.org/abs/2610.06675) (Oct 2026, upper bounds only). None proves an `R²/γ²` first-separation lower bound for every constant step. Wu et al. (COLT 2024) was checked only through search snippets and citing papers. The companion note's citations agree with these sources, apart from the arXiv/PMLR lemma numbering.

## Conclusion

**Yes, but narrowly: the result adds a margin-squared term to the lower bound for tuned constant-step GD in the plane. It does not improve any optimization guarantee.**

The strongest prior first-separation lower bound for GD in the plane is Crawshaw–Liu's Ω(nR/γ), proved only for large steps. Repository PR 303, one day earlier, extended it to every step. The new theorem shows that no choice of constant step avoids an additional `R²/γ²` cost:

| | lower bound, best step | upper bound, best step |
|---|---|---|
| before | Ω(nR/γ) | O(nR/γ + (R²/γ²) log(R/γ)) (Crawshaw–Liu) |
| now | Ω(nR/γ + R²/γ²) | O(nR/γ + (R²/γ²) log n) (companion) |

The lower bound changes only when `R/γ ≥ 128n`. For example, `n = 128` and `R/γ = 2²⁰` give a 64× larger necessary budget. In that regime the lower and upper bounds still differ by a factor of `log n`.

The large-step oscillation construction appears new, and I found no prior statement of this bound. Still, the significance is modest for two concrete reasons. Adaptive-step GD already reaches a separator in `O(R²/γ²)` steps (Zhang et al., as summarized by Crawshaw–Liu), so the new term does not reveal any new suboptimality of GD. Two of the three hard instances were already available. What can be claimed is a method-specific completion: tuned constant-step GD in the plane needs `Θ̃(nR/γ + R²/γ²)` calls to reach first separation, up to a `log n` factor.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
