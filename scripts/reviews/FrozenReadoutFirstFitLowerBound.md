# FrozenReadoutFirstFitLowerBound: novelty assessment

[`result`](../../LongTails/Theorems/FrozenReadoutFirstFitLowerBound.lean) proves the following for one fixed image cohort (images `p.X.x`), one fixed native draw `s`, an amplitude `R` and an exponent `a > 1`, whenever these satisfy the explicit finite-scale conditions in [the setup](../../LongTails/Setups/BrightnessFrozenReadout.lean)'s `valid`. Every readout-only, constant-step logistic GD run ([algorithm](../../LongTails/Algorithms/BrightnessFrozenReadout.lean)), for any `η > 0`, started from the prescribed `√R`-rescaled initialization, has not yet strictly fit all rows after `k ≤ ⌊R/(log R)^a⌋` full-batch passes.

**Necessary budget:** strict fit needs more than `⌊R/(log R)^a⌋ = Ω(R/(log R)^a)` passes, uniformly over `η > 0`.
- `R` is the brightness amplitude; each row is `R·dᵢ·e + zᵢ`. The row count `n` and dimension `d` are fixed.
- `a > 1` is arbitrary.
- `valid` requires `R` to be large compared with cohort constants: brightness bounds `m, D`, texture bound `H`, phase clearance `δ`, and the balanced-pair "debt" `> 0`.
- `ae_classification`/`large_valid` show these conditions hold eventually in `R`. This holds for almost every draw on the non-repairable side, and `error_basins` shows that side has positive volume, so the regime is nonempty.
- Equivalently, the normalized margin is `γ̄ = Θ_X(1/R)`, because row norms are `≈ RD` and the separator margin is O(1). So the bound reads `Ω(γ̄⁻¹/polylog)`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105) (JMLR 27, 2026), Thm 3.2. Worst-case instance only. | Any batch first-order method, arbitrary init, needs `min{ln n/(8 ln 2), 1/(30γ̄²)}` steps to separate. Its hard data has `d ≈ 1/(5γ̄²) ≈ R²`. With `n, d` fixed it gives only `O(1)`. → `Ω(R/(log R)^a)` | Not comparable. Theirs is a class-level worst case needing `d ≳ R²` and `n ≥ e^{Ω(R²)}`. This result is a per-instance bound for one method with fixed `n, d`. | Worst-case growing-dimension instances → fixed-dimension structured cohorts. Neither class contains the other. | None. Both use the strict-separation criterion. | Covers only readout-only GD with constant steps from one prescribed init, not all first-order methods. The exponent is below `γ̄⁻²≈R²`. |
| Crawshaw–Liu, [COLT 2026](https://proceedings.mlr.press/v336/crawshaw26a.html) ([arXiv 2602.12471](https://arxiv.org/abs/2602.12471), v1 Feb 2026), Lemma 3.11. 2D instance, large steps only. | GD with `η ≥ max{n, 32γ̄⁻² log(3/γ̄)}` and `w₀ = 0` misclassifies some point for `t ≤ n/(16γ̄)`. With `n` fixed and `γ̄ ~ 1/R`, that is `Ω(R)`. → `Ω(R/(log R)^a)` for every `η > 0` | Worse by a `(log R)^a` factor wherever both apply. They are never on identical instances. | Steps restricted to `η ≳ R² log R` → every `η > 0`, which matters for a "best step" benchmark. Zero init → prescribed nonzero init. | None. | Applies to a specific cohort family and init, with `valid` holding only eventually in `R`. Constants are not explicit. |
| Repository: raw-baseline rotation bound `BrightnessRotationRawDynamics.all_steps_fail` (note's PR #284, squashed into the same commit 1ead90a8) | Raw linear GD: `Ω(R/(log R)^a)` → the same bound, for frozen readout | None: same order | Raw rows → filtered rows `(Rdᵢ, zᵢ-filter/g)`. This is a change of variables. | None | The public proof (`FrozenLogitExecution.fails`) maps frozen readout GD to linear GD with step `ηRg²`, then calls the raw bound. |

**Reduction check:** the public theorem is exactly that change of variables composed with the repository's raw rotation lower bound, and the note admits this ("transfers the earlier rotation bound"). The new mechanisms all sit in unexported proof lemmas, not in this theorem:
- the almost-everywhere dichotomy `ae_classification`;
- the exact optimal frozen time `3+⌊β/B⌋` on the repairable side;
- the shooting argument.

The joint `O(log R)` upper bound is likewise not a public theorem here. Large-step logistic-GD analyses (Wu et al. 2024; Tyurin; Musat–Boumal) are proof ancestry for the scalar reduction, not competing bounds.

**Search coverage (2026-11-30):** I searched arXiv, PMLR/COLT, JMLR and general web for step lower bounds for GD on separable logistic regression and for frozen-feature-versus-feature-learning separations.
- Section 3 of Zhang et al. and Crawshaw–Liu's Lemma 3.11/Thm 3.10 were read through a fetch summary, not verbatim. Their constants should be rechecked.
- PRs #282–#284 were not accessible (no GitHub token), so the note's Ω(R²/log R) claim for #282 is unverified.
- The companion note correctly frames the theorem as one side of a classification. However, its headline `o(T_*)` separation is proved in proof modules, not in the exported `NonConvergence` statement.

**Conclusion**

**No complexity or class-level lower-bound improvement; the possible novelty is a per-instance, all-step-size slowness result for one fixed method.**

Freezing the filter turns the baseline into ordinary linear logistic GD on rows of norm `≈ R` with normalized margin `γ̄ ≈ 1/R`. The theorem says that, from the prescribed initialization, no constant step size fits within

  `⌊R/(log R)^a⌋ ≈ γ̄⁻¹/polylog` passes.

The strongest nearby baseline, Crawshaw–Liu (COLT 2026), already gives `Ω(n/γ̄) ≈ Ω(R)` for fixed `n`, but only for very large steps from zero initialization. Zhang et al. give the class-level `Ω(γ̄⁻²)` bound only for growing dimension and exponentially many samples. The gain over these is uniformity over every `η > 0` on a fixed-size structured cohort, at the cost of a polylog factor and a specific prescribed initialization.

In the repository, the exported statement is a change of variables applied to the raw rotation lower bound from the same commit. The more interesting content is the almost-sure "joint beats frozen iff no axial repair" dichotomy and the exact frozen time on the easy side, and neither is exported here. Whether the true frozen time is `≈ R` or `≈ R²` remains open.

What can be claimed is a narrow lower bound for frozen-readout constant-step GD, valid for every step size, supporting a method comparison. It is not a new oracle-complexity lower bound for a problem class.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
