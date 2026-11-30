# Random-initialization raw-GD lower bound for brightness-amplified logistic data

[`result`](../../LongTails/Theorems/RandomBrightnessRawLowerBound.lean) proves the following. Take a cohort whose brightness components are scaled by `R`, a native draw `s` in the conditioned region, and `a > 1`. Suppose the explicit finite-scale tests in [`spec.valid`](../../LongTails/Setups/BrightnessRotationRaw.lean) hold. These include positive clearance `δ` of the hard-vote rotation over the window. Then **every** constant-step raw linear GD started at the score-matched point fails to make all logistic scores strictly positive through `⌊R/(log R)^a⌋` full-gradient calls. The step `η > 0` is arbitrary and may depend on the instance, and the method holds the first fitting iterate (`family`).

**Necessary budget.** The bound is `⌊R/(log R)^a⌋` full-batch gradient-plus-fit-flag calls, each processing all `n` rows. Here `R` is the brightness amplitude and `a > 1` is fixed. The dimension, `n`, the brightness bounds `m,D`, the detail norm `H`, the contrast margin `γ`, and the draw are all fixed. The public theorem gives no explicit `R` threshold. The lemma `ae_eventually_valid` ([proof](../../LongTails/Proofs/BrightnessRandomSeparation.lean)) shows that for almost every draw, the tests hold for all `R` beyond a threshold that depends on the draw. The joint two-tap upper bound `O(log R)` appears only in the proof lemma `ae_separation`; no public `Convergence` theorem states it.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository PR #282, unmerged branch commit `09e4fb3d` (28 Nov 2026), `BrightnessLogisticRawLowerBound` | Necessary first fit `Ω(R²/log R)` → `Ω(R/(log R)^a)` | Worse: the necessary budget is smaller by a factor of about `R(log R)^{a-1}` | Commensurable brightness masses `A,B` with a prescribed lattice-avoiding opening → arbitrary real brightnesses, with a random native opening from a density on an open set | Prescribed initialization → almost every draw (proof lemma only) | `R` threshold depends on the draw and is not explicit |
| Crawshaw–Liu, [arXiv:2602.12471](https://arxiv.org/abs/2602.12471) v2, COLT 2026, Thm 3.10 (prior) | `Ω(n/γ + 1/γ²)` for `η ≥ Ω̃(n + 1/γ²)`, `d = 2`, one hard dataset per `(n,γ)`, loss-threshold time → `Ω(R/(log R)^a)` for every `η > 0` on every eligible cohort | Not comparable: different instances, step ranges and criteria | Large steps only → all positive constant steps; one worst-case dataset → every regular cohort at large `R` | Loss threshold → first strict fit | Restricted to brightness-amplified cohorts with fixed `n,d` and to the score-matched initialization |
| Zhang–Wu–Lin–Bartlett, [arXiv:2504.04105](https://arxiv.org/abs/2504.04105) v2, Thms 2.1, 3.2 (prior); Musat–Boumal, [arXiv:2610.26748](https://arxiv.org/abs/2610.26748), Thm 1.4 (prior, Oct 2026) | Normalized margin `γ/(RD+H)`. Adaptive GD and large constant-step GD give upper bounds `O((RD+H)²/γ²)` and `O(n(RD+H)²/γ²)` (with `w₀ = 0`). The first-order class lower bound is `Ω(min(log n, γ⁻²))`, constant in `R` → `Ω(R/(log R)^a)` | Not a class lower bound: only constant-step GD is covered. The gap to the `O(R²)` upper bounds is polynomial | None for the problem class | None | Adaptive steps, other first-order methods and reparameterizations are excluded |

**Reduction check.** Given `δ`, the deterministic step closely follows PR #282's raw dynamics: small steps cannot repay the balanced-pair debt, and large steps leave the axial vote orbiting. The new ingredient is in the proofs. A Borel–Cantelli prefix-clearance estimate for an arbitrary rotation, transferred through a change of variables of the opening vote, gives `δ ≳ c/R` at the window `⌊R/(log R)^a⌋` for almost every draw. I found no prior statement of this, but its role is limited to this instance family. Tyurin's [arXiv:2512.11587](https://arxiv.org/abs/2512.11587) (perceptron reduction for two-layer convolutional GD) is related separation work, not a competing lower bound.

**Search coverage (30 Nov 2026).** I searched arXiv, COLT, ICML and PMLR for logistic GD with large or adaptive steps, first-separation lower bounds and parameterization separations. I read Thm 3.10 of Crawshaw–Liu and Thm 3.2 of Zhang et al. through extracted summaries, not verbatim. I found no all-step first-fit lower bound for this cohort family. The companion note's description is consistent with the Lean statement, except that the almost-sure, eventual and joint-comparison claims are in proof lemmas, not in the public theorem. PR #282/#283 are unmerged branches.

**Conclusion**

**This is a method-specific lower bound for constant-step GD; it does not establish a problem-class complexity result.**

The theorem shows that on brightness-amplified, contrast-separable cohorts, no positive constant step lets raw GD fit before about `R/(log R)^a` passes, for almost every random native initialization. The strongest baselines are the repository's own PR #282 lower bound and the known upper bounds for the same linear problem:

| | Necessary first-fit calls | Known sufficient calls |
|---|---|---|
| PR #282 (commensurable, prescribed opening) | `Ω(R²/log R)` | — |
| This result (any real brightnesses, random opening) | `Ω(R/(log R)^a)` | — |
| Raw logistic problem, constant/adaptive GD from `w₀ = 0` | — | `O(n(RD+H)²/γ²)` |

The gain is in scope: commensurability and the prescribed opening are dropped. The price is a weaker exponent and a draw-dependent `R` threshold. The first-order class lower bound is constant in `R`, so nothing is shown about other algorithms, including adaptive-step raw GD. The joint `O(log R)` comparison is not a public theorem.

What can be claimed is a new instance-family lower bound on constant-step GD's first-fit time that holds for generic initialization and incommensurate data, with a polynomial gap to the `R²` upper bound. Its significance is modest and confined to this parameterization question.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
