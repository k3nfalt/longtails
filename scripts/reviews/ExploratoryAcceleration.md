# ExploratoryAcceleration: supplied norms plus a learned residual metric

[`result`](../../LongTails/Theorems/ExploratoryAcceleration.lean) ([setup](../../LongTails/Setups/AdaptiveNormMixture.lean), [algorithm](../../LongTails/Algorithms/ExploratoryAcceleration.lean)) is a gradient-only, deterministic theorem. Take a differentiable convex `f` on ℝᵈ minimized at `U`, with start 0. Suppose `f` is `Lᵢ`-smooth in each of `k` supplied norms `Nᵢ`, with regularizer range `cᵢ`, and that `U = u + Σᵢ zᵢ` for some split. Then the output of the last completed epoch satisfies `f(out) − f(U) ≤ ε`.

**Complexity.** Write `λᵢ = 1 + log k + cᵢ`, `rᵢ ≥ Nᵢ(zᵢ)` and `aᵢ = Nᵢ*(∇f(0))`. If `u ≠ 0`, the Euclidean bound `‖u‖₂ ≤ R` must hold, where `R` is a public input. Here `ρ(I+P)` is any global quadratic upper model, with `log det(I+P) ≤ J`, and `B` bounds the curvature along `u`. If `u = 0`, take `ρ = B = J = 0`. The proved budget `1 + 2⌈1024D/√ε + 2Σ log(1 + 12D√Lᵢ/aᵢ)⌉` gives

  **O( 1 + J + [Σᵢ√(λᵢLᵢ) rᵢ + √(ρR² + (1+J)B)]/√ε + Σⱼ log(1 + 12√Lⱼ·[Σᵢ√(λᵢLᵢ) rᵢ + √(ρR² + (1+J)B) + J√ε]/aⱼ) )** gradient calls.

The algorithm receives only `d`, the norms with their regularizers and ranges `cᵢ`, `ε` and `R`. The witnesses `L, r, ρ, P, J, B` are not given to it.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Martínez-Rubio–Orabona, [Radiant Dissent, arXiv:2612.12891v1](https://arxiv.org/abs/2612.12891v1) (8 Dec 2026, preprint), Thm 5.1 / Alg. 3. Prior, by one week. Covers the overlap `u = 0`. | `Õ(k + Cmax·√(minᵢ(LᵢNᵢ(U)² + kδ + Cᵢ²D₀²/Lᵢ)/ε))`, where `Cᵢ = 3+cᵢ` and Õ hides logs of `Rᵢᵁ, δ, D₀` → `O(1 + minᵢ√(λᵢLᵢNᵢ(U)²/ε) + Σⱼ log(1+12√(λᵢLᵢLⱼ)Nᵢ(U)/aⱼ))` | The factor `Cmax` becomes `√(1+log k+cᵢ)` of the chosen norm. Example: an ℓ₁ regularizer with `c ≍ log d` gives `√log d` instead of `log d`. The `kδ` and `D₀` terms disappear. All gains are polylogarithmic. | `minᵢ √Lᵢ Nᵢ(U)` → `inf over splits Σᵢ √(λᵢLᵢ) Nᵢ(zᵢ)`, which is the infimal-convolution norm with unknown weights. Not verified, but plausible: RD's summed learners give a similar split after a short modification of (27) (see below). | Known radii `Rᵢᵁ ≥ Nᵢ(x*)` → not needed. Both methods output an epoch or averaged point, and neither certifies stopping. | `ε` must be known: the method is tuned to it, not anytime in `T`. Two gradients per trial, constants of 1024. The additive `Σ log` terms can exceed RD's actual rollbacks. Exact unit-ball prox and an `O(d²)` dense inverse are needed. |
| AdaptiveGeometry, [PR #327](https://github.com/k3nfalt/longtails/pull/327). Internal, same author, closed **unmerged** 15 Dec 2026. Covers the case `zᵢ = 0`, with `u = U`. | `O(1 + J + √((ρR² + JB)/ε))` with `R, B` for the whole `U` → the same with `(1+J)B`, plus the list `Σ log` terms | Gains only for mixed splits. On the note's Huber instance (`κ = r⁸`, `ε = r⁻⁴`), the upper bound drops from `≳ r^{5/2}√log r` to `O(r²√log r)`. Whole-vector case: none, or slightly worse. | Whole-vector metric → listed part plus residual metric. The learned metric pays only for `u`. | None | Requires the list, its regularizers and `Euclidean ‖u‖₂ ≤ R` (`R` must be supplied). |
| Nesterov AGD in ℓ₂ with known `L₂` ([Bubeck, Thm 3.19](https://arxiv.org/abs/1405.4980)). Special case: ℓ₂ is listed with `ψ = ‖·‖²/2`. | `O(√(L₂‖U‖²/ε))` → `O(√((1.5+log k)L₂‖U‖²/ε) + Σ log)` | Worse by `√(1+log k)` and additive logs on this special case. | None on this case. | `L₂` known → unknown. | None further. |

**Reduction check.** If the `Lᵢ` are known, convexity of `D_x(v)` makes `f` 1-smooth in `inf Σ√Lᵢ Nᵢ(vᵢ)`, so the listed split reduces to one-geometry acceleration. The scales are unknown here. RD's Algorithm 3 already sums one learner per norm, and its proof (eq. 27) compares one learner to `x*` and the others to zero. Splitting the negative Bregman term with convex weights appears to give the listed split, but that still needs radii, and I did not check it. The genuinely new mechanism is coupling a capped rank-one secant metric (determinant-doubling count, from PR #327) with log-sum-exp aggregation over norms, on the same queries. The comparator then pays for the learned metric only on the residual `u`. Proof ancestry: RD's per-norm learner and acceleration scheme, Cutkosky's ([COLT 2019](https://proceedings.mlr.press/v99/cutkosky19b.html)) observation that summed iterates split regret, and elliptical/determinant potentials. Neither supplies the coupled bound.

**Search coverage (15 Dec 2026).** I read RD v1 (Assumption 2.1, Prop. 4.3, Thm 5.1, Alg. 3, eq. 25–27) and the PR #327 description. I also checked [A-QNPE (Jiang–Mokhtari, NeurIPS 2023)](https://arxiv.org/abs/2306.02212), which is not comparable because it needs a Lipschitz Hessian. Repository results [`OnlineMetricAccelerated`](../../LongTails/Theorems/OnlineMetricAccelerated.lean) and [`DynamicMirrorGeneralizedAcceleration`](../../LongTails/Theorems/DynamicMirrorGeneralizedAcceleration.lean) use a diagonal metric with `f*` known or a single supplied mirror, so they are not competitors. I did not independently re-read the note's Kovalev, Leon, AcceleGrad# and Deng–Lan–Lin citations. I also did not check the note's second "restricted preprocessing" example, or whether RD's proof extends to splits. RD is one week old, so concurrent work may be unindexed. The companion note matches the Lean statement. Its separations compare sufficient upper bounds, as it acknowledges.

## Conclusion

**The leading rate is unchanged; the genuine gain is paying for a learned metric only on part of the solution, but that gain is shown only on a constructed instance.**

The strongest baseline is Radiant Dissent (Thm 5.1). On its own setup (`u = 0`), this result removes the per-norm radii and the `δ, D₀` terms, and replaces `Cmax` by `√(1+log k+cᵢ)`. These are polylogarithmic gains, and they cost knowing `ε` plus additive `Σ log` terms. Extending to splits over listed norms looks like a short modification of RD's summed-learner proof, but this is unchecked.

The polynomial gain comes from the residual metric. On the note's Huber family:

| bound | gradients |
|---|---|
| best listed (RD) | `Θ(r^{11/2})` |
| whole-vector learned metric (unmerged PR #327) | `≳ r^{5/2}√log r` |
| this result | `O(r²√log r)` |

This shows that combining the two adaptations can beat either one. It compares upper bounds on an instance built for the purpose, and the comparison is against a same-day, unmerged internal baseline. No independently motivated problem class is shown to need it.

What can be claimed is a new radius-free best-of-norms accelerated bound that also handles an unknown residual metric. Its improvement over the literature is polylogarithmic on RD's setup and polynomial only for constructed mixed instances. Priority over RD-style extensions is plausible but unverified.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
