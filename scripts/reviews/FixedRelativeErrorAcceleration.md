# Fixed relative gradient error can still permit acceleration

[FixedRelativeErrorAcceleration.result](../../LongTails/Theorems/FixedRelativeErrorAcceleration.lean) constructs [selectedOutput](../../LongTails/Algorithms/GradedEnvelope.lean) for the [unrestricted setup](../../LongTails/Setups/RelativeErrorSmoothConvex.lean), returning a final primal point with $f(x_{\rm out})-f(x_\star)\le\varepsilon$ for every realization, hence almost surely.

On any real Hilbert space, $f$ is differentiable and convex with global quadratic upper model of curvature $L>0$. The start $x_0$, smoothness $L$, distance bound $R\ge\|x_0-x_\star\|$ to a global minimizer, $\varepsilon>0$ and $0\le\alpha<1$ are public. Each call returns only $v$ satisfying $\|v-\nabla f(x)\|\le\alpha\|\nabla f(x)\|$ for every history, query and seed.

For $0<\alpha\le1/16$ the exact call budget is

$$
\left\lceil\min\left\{
7\sqrt{\frac{LR^2}{(1-\alpha)\varepsilon}}+
\frac{11\alpha^2 LR^2}{(1-\alpha)\varepsilon},
\quad
2\sqrt{2+LR^2/\varepsilon}
\left(46+\frac{15\log(2+LR^2/\varepsilon)}
{2\left\lceil\frac{\log(2+LR^2/\varepsilon)}{2\log(1/(32\alpha^2))}\right\rceil}\right)^{
\left\lceil\frac{\log(2+LR^2/\varepsilon)}{2\log(1/(32\alpha^2))}\right\rceil}
\right\}\right\rceil .
$$

Otherwise only the first entry applies. Whenever rounding covers it, execution uses damped acceleration, including zero calls for $R=0$ and square-root complexity for $\alpha=0$. The second entry counts [all nested solves](../../LongTails/Proofs/GradedEnvelopeParameters.lean), [recovery and padding](../../LongTails/Proofs/GradedEnvelopeConvergence.lean).

Both direct competitors cover the entire setup. The table specializes to $\alpha=0.001$, $LR^2/\varepsilon\to\infty$. The ceiling in the exponent adds at most one level and the parenthesis is at most $46+15\log31250$, giving exponent at most $1/2+\log(46+15\log31250)/(2\log31250)<0.75627$.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| [OracleTemplate.RelativeErrorConvex.result](../../LongTails/Theorems/AcceleratedRelativeErrorConvex.lean), Oct 14, 2026, [LongTails v1, Table 18](https://arxiv.org/pdf/2611.13872) | $\Theta(\sqrt{LR^2/\varepsilon}+10^{-6}LR^2/\varepsilon)\to O((LR^2/\varepsilon)^{0.75627})$ | Polynomial once $10^{-6}(LR^2/\varepsilon)^{0.24373}\gg1$ | None | None | Never exceeds this budget |
| [TwoLevelRelativeErrorConvex.result](../../LongTails/Theorems/TwoLevelRelativeErrorConvex.lean), Nov 26, 2026 | $\Theta((10^6+\sqrt{LR^2/\varepsilon}+10^{-12}LR^2/\varepsilon)\log1000)\to O((LR^2/\varepsilon)^{0.75627})$ asymptotically | Polynomial for $10^{-12}(LR^2/\varepsilon)^{0.24373}\gg1$ | None | None | Two-level can win before crossover and for shrinking error |

The [two-level algorithm](../../LongTails/Algorithms/TwoLevelRelativeErrorConvex.lean) takes the cheaper of damping and, for $0<\alpha\le1/32$, $LR^2\ge\varepsilon$, $\Theta(\alpha^{-2}\log(1/\alpha))$ calls in each of $\Theta(1+\alpha^2\sqrt{LR^2/\varepsilon}+\alpha^6LR^2/\varepsilon)$ outer steps. All three use known parameters for tuning and stopping.

**Reduction check.** Repeating or clipping a consistently rotated gradient cannot restore its direction, and quadratic regularization at $\varepsilon/R^2$ leaves gradient cancellation and violates [Gaucher et al., NeurIPS 2026](https://neurips.cc/virtual/2026/poster/148563) [v2, Cor. 4.2](https://arxiv.org/pdf/2602.03329v2)'s $\alpha^2<(1+LR^2/\varepsilon)^{-1/2}$ eventually at fixed error.

The [Nov 4 recursive result](../../LongTails/Theorems/NearAcceleratedPolylogPrecisionRelativeErrorConvex.lean) supplied the Moreau hierarchy, but its [energy estimate](../../LongTails/Proofs/SharpDistanceEnergy.lean) requires $14\theta/3\le\tau$ and $\beta^2\le\tau\theta/2$, forcing child tolerance $\beta$ to vanish with transfer slack $\tau$. The new [shifted potential](../../LongTails/Proofs/GradedEnvelopeStep.lean) cancels the bias cross term while [geometrically tightening requests](../../LongTails/Proofs/GradedEnvelopeSolve.lean) preserves the limiting error coefficient across arbitrarily many levels.

[Hallak–Levy, ICML 2024, Thm 5.4](https://raw.githubusercontent.com/mlresearch/v235/main/assets/hallak24a/hallak24a.pdf) retains an error floor even on the initial ball, as does [ISTM v1, Thm 3.1 (10)](https://arxiv.org/pdf/2310.00506v1) on the unconstrained problem. [Vasin–Gasnikov, March v1, Thms 7.2, 9.3](https://arxiv.org/pdf/2603.12376v1) require polynomially shrinking error for a fixed exponent gain. [Vasin et al., October v1, Alg. 2 and Thm 3.3](https://arxiv.org/pdf/2610.24863v1) use unavailable function checks and retain a linear term at fixed error. March’s Thm 10.2 uses Appendix G, Thms G.3–G.4 to transfer [Devolder et al., Thm 8](https://optimization-online.org/wp-content/uploads/2014/03/4280.pdf) from a larger oracle class without realizing its hard replies, as acknowledged for Thm 10.1 in [November v1, Remark 2.1](https://arxiv.org/pdf/2611.38643v1).

**Coverage.** Through 2026-12-12 UTC (introduction `b64f58d4` that day), I searched Git, arXiv, journals, ICML, ICLR and NeurIPS, verifying the [note](../../LongTails/Theorems/FixedRelativeErrorAcceleration.md)'s main comparisons from manuscripts despite OpenReview access blocks. I found no material mismatch or subsequent replacement.

## Conclusion

**Yes, small fixed relative error still allows a polynomial reduction in total calls.** The strongest direct comparison here is November’s two-level method. At one part in a thousand, its logarithm is constant and its linear term eventually dominates, giving the following change as accuracy tightens.

$$
\alpha=10^{-3},\quad LR^2/\varepsilon\to\infty:
\qquad \Theta(LR^2/\varepsilon)\longrightarrow O((LR^2/\varepsilon)^{0.75627}).
$$

The crossover can be extremely late. If instead $\alpha=(LR^2/\varepsilon)^{-1/6}$, the new depth eventually equals two, so the selected budget pays **two** logarithms on top of $\sqrt{LR^2/\varepsilon}$ while the earlier method pays one. These are comparisons of certified budgets, not runtime lower bounds.

The search supports priority without establishing it conclusively. [Vasin–Gasnikov, Thm 4.1 and Remark 4.2](https://arxiv.org/pdf/2611.38643v1) give only a roughly $0.50016$ lower exponent at this fixed tolerance for linear-span methods in growing dimension, leaving optimality open even within that family. The contribution is acceleration despite persistent adversarial bias with the same gradient access and final objective guarantee.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**

**Confidence: medium**
