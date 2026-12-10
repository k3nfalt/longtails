# Strong-growth acceleration from a radius bound

In every finite Euclidean dimension, the final primal iterate obeys $\Pr[f(x)-\min f>\varepsilon]\le\delta$ using only fresh stochastic gradients of a convex, continuously differentiable population objective. [Theorem `OracleTemplate.StrongGrowthSplit.result`](../../LongTails/Theorems/StrongGrowthSplitAcceleration.lean) · [Setup](../../LongTails/Setups/StrongGrowthGeneralizedConvex.lean) · [Algorithm and output](../../LongTails/Algorithms/StrongGrowthSplitAcceleration.lean)

The known radius $R>0$ bounds the starting distance to a minimizer. On each segment $[x,y]$, the gradient is Lipschitz with constant $L_0+L_1\max_{[x,y]}\|\nabla f\|$, where $L_0>0$ and $L_1\ge0$. The jointly measurable IID oracle is unbiased with centered second moment at most $(\rho-1)\|\nabla f(x)\|^2$, $\rho\ge1$. All these bounds, $\varepsilon>0$ and $0<\delta<1$ are public. The two equal-length phases cost in total

$$
O\!\left(\rho(2+L_1R+R\sqrt{L_0/\varepsilon})\log(e/\delta)
\log\!\frac{e(2+L_1R+R\sqrt{L_0/\varepsilon})}{\delta}\right).
$$

The first logarithm enters the horizon. Each step uses a medoid of batch means and one independent update batch, each batch of order $\rho$. The second logarithm counts the groups, including the horizon inside their confidence allocation. The budget counts calls after an iterate freezes.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| [`OracleTemplate.GapStrongGrowth.result`](../../LongTails/Theorems/GapSmoothStrongGrowthHighProbability.lean), in Git by Oct 14, 2026. Full target via radius substitution, shown at $\delta=1/4$. | $O(\rho[(1+L_1R)\log(1+L_0(e^{L_1R}-1-L_1R)/(L_1^2\varepsilon))+R\sqrt{L_0/\varepsilon}])$ → $O(\rho(2+L_1R+R\sqrt{L_0/\varepsilon})\log(2+L_1R+R\sqrt{L_0/\varepsilon}))$ | Factor of order $L_1R/\log(L_1R)$ between budgets when $L_1R\to\infty$ and $\varepsilon=L_0/L_1^2$. | None. The previous gap-curvature model includes these objectives. | Explicit initial-gap input → radius alone, but the old input is computable. Both certify the final primal iterate. | Previous theorem also permits separable Hilbert spaces and exploits tighter gap information. It avoids the pilot logarithm. |
| Rudomanov et al., [*Descending Everest IV*, Thm. 3.3](https://arxiv.org/html/2612.10111v1#S3), Dec 6, 2026 preprint. Exact overlap $\rho=1$, $\delta=1/4$. | $O(1+L_1R+R\sqrt{L_0/\varepsilon})$ → $O((2+L_1R+R\sqrt{L_0/\varepsilon})\log(2+L_1R+R\sqrt{L_0/\varepsilon}))$ | Worse by a logarithm as $L_1R+R\sqrt{L_0/\varepsilon}\to\infty$. | Uniform additive noise control → gradient-relative variance. Classes are incomparable. | None on this overlap. | With zero variance the earlier algorithm reuses the first gradient in its second-stage update. Positive additive variance at a minimizer is outside the selected model. |

For the first row, the local descent inequality and $\|\nabla f\|\le5(\sqrt{L_0(f-f^*)}+L_1(f-f^*))$ give admissible gap-curvature coefficients $H_0=C L_0$, $H_1=C L_1^2$ for a universal, sufficiently large $C$. Integrating from the minimizer gives the sharp radius certificate $L_0(e^{L_1R}-1-L_1R)/L_1^2$, with limit $L_0R^2/2$ at $L_1=0$. Above this certificate, returning $x_0$ costs zero calls. The convex radial function $f(x)=L_0(e^{L_1\|x\|}-1-L_1\|x\|)/L_1^2$ attains this bound at radius $R$ and satisfies the segment condition by Lemma A.2's example. Multiplying its gradient by a unit-mean unbounded random scalar of finite variance gives an admissible oracle with unbounded absolute variance. [Part I, Lemmas A.1–A.2 and tight example](https://arxiv.org/html/2610.21461v3#A1) · [Part IV, Eq. (A.1)](https://arxiv.org/html/2612.10111v1#A1)

Part IV already splits the pilot and update samples. Its uniform absolute-error control does not follow from relative-variance batching. Here projected normalized steps control the warm phase, and the proof uses retained descent to pay for iterations when the accelerated weight grows slowly. For a normalized warm step of length proportional to $a/L_1$, the companion's composition balances $(L_1R)^2/a^2$ steps against a residual log-gap cost $L_1Ra$, leaving $(L_1R)^{4/3}$ before logarithms. This is a comparison with that composition, not a lower bound. [Warm-phase drift](../../LongTails/Proofs/StrongGrowthSplitWarm.lean) · [Progress inequality](../../LongTails/Proofs/StrongGrowthSplitCount.lean)

The Dec 10, 2026 UTC search covered repository history, arXiv and AISTATS, ICML, ICLR and NeurIPS proceedings. ARC-SG assumes samplewise smoothness and almost-sure growth. RCSAG on the radius ball, with moment order two and only relative noise, retains $(\rho-1)L_0R^2/\varepsilon$. At $L_1=0$, [Vaswani–Bach–Schmidt, AISTATS 2019, Thm. 2](https://proceedings.mlr.press/v89/vaswani19a/vaswani19a.pdf) already gives accelerated expected accuracy, hence fixed-confidence accuracy by Markov's inequality. The companion matches the Lean budget, although its description of Part I's linear geometric benchmark omits the upper bound's logarithm. Part IV removes it. [ARC-SG, Thm. 7, v2](https://arxiv.org/html/2609.06555v2#A9) · [RCSAG, Thm. 9, v2](https://arxiv.org/html/2609.33415v2#S5) · [Part I, Thm. 3.7, v3](https://arxiv.org/html/2610.21461v3#S3.SS8)

## Conclusion

**Yes, the proved total cost improves when large initial gradients dominate.** The earlier gap-dependent strong-growth theorem already gives accelerated accuracy with high probability. Its difficulty is that even the sharpest initial-gap bound available from the radius can be exponentially large.

Take fixed $\rho>1$, failure probability $1/4$, $L_1R\to\infty$, and $\varepsilon=L_0/L_1^2$. Including the accuracy term and all batches, the direct radius substitution and the selected theorem respectively give

$$
O(\rho(L_1R)^2)\quad\longrightarrow\quad O(\rho L_1R\log(2+L_1R)).
$$

The radial example shows why using a smaller universal starting-gap certificate cannot recover the gain. Conversely, at fixed geometry and increasingly stringent accuracy, the earlier theorem's square-root accuracy term dominates and it saves a logarithm. Exact gradients already admit the faster log-free bound.

The Dec 10 introduction in commit `d233d563` postdates both comparisons. I found no earlier guarantee matching the noisy radius dependence across this regime. The evidence supports a cheaper passage through the large-gradient regime under finite relative variance, with the same gradient access and final-iterate guarantee.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED** · **Confidence: medium**
