# Polynomial acceleration with fixed relative gradient error

[ConstantPrecisionAcceleration.result](../../LongTails/Theorems/ConstantPrecisionAcceleration.lean) (fea1002f, 12 Dec 2026) chooses [damped acceleration](../../LongTails/Algorithms/DampedAccelerated.lean) or [recursive envelope recovery](../../LongTails/Algorithms/SparseEnvelope.lean) to return a final primal point with $f(x)-f(x_*)\le\varepsilon$ for every seed sequence in the [unrestricted setup](../../LongTails/Setups/RelativeErrorSmoothConvex.lean).

On any real Hilbert space, $f$ is differentiable and convex with global quadratic upper model of curvature $L>0$. The method knows $L$, the start $x_0$, accuracy $\varepsilon>0$, $0\le\alpha<1$ and a radius $R\ge0$ with $\|x_0-x_*\|\le R$ for some minimizer. Every vector reply obeys $\|h-\nabla f(x)\|\le\alpha\|\nabla f(x)\|$ for every history and seed. Neither values nor unbiasedness are required.

For $LR^2/\varepsilon\ge2$ and $0<\alpha\le1/64$, physical calls are at most

$$
\min\left\{
\left\lceil7\sqrt{\frac{LR^2}{(1-\alpha)\varepsilon}}+
\frac{11\alpha^2 LR^2}{(1-\alpha)\varepsilon}\right\rceil,
\quad 2\sqrt{\frac{LR^2}{\varepsilon}}
\left[1026\log\frac1{128\alpha^2}\right]^{
1+\frac{\log(LR^2/\varepsilon)}{2\log(1/(2048\alpha^2))}}
\right\}.
$$

Elsewhere the first entry suffices, including zero calls at $R=0$. Writing $T=LR^2/\varepsilon$ just for derivation, depth $d=\lceil\log T/(2\log(1/(2048\alpha^2)))\rceil$ gives $k=16T^{1/(2d)}\le1/(128\alpha^2)$. The smoothing ratio is $k^2/256$ and the inner step is $1/k$. Thus [recovery and padding](../../LongTails/Proofs/SparseEnvelopeCost.lean) cost $2(4\lceil16k\log k\rceil)^d$, bounded above as displayed by rounding each ceiling up by at most one.

## Comparison at fixed $\alpha=10^{-4}$ and $LR^2/\varepsilon\ge2$

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| [RelativeErrorConvex.result](../../LongTails/Theorems/AcceleratedRelativeErrorConvex.lean), 14 Oct 2026 | $\Theta(\sqrt{LR^2/\varepsilon}+10^{-8}LR^2/\varepsilon)\to O((LR^2/\varepsilon)^{0.942})$ | Exponent 1 → at most 0.942 for $LR^2/\varepsilon\ge10^{250}$ | None | None | Direct budget retained, including ties |
| [TwoLevelRelativeErrorConvex.result](../../LongTails/Theorems/TwoLevelRelativeErrorConvex.lean), 26 Nov 2026 | $\Theta(\min\{7\sqrt{LR^2/\varepsilon}+1.1\cdot10^{-7}LR^2/\varepsilon,\ 7.05\cdot10^{11}+40240\sqrt{LR^2/\varepsilon}+2.94\cdot10^{-9}LR^2/\varepsilon\})\to O((LR^2/\varepsilon)^{0.942})$ | At least order $(LR^2/\varepsilon)^{0.058}$ in budget ratio for $LR^2/\varepsilon\ge10^{250}$ | None | None | Can lose at intermediate accuracies |
| [Vasin–Tyurin–Gasnikov, Thms 3.2–3.3, Lemma B.3](https://arxiv.org/pdf/2610.24863v1), Oct 2026 preprint, Euclidean overlap | $O((\sqrt{LR^2/\varepsilon}+10^{-8}LR^2/\varepsilon)\log(2+LR^2/\varepsilon))\to O((LR^2/\varepsilon)^{0.942})$ | Removes log and cuts exponent by 0.058 for $LR^2/\varepsilon\ge10^{250}$ | Euclidean → arbitrary Hilbert | None | Known $L$ specialization needs no value search on either side |

Two-level multiplies 704,566,535,471 inner calls by $\lceil\sqrt{12e\,10^{-16}LR^2/\varepsilon}+1536e\,10^{-24}LR^2/\varepsilon\rceil$ before taking the minimum. For regularization take $\mu=\varepsilon/(39R^2)$, fixed smoothness $L+\mu$, additive error $\alpha\mu R$ and initial gap at most $LR^2/2$. This gives the table via Theorem 3.2 with one shifted reply per step, avoiding adaptive backtracking.

[Earlier envelope recursion](../../LongTails/Theorems/NearAcceleratedPolylogPrecisionRelativeErrorConvex.lean) (4 Nov, `NearAcceleratedPolylogPrecisionRelativeErrorConvex.result`) requires $\alpha\le1/[100(33(1+\log(2+LR^2/\varepsilon)))^{12}]$ under its [absorption estimate](../../LongTails/Proofs/SharpDistanceEnergy.lean). Its squared error allowance is proportional to vanishing per-level slack, so longer solves or repeated biased replies alone cannot sustain fixed precision. The new [signed energy](../../LongTails/Proofs/SparseEnvelopeEnergy.lean) cancels persistent reply error at every depth while [child solves](../../LongTails/Proofs/SparseEnvelopeTrajectory.lean) increase work by step index to suppress transient error.

The [March preprint, Thms 9.3, 10.2 and Appendix G.4](https://arxiv.org/pdf/2603.12376v1) requires $\alpha\le(2LR^2/\varepsilon)^{-\tau}/9$ for its $(LR^2/\varepsilon)^{1-\tau}$ factor, forcing $\tau\to0$ at fixed error, and bases its contrary lower bound on a flawed oracle reduction. [Vasin–Gasnikov, November preprint, Remark 2.1 and Thm 4.1](https://arxiv.org/pdf/2611.38643v1) explain the flaw and give a compatible growing-dimension span lower bound with exponent $\pi/(2(\pi-\arcsin\alpha))$ by taking $\mu=8\varepsilon/R^2$ to force distance at most $R/2$ when $LR^2/\varepsilon>8$.

Search through 12 Dec 2026 UTC covered Git, arXiv, ICML, ICLR, NeurIPS and journals, including [Hallak–Levy, ICML 2024, Thm 4.2](https://proceedings.mlr.press/v235/hallak24a.html) (separable signs) and [Kornilov et al., Thm 3.1](https://arxiv.org/pdf/2310.00506v1) (error floor, [JOTA 2025](https://link.springer.com/article/10.1007/s10957-025-02809-y)). No material companion discrepancy or unresolved direct competitor surfaced.

## Conclusion

**Yes, sufficiently small fixed relative error now permits polynomially fewer calls at high accuracy.**

The closest competitor is November’s two-level method. At $\alpha=10^{-4}$ and $LR^2/\varepsilon\ge10^{250}$, even its cheaper branch costs more than the new upper bound. Comparing proved budgets gives

$$
\text{two-level}\ \ge 2.94\cdot10^{-9}LR^2/\varepsilon
\qquad\longrightarrow\qquad
\text{new}\ \le 28000(LR^2/\varepsilon)^{0.942}.
$$

This is an asymptotic gain with a substantial practical limitation. At $LR^2/\varepsilon=10^{40}$ the new rule still selects damped acceleration, spending about $1.10\cdot10^{33}$ calls against $2.94\cdot10^{31}$ for two-level. Both need the precision and target in advance and guarantee a final point.

I found no earlier guarantee achieving this gain, and the available lower bound leaves optimality open even for span methods. The contribution is acceleration that survives fixed adversarial bias without stronger oracle access or shrinking tolerance.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**

**Confidence: medium**
