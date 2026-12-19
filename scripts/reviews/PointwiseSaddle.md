# Novelty review: PointwiseSaddle (upper bound)

[`LongTails.Theorems.PointwiseSaddle.result`](../../LongTails/Theorems/PointwiseSaddle.lean) shows the following. Take a $C^3$ function $f$ on $\mathbb R^d$ with $\|\nabla^3 f(x)\|\le L_0+L_1\|\nabla f(x)\|$ and $f(0)-\inf f\le\Delta$. Call an oracle that returns the exact value, gradient and Hessian together. Then the deterministic [algorithm](../../LongTails/Algorithms/PointwiseSaddle.lean) returns a last iterate with $\|\nabla f\|\le\varepsilon$ and $\nabla^2 f\succeq-\delta I$. It does so within $\lfloor 32768\,\Delta\max\{\sqrt{L_0+L_1\varepsilon}/\varepsilon^{3/2},\,(L_0/\delta+\sqrt{L_1})^2/\delta\}\rfloor+2$ calls ([setup](../../LongTails/Setups/PointwiseSaddle.lean)).

**Complexity.** Here $L_0,L_1\ge0$ with $L_0+L_1>0$ are the third-derivative growth constants, $\Delta$ is the initial gap, and $\varepsilon,\delta$ are the gradient and curvature tolerances:
$$
O\!\Big(1+\Delta\Big[\tfrac{\sqrt{L_0}}{\varepsilon^{3/2}}+\tfrac{\sqrt{L_1}}{\varepsilon}+\tfrac{L_0^2}{\delta^3}+\tfrac{L_1}{\delta}\Big]\Big).
$$
The bound has no dependence on $\|\nabla f(0)\|$. The public `valid` condition also requires $d\ge2^{252}(1+S+C+\varepsilon M/\delta)^4$, which the upper proof itself never uses. As stated, the theorem therefore covers only very high dimension.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Fang–Marumo–Takeda, [arXiv:2607.10741v1](https://arxiv.org/abs/2607.10741) (12 Jul 2026, preprint), Cor. 1 with $k_0$ from Eq. (41); same Assumption 1(a), same oracle, same $(\varepsilon,\delta)$ criterion | $O\big(\Delta[\tfrac{\sqrt{L_0}}{\varepsilon^{3/2}}+\tfrac{\sqrt{L_1}}{\varepsilon}+\tfrac{L_0^2}{\delta^3}+\tfrac{L_1}{\delta}]+\log_2^+\tfrac{\max\{\sigma_{\rm init},4L_1\|\nabla f(0)\|\}}{L_0+L_1^{3/2}\Delta}+\log^+\tfrac{L_0+L_1^{3/2}\Delta}{\sigma_{\rm init}}+1\big)$ → the same polynomial terms $+1$ | Removes the additive $\log(1+L_1\|\nabla f(0)\|/(L_0+L_1^{3/2}\Delta))$. This matters only when that log exceeds the polynomial part. Example: $L_0\to0$, $L_1=\Delta=\varepsilon=\delta=1$, $f=\tfrac c2\|x-a\|^2$ with $c\|a\|^2=2$ gives $O(1+\log c)\to O(1)$. Same order otherwise. | None. Their bound holds simultaneously for every admissible pair ("universality", §1), so letting $L_0\downarrow0$ already covers $L_0=0$. | None for information or output. Their method is parameter-free and gives a stopped iterate that the algorithm can detect. Here $L_0,L_1,\Delta,\varepsilon,\delta$ must be known. | Loses parameter-freeness. Needs an exact matrix-exponential flow, a first hitting time and an exact eigenvector; they allow inexact cubic subproblems. Huge-$d$ restriction in `valid`. |
| Cubic regularization: Nesterov–Polyak 2006 ([MP 108](https://doi.org/10.1007/s10107-006-0706-8)); Cartis–Gould–Toint, J. Complexity 28 (2012). **Special case $L_1=0$ only.** | $O(1+\Delta\sqrt{L_0}/\varepsilon^{3/2}+\Delta L_0^2/\delta^3)$ → the same | None: same order | Extends to $L_1>0$, i.e. third derivatives growing with $\|\nabla f\|$, such as $\sum_i c_i\cosh(a_i^\top x)$ mixtures. | None | Restricted to the classical class. |

**Reduction check and proof ancestry.** The bound follows from two existing pieces plus one new argument:
- Repository precursor: the stopped quadratic-model flow of [`PointwiseHessianModelFlow.result`](../../LongTails/Theorems/PointwiseHessianModelFlow.lean) (2026-11-25), which already gives a $G$-free first-order bound, run here at tolerance $\tau=\min\{\varepsilon,\delta/M\}$.
- Classical ingredient: a negative-curvature eigenstep of radius $1/(64M)$.
- New argument: the potential $2(f(0)-f)+q\,\mathbf 1\{\|\nabla f\|\le\tau\}$, together with the eigenstep's local Taylor control under the pointwise model. The repository version was introduced in commit `c9ca286b` (2026-12-19).

This extension is short and mechanical. I did not check whether FMT's own method with a known-parameter initial $\sigma$ already avoids $k_0$. Their $k_0$ comes from $\sigma_0\lesssim4L_1\|g_0\|$ (their Lemma 6), so this remains plausible but unverified. Xie et al. ([AAAI 2024](https://doi.org/10.1609/aaai.v38i14.29537), Assumption 3, Thms 4 and 6) assume a two-point local condition, use a stochastic oracle and only $(\varepsilon,\sqrt\varepsilon)$ curvature, and state no deterministic bound. They give no competing row. Cao et al. ([arXiv:2503.04712](https://arxiv.org/abs/2503.04712)) use value-based smoothness and give high-probability candidate lists, so their result is not comparable.

**Search coverage.** I searched arXiv, AAAI and the journal literature on 2026-12-19 for second-order stationarity under generalized or $(L_0,L_1)$ Hessian smoothness. I read the FMT PDF text for Cor. 1, Eq. (41) and §7. The Xie et al. appendices and the Cao et al. theorem text were only partly read. The companion note's citations of FMT agree with the paper. Its headline novelty, necessity of the $\Delta L_1/\delta$ term, belongs to the separate [lower-bound theorem](../../LongTails/Theorems/PointwiseSaddleLowerBound.lean), not to this one.

**Conclusion**

**The polynomial rate is not new; the only gain is removing a logarithmic initial-gradient term.** The strongest baseline is Fang–Marumo–Takeda's parameter-free cubic Newton method (July 2026, preprint). Their Corollary 1 already proves the same four polynomial terms under the identical pointwise assumption, oracle and $(\varepsilon,\delta)$ criterion.

| | Joint oracle calls |
|---|---|
| FMT, Cor. 1 | $\mathrm{Poly}+\log\big(1+L_1\|\nabla f(0)\|/(L_0+L_1^{3/2}\Delta)\big)$ |
| This theorem | $\mathrm{Poly}=1+\Delta\big(\tfrac{\sqrt{L_0}}{\varepsilon^{3/2}}+\tfrac{\sqrt{L_1}}{\varepsilon}+\tfrac{L_0^2}{\delta^3}+\tfrac{L_1}{\delta}\big)$ |

The comparison does prove a strict gain, but only when the initial-gradient logarithm exceeds $\mathrm{Poly}$. That happens, for example, for a steep quadratic at fixed $\Delta,\varepsilon,\delta$, where the initial gradient can be arbitrarily large. As a result, this theorem gives a finite worst-case budget over the whole class, while FMT's bound does not. The price is real: the method must know $L_0,L_1,\Delta,\varepsilon,\delta$ and computes exact flows and eigenvectors, while FMT is parameter-free and allows inexact subproblems. Covering $L_0=0$ is not a scope gain, because FMT's bound holds for every admissible $L_0>0$.

The mechanism extends the repository's own $G$-free first-order flow with a standard eigenstep. I found no earlier source for a $G$-free second-order bound, but I also did not check whether retuning FMT's initial $\sigma$ removes their $k_0$. What can be claimed is a uniform, initial-gradient-free upper bound matching FMT's polynomial terms. The pair's substantive contribution lies in the companion lower bound.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
