# How much relative error rules out dimension-independent root finding?

For every valid [public input](../../LongTails/Setups/RelativeQuasiStrongMonotone.lean), [RelativeQuasiStrongMonotoneLowerBound.result](../../LongTails/Theorems/RelativeQuasiStrongMonotoneLowerBound.lean) defeats every [randomized adaptive algorithm](../../LongTails/Template.lean) at each budget from zero through the floor below, with an [instance fixed before the seed](../../LongTails/Proofs/RelativeMintyLowerBound.lean) that may depend on algorithm and budget.

$$
N_{\rm necessary}\ge 1+\left\lfloor (d\alpha^2)^{1/3}/128\right\rfloor,
\quad 0<\alpha<1,\quad \alpha^2 L\ge2048\mu>0,\quad
0<\varepsilon\le R/4,\quad d\alpha^2\ge262144.
$$

On $\mathbb R^d$, globally $L$-Lipschitz $F$ has $F(z)=0$, $\|x_0-z\|\le R$ and $\langle F(x),x-z\rangle\ge\mu\|x-z\|^2$. Each unrestricted probe returns only the same map $G(x)$ with $\|G-F\|\le\alpha\|F\|$ pointwise. Any output must have integrable squared distance and $\mathbb E\|\hat x-z\|^2\le\varepsilon^2$ under execution. The floor is zero until $d\alpha^2=128^3$.

### Necessary vector calls

Earlier hard subclasses give lower bounds for the full problem with the indicated algorithm restrictions. The new bound need not hold on either subclass.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| [Chen et al., preprint v1, Nov 24 2026, Thm 1.7, §6.4](https://arxiv.org/pdf/2611.31955v1), exact normal systems, $\varepsilon\le\mu R/(8L)$ | $\Omega(\min\{\sqrt d,(L/\mu)\log(\mu R/(L\varepsilon))\})$ → $\Omega((d\alpha^2)^{1/3})$ | Stronger when $d\alpha^2\gg[(L/\mu)\log(\mu R/(L\varepsilon))]^3$ | None | None for measurable adaptive solvers | Prior reduction uses exact replies and measurable algorithms. Lean loses precision dependence. |
| [Vasin–Gasnikov, preprint v1, Nov 28 2026, Thm 4.1, (8)](https://arxiv.org/pdf/2611.38643v1), perturbed quadratic gradients | $\Omega(\min\{d,[(1+\alpha)L/((1-\alpha)\mu)]^{\pi/[2(\pi-\arcsin\alpha)]}\log(R/\varepsilon)\})$ → $\Omega((d\alpha^2)^{1/3})$ | Stronger when $(d\alpha^2)^{1/3}\gg[(1+\alpha)L/((1-\alpha)\mu)]^{\pi/[2(\pi-\arcsin\alpha)]}\log(R/\varepsilon)$ | None | Span queries and output → arbitrary probes and output | Prior bound can reach order $d$ as $\alpha\uparrow1$, only for span methods. |

For Chen, realify a normal matrix with spectrum in the disk of diameter $[\mu,L]$, pad with $\mu I$, and translate by $x_0$. Thus the symmetric part dominates $\mu I$ and the norm is at most $L$. Scale the known right side to norm $\mu R$. One matvec simulates one affine reply. Markov gives relative residual $2L\varepsilon/(\mu R)$ with probability at least $3/4$. The degree-$t$ filter norm is at least $((L-\mu)/(L+\mu))^t$ by maximum modulus applied to the reversed disk polynomial. Section 6.4 needs only $O(t^2)$ dimensions. Vasin–Gasnikov use $2(t+1)$ dimensions and a pathwise geometric distance bound, so padding and taking logs give row two.

[EuclideanWeakMintyLowerBound.result](../../LongTails/Theorems/EuclideanWeakMintyLowerBound.lean) (Nov 17 2026) only requires weak Minty alignment and tests exact residual. Adding $\mu(x-z)$ requires knowing the hidden root. Here [thresholded rotations](../../LongTails/Proofs/RelativeMintyField.lean) maintain alignment while masking the root, and radial growth hides it from distant probes. [Finite prefix averaging](../../LongTails/Proofs/FinitePrefixExpectation.lean) counts the final guess too. For $n$ calls, at least half the coordinate injections per seed keep unseen coordinates in normalized units at most $1/\sqrt{n+1}$ on nearby probes and force distance at least $R/2$. Integrating the finite sum needs only loss integrability.

[Rubinstein, FOCS 2016, full Cor. 4.4](https://arxiv.org/pdf/1606.04550) and [Attias et al., preprint v2, Nov 9 2026, Thm 5.1](https://arxiv.org/pdf/2501.10884v2) give exponential Brouwer hardness. Ball rescaling alone supplies no positive root alignment. The [companion](../../LongTails/Theorems/RelativeQuasiStrongMonotoneLowerBound.md)'s additional hidden sign direction and tapered residual suggest exponential hardness for measurable solvers at a potentially larger threshold, outside Lean and introduced alongside it.

Search on 2026-12-13 UTC covered repository history (introduction `0c442d8a`, same day), arXiv, ICML, ICLR, NeurIPS and journal sources on relative errors, spectral and fixed-point hardness. [Krivchenko (2026)](https://journals.rcsi.science/0132-3474/article/view/466350) was abstract-only.

### Conclusion

**Yes, the lower bound rules out dimension-independent complexity above the known tolerance scale.** [Vasin et al., preprint v3, Dec 9 2025, Assumptions 14–15, Theorem 16 and Appendix C](https://arxiv.org/pdf/2503.06628v3) give extragradient with step $1/(cL)$ and two calls per iteration for suitable universal $b,c$. Their Theorems 9 and 11 concern particular saddle updates.

$$
\alpha\le b\sqrt{\mu/L}:\quad O((L/\mu)\log(R/\varepsilon))\text{ calls suffice},
\qquad
\alpha\ge\sqrt{2048\mu/L}:\quad \Omega((d\alpha^2)^{1/3})\text{ are necessary}.
$$

Fix $\alpha=1/2$, $L/\mu=8192$ and $\varepsilon=R/4$. Even this coarse target becomes arbitrarily expensive as dimension grows. Conversely, at the same conditioning and $\varepsilon=Re^{-\sqrt d}$, the Chen reduction gives $\Omega(\sqrt d)$ against the selected cube root.

The Lean bound leaves a wide gap in dimension. Minimizing reply norm on a radius-$R$ ball net of mesh $(1-\alpha)\mu\varepsilon/((1+\alpha)L)$ suffices by the two distance bounds on reply norm, but costs exponentially many calls in dimension. The evidence supports an all-algorithm threshold up to constants for nonlinear equations, with priority subject to the search limits above.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**

**Confidence: medium**
