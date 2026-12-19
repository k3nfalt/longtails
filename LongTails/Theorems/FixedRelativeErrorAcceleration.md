# Polynomial acceleration with fixed adversarial relative gradient error

How much acceleration survives when a gradient instrument has a fixed precision and repeated measurements can have the same bias? For sufficiently small **constant** relative error, the [theorem](FixedRelativeErrorAcceleration.lean) gives a worst-case number of gradient calls strictly sublinear in $T=LR^2/\varepsilon$. For example, at $\alpha=0.01$ the exponent is below $0.926$, and at $\alpha=0.001$ it is below $0.757$. This is an asymptotic result with large constants. The exponent tends to $1/2$ as the fixed tolerance tends to zero.

## Problem and guarantee

We reuse the entire [relative-error smooth convex setup](../Setups/RelativeErrorSmoothConvex.lean). On a real Hilbert space, $f$ is differentiable and for every $x,y$,

$$
0\le f(y)-f(x)-\langle \nabla f(x),y-x\rangle\le L\|y-x\|^2/2.
$$

A global minimizer $x_\star$ lies within $R$ of $x_0$. The algorithm knows the start $x_0$ and the parameters $L>0$, $R\ge0$, $\varepsilon>0$ and $0\le\alpha<1$. One call at $y$ returns just $v$ with $\|v-\nabla f(y)\|\le\alpha\|\nabla f(y)\|$. This holds for every history, point and seed. The bias can vary discontinuously. Neither function values nor exact proximal points are available. There is no restriction on the algorithm family.

This includes arbitrary finite dimensions and interacting nonlinear objectives. For instance, take $f(x)=\sum_j\log\cosh(a_j^\top x-b_j)$ with dense full-column-rank row matrix $A$. The function is coercive, and its Hessian is $A^\top\operatorname{diag}(\operatorname{sech}^2(Ax-b))A$. Thus $L=\|A\|_{\rm op}^2$ suffices, while curvature vanishes along generic rays. There is no separate dimension cost.

The [algorithm](../Algorithms/GradedEnvelope.lean) returns a single point with $f(x_{\rm out})-f(x_\star)\le\varepsilon$ for every realization, hence almost surely under the template execution law. Put $U=T/(1-\alpha)$ and $N=7\sqrt U+11\alpha^2 U$. For $0<\alpha\le1/16$, put

$$
B=\frac1{32\alpha^2},\qquad d=\left\lceil\frac{\log(2+T)}{2\log B}\right\rceil,
\qquad b=(2+T)^{1/(2d)}.
$$

The public budget is
$$
\left\lceil\min\left\{N,\ 2\sqrt{2+T}\left[46+15\frac{\log(2+T)}{2d}\right]^d\right\}\right\rceil.
$$
Outside this range it is $\lceil N\rceil$. When the integer budget covers $N$, we run the [existing damped method](AcceleratedRelativeErrorConvex.lean) for that budget. This includes exact gradients and the zero-call case $R=0$. Otherwise we return the final primal point after descending through $d$ approximate proximal solves.

Since $b\le B$ and $d\le1+\log(2+T)/(2\log B)$, the recursive branch costs at most $\lceil2(46+15\log B)(2+T)^{p(B)}\rceil$, where

$$
p(B)=\frac12+\frac{\log(46+15\log B)}{2\log B}.
$$

For each fixed $B$ in this range with $B>46+15\log B$, this is a polynomial improvement over a linear dependence on $T$. The fixed-precision range is small and the crossover can be very late. For varying $\alpha$ the exact rounded budget matters. In particular, if $\alpha\to0$ as $T\to\infty$, the bound is $T^{1/2+o(1)}$ or better in exponent, since on the positive-error subsequence $d=o(\log T)$ and $d\log(1+\log(2+T)/(2d))=o(\log T)$. At zero error the fallback gives the square-root bound directly. No uniform square-root bound at positive error or practical speedup is claimed.

## How the recursion avoids accumulating bias

Let $f_0=f$ and let $f_{i+1}$ be the Moreau envelope of $f_i$ with quadratic coefficient $\mu=L/b^{2(i+1)}$. Its gradient at $c$ is $u=\mu(c-p)=\nabla f_i(p)$ for the exact proximal point $p$. These objects occur only in the proof. A request at level $i+1$ with slack $0<e\le1$ must produce a vector with squared error at most $a(1+e)\|u\|^2$, where $a=1/(32b)\ge\alpha^2$. At level zero a physical reply suffices.

Set $\rho=(1-a)\mu$, $\theta=1/(2b)$, and start $t=w=0$. The variables are scaled displacements from $c$. For a lower-level reply $v$ at $c-y/\rho$ use

$$
y=(1-\theta)t+\theta w,\qquad
w'=(1-\theta)w+\theta v,\qquad
t'=(1-\theta)t+\theta w'.
$$

The public algorithm is `selectedOutput`. The simulated gradient is the last $w$. The recovery solve uses the last $t$ instead. Two features are essential.

**Cancellation in one step.** Define $\phi(t)=\rho[f_i(c-t/\rho)-f_i(p)]+\langle u,t-(1-a)u\rangle$ and $V=2\phi(t)+\|w-u\|^2$. Convexity makes $\phi$ nonnegative with minimum at $(1-a)u$. Write $G=\nabla f_i(c-y/\rho)-u$, $\eta=v-u-G$, $Q=b^2/(1-a)$. The [energy identities](../Proofs/GradedEnvelopeEnergy.lean) and [one-step proof](../Proofs/GradedEnvelopeStep.lean) give

$$
V'-(1-\theta)V\le
\theta(\|\eta\|^2-2a\langle G,u\rangle)
-\theta\|v-w'-G\|^2-(1-\theta-Q\theta^2)\|w'-w\|^2.
$$

The displacement between $(1-a)u$ and $u$ cancels the leading cross term in $a(1+\delta)\|u+G\|^2$ for child slack $\delta$. The remainder is at most $a(1+2\delta)\|u\|^2+3a\|G\|^2$. The two negative squares absorb the gradient term using $Q\theta^2\le9/32$, $\theta\le1/2$, $\theta G=(1-\theta)(w'-w)-\theta(v-w'-G)$ and $16a=\theta$. This gives a limiting squared error coefficient exactly $a$ as $\delta$ decreases. A fixed multiplicative loss at every level would preclude arbitrarily deep recursion.

**Pay for precision only near the end.** Use $n=\lceil5b\log(128b^3/e)\rceil$ steps. With $j+1$ steps left, set $H_j=e(1+\theta/2)^j$ and request $\delta_j=\min(1,H_j/4)$. With $j$ steps left the [invariant](../Proofs/GradedEnvelopeSolve.lean) bounds $V$ by $a(1+H_j)\|u\|^2$ and $\|t-u\|^2$ by $a(1+2H_j)\|u\|^2$. The estimates include $u=0$. The induction uses $(1-\theta)(1+\theta/2)+\theta/2\le1$ and convexity of squared distance for the $t$ update. At the end $\phi(t)\le a\|u\|^2$ and $\|t-u\|\le\|u\|/3$. Thus $\rho(f_i(c-t/\rho)-f_i(p))\le (a+1/3)\|u\|^2\le(1-a)\|u\|^2/2$. This gives [direct recovery](../Proofs/GradedEnvelopeGeometry.lean) $f_i(c-t/\rho)\le f_{i+1}(c)$. The coarsest envelope at $x_0$ is within $LR^2/(2b^{2d})$ of the optimum. Descending costs no multiplicative accuracy loss.

The [work recurrence](../Proofs/GradedEnvelopeParameters.lean) uses $\sum_{j<n}1/\delta_j\le n+4(1+4b)/e\le M/e$, $M=b(46+15\log b)$. The estimate uses $e\log(128 b^3/e)\le\log(128 b^3)$ and $\log 128<5$. Thus level $i$ costs at most $M^i/e$ physical queries. Scheduling all children at the tightest precision would lose this summability. Including every descending solve costs at most $2M^d$. The [execution proof](../Proofs/GradedEnvelopeConvergence.lean) tracks the physical reply index through every nested call. Unused calls in the public budget query $x_0$ and preserve the finished output. The [budget calculation](../Proofs/GradedEnvelopeBudget.lean) factors out $b^d=\sqrt{2+T}$.

## Prior results and novelty boundary

The research question is whether any polynomial acceleration remains possible at fixed relative error on general smooth convex objectives. The class, gradient access and gap criterion follow [Vasin and Gasnikov, March 2026 preprint v1](https://arxiv.org/abs/2603.12376v1), equations (2), (3), (7) and (10). The relative error can arise, for instance, from transmitting an otherwise exact gradient with each coordinate rounded to relative precision $\alpha$ within the normal numerical range. Squaring and summing gives precisely the norm bound. The analysis assumes exact arithmetic between oracle calls. It does not model rounding every internal operation.

* [Intermediate Gradient Methods, v1](https://arxiv.org/abs/2310.00506v1), Theorem 3.1, equation (10), retains a term of order $\alpha^2 LR^2$. Vasin and Gasnikov's March Theorems 7.2 and 9.3 give $O(T^{1-\gamma}\log T)$ when $\alpha$ is at most a specified constant times $T^{-\gamma}$, $0\le\gamma\le1/2$. Taking fixed $\gamma>0$ excludes every fixed positive tolerance as $T$ grows.
* [Gaucher, Dieuleveut and Hendrikx, NeurIPS 2026](https://openreview.net/forum?id=wx2qpHOXO8), [v2](https://arxiv.org/abs/2602.03329v2), Definition 2.5 and Corollary 4.2, permit a squared relative coefficient below $1/\sqrt\kappa$ for accelerated strongly convex convergence. At zero additive error this requires our norm tolerance below $\kappa^{-1/4}$. [Vasin, Tyurin and Gasnikov, v1](https://arxiv.org/abs/2610.24863v1), Theorems 3.1–3.3 and Remark 3.1, have an inverse exponential rate scaling as $\max(\sqrt\kappa,9\alpha^2\kappa)$ for the strongly convex comparison, with adaptive function checks. Ordinary quadratic regularization at scale $\varepsilon/R^2$ gives $\kappa$ of order $T$ and an extra additive error from gradient cancellation. Even ignoring that error, the fixed-$\alpha$ linear term persists. Repeated identical biased answers defeat averaging, and magnitude clipping cannot correct an unknown angular bias.
* The [single-level result](AcceleratedRelativeErrorConvex.md) gives the fallback used here, also documented in [LongTails v1](https://arxiv.org/abs/2611.13872v1), Table 18. The [two-level result](TwoLevelRelativeErrorConvex.md) improves the small-error tradeoff to $O((\alpha^{-2}+\sqrt T+\alpha^4 T)\log(1/\alpha))$ on its stated range. This is still linear for fixed positive $\alpha$. Changing the scale ratio $s$ in the same two-level accelerated estimates leaves the product of the inner $\alpha^2 s$ and outer $\alpha^2 T/s$ costs proportional to $\alpha^4 T$ before the inner logarithm. It may have a better finite budget. The [near-accelerated recursive result](NearAcceleratedPolylogPrecisionRelativeErrorConvex.md) reaches $T^{1/2+o(1)}$ under inverse-twelfth-power logarithmic precision. Its [energy proof](../Proofs/SharpDistanceEnergy.lean) needs $14\theta/3\le\tau$ and $\beta^2\le\tau\theta/2$ for a transfer with slack $\tau$. For $\tau=O(1/d)$, retuning still forces $\beta=O(1/d)$. Even with varying slacks, a fixed positive lower bound on $\beta$ forces every certified transfer factor $1+2\tau$ to stay bounded away from one. The cancellation above and the variable-precision work bound jointly allow unbounded depth with fixed tolerance. The Moreau hierarchy itself is prior work.

An apparent obstruction is Theorem 10.2 of the March preprint. Appendix G derives it via Theorem G.3, which invokes a lower bound for a larger class of inexact oracles after embedding absolute gradient errors in that class. Such inclusion does not realize the larger class's hard replies with absolute gradient errors. The authors identify this problem in [Vasin and Gasnikov, November 2026 preprint v1](https://arxiv.org/abs/2611.38643v1), Remark 2.1. Our finite-horizon bound rules out the intended linear barrier for fixed small positive errors in this model. It concerns a requested output accuracy, with no simultaneous guarantee for every intermediate query.

The November paper's Theorem 4.1 and Remark 4.2 instead give a lower exponent $\pi/(2(\pi-\arcsin\alpha))$ for linear-span methods using a quadratic and a fixed affine perturbation. Our displacements and queries lie in the span generated by previous replies relative to $x_0$, although the setup permits unrestricted algorithms. At $\alpha=10^{-3}$ the lower exponent is about $0.50016$, leaving a substantial gap to $0.75627$. The result establishes a change of polynomial order without settling optimality. The case for ICML oral consideration rests on resolving the qualitative fixed-precision question for the established nonlinear class, with an explicit tradeoff and a proof that handles adaptive bias at every physical call. The unresolved lower-bound gap and the large constants limit that claim.

The literature check through 12 December 2026 UTC covered ICML, ICLR and NeurIPS 2025 and 2026 program lists, recent arXiv submissions and revisions and earlier cited work. The versioned preprints above are compared as manuscripts. The [ICML 2024 Hallak–Levy proceedings entry](https://proceedings.mlr.press/v235/hallak24a.html) also documents constrained relative-error optimization. Its proceedings-host PDF path was inaccessible in this check. No quantitative comparison relies on that paper.
