# Accelerated descent without a list of norms

[Theorem](AdaptiveGeometry.lean) · [Setup](../Setups/HiddenGeometry.lean) · [Algorithm](../Algorithms/AdaptiveGeometry.lean)

Can one compete with a good geometry that nobody thought to put on a list? The answer here is yes, at a price that depends on how many directions of large curvature must be learned. The method starts with a scalar metric. Every failed gradient test teaches it one rank-one correction. The same test bounds both the number of corrections and the amount by which each correction can hurt acceleration.

## Model and guarantee

Minimize a differentiable convex function $f$ on $\mathbb R^d$, starting at zero after translation. The algorithm knows $d$, a Euclidean radius $R>0$ and a target $\varepsilon>0$. A query at any point returns just its exact gradient. For a minimizer $u$ with $\|u\|_2\le R$, write

$$
D_x(v)=f(x+v)-f(x)-\langle\nabla f(x),v\rangle.
$$

Take any $\rho>0$, $P\succeq0$, $J\ge\log\det(I+P)$ and $B\ge0$ satisfying

$$
0\le 2D_x(v)\le \rho v^\top(I+P)v,\qquad
2D_x(su)\le B s^2
\quad\text{for all } x,v\in\mathbb R^d,\ s\in\mathbb R.
$$

These are analysis parameters. Neither these quantities nor $u$, any norm, function values or $f^*$ are inputs. In Lean the two-sided tangent inequalities themselves specify the exact gradient. The quadratic remainder implies differentiability with that derivative, and the supporting planes imply convexity. Coordinates use the ordinary real dot product. Every instance of [Martínez-Rubio and Orabona, Assumption 2.1](https://arxiv.org/pdf/2612.12891v1) has such witnesses by finite-dimensional norm equivalence. For example, given a Euclidean smoothness constant $L>0$, take $\rho=L$, $P=0$, $J=0$, $B=LR^2$. No strong convexity, twice differentiability, low-rank Hessian or fixed eigenbasis for the Hessians is required.

The output of the last completed epoch has objective gap at most $\varepsilon$ after

$$
8\left\lceil 8J+16\sqrt{\frac{\rho R^2+JB}{\varepsilon}}\right\rceil
$$

gradient calls, including rejected trials and all restarts. This is a deterministic guarantee under the template's almost-sure success criterion. The budget is an external sufficient running time. There is no claim that the method recognizes success. All witnesses give bounds on the same run. In particular the Euclidean accelerated bound remains available. A loose $R$ can hurt through $\rho R^2$.

## The benchmark over all norms

Let $L_N$ denote any smoothness constant in norm $N$ as in Assumption 2.1. Setting $v=su$ gives $B=L_N N(u)^2$ immediately, as checked in [directional_of_norm](../Proofs/AdaptiveGeometrySecant.lean). This works simultaneously for every norm, without a regularizer for each.

In fact the least directional $B$ equals the infimum of $L_N N(u)^2$, even restricting the infimum to ellipsoidal norms. Here is the converse argument. If $u\ne0$, write $v=tu+w$, $w\perp u$. For $0<\theta<1$, convexity of $D_x$ and Euclidean smoothness give

$$
2D_x(v)\le 2\theta D_x(tu/\theta)+2(1-\theta)D_x(w/(1-\theta))
\le \frac{B+\delta}{\theta}t^2 + \frac{L}{1-\theta}\|w\|_2^2.
$$

For each $\delta>0$ the right side is a squared ellipsoidal norm with smoothness constant one. Let $\theta$ increase to one and $\delta$ decrease to zero. If $u=0$ both benchmarks vanish. The infimum need not be attained. The guarantee concerns optimization error, without recovering an optimal norm or estimating its global smoothness.

The second, independent choice is the spectral scale. For any global quadratic upper model $H$ with eigenvalues $h_i$, choose $P$ with eigenvalues $(h_i/\rho-1)_+$ in that basis. Then $J=\sum_{h_i>\rho}\log(h_i/\rho)$ suffices. One can trade a larger bulk scale $\rho$ for fewer exceptional directions. This choice, including the basis, is made in the analysis. For example, a generalized linear objective with bounded scalar loss curvatures has a weighted feature Gram matrix as an upper model. A small set of large, correlated features can increase its largest eigenvalue while barely affecting curvature along $u$.

## How the two gradient calls pay for learning

An epoch of $T$ trials starts with $F=\sigma I$, $\sigma=\varepsilon T^2/(256R^2)$, $G=y=0$. After $t$ accepted steps set $A=t(t+1)/32$, $a=(t+1)/16$ and $A'=A+a$. Query

$$
x=(Ay-aF^{-1}G)/A',\quad g=\nabla f(x),\quad
v=F^{-1}g,\quad w=x-v/8,\quad h=\nabla f(w).
$$

If $2h^\top v\ge g^\top v$, accept $y\gets w$, $G\gets G+ag$ and increment $t$. The tangent at $w$ certifies $f(w)\le f(x)-g^\top v/16$. Since $a^2\le A'/8$, the [accelerated energy](../Proofs/AdaptiveGeometryEnergy.lean)

$$
E=2A(f(y)-f(u))+(G+Fu)^\top F^{-1}(G+Fu)
$$

does not increase. Otherwise put $r=g-h$, $q=r^\top F^{-1}r$, and change only $F\gets F+rr^\top/q$. The failed test and Cauchy–Schwarz give $q>4r^\top(x-w)>0$.

Two different consequences of smoothness now matter. Adding tangent inequalities at opposite displacements gives
$(r^\top u)^2\le B r^\top(x-w)$ and $r^\top M^{-1}r\le r^\top(x-w)$ for any positive definite upper model $M$. The first bounds the increase of $E$ by $B/4$ because the inverse metric decreases. For the second, once $\sigma\ge\rho$, take **the moving upper model** $M=F+\sigma P$. The correction doubles $\det F$ while multiplying $\det M$ by at most $5/4$. Thus

$$
V=\log\det(F+\sigma P)-\log\det F
$$

starts at most $J$, stays nonnegative, and drops by at least $1/4$ per rejection. The subtraction removes the ambient dimension from the count. A bound on $\det F$ alone would charge the bulk directions as well. Consequently at most $4J$ trials fail and $E+BV$ never increases. See the [secant](../Proofs/AdaptiveGeometrySecant.lean), [determinant](../Proofs/AdaptiveGeometryMetric.lean) and [joint invariant](../Proofs/AdaptiveGeometryProgress.lean) proofs.

Epoch lengths double from one. With $N$ the ceiling in the budget, $T\ge N$ ensures $\sigma\ge\rho$, at least $T/2$ acceptances, and $E\le\sigma R^2+BJ\le\varepsilon T^2/128$. This suffices by the definition of $A$. After $4N$ trials the last completed epoch has length at least $N$. The [epoch proof](../Proofs/AdaptiveGeometryEpoch.lean) and [execution proof](../Proofs/AdaptiveGeometryExecution.lean) apply to the actual two-call state machine. Keeping the inverse by a rank-one update permits dense $O(d^2)$ arithmetic and storage per trial in exact arithmetic.

## What improves

[The Radiant Dissent of Gradient Descent Methods, v1, Theorem 5.1 and Appendix E](https://arxiv.org/pdf/2612.12891v1) uses a supplied list of $k$ geometries with comparison radii, optimistic learners and rollback. With $T$ accepted steps it uses $\widetilde O(T+k)$ gradients and gives a weighted-average gap of order $C_{\max}^2\min_i(L_i N_i(u)^2+\widetilde\delta_i)/T^2$ up to logarithms, where $C_i$ reflects the regularizer and $\widetilde\delta_i=k\delta+C_i^2 D_0^2/L_i$ is initialization overhead. Its Proposition 3.1 instead uses sublevel diameters and gives an unaccelerated rate with $T$ gradients and at most $T+1+\sum_i \lceil\max(0,\log_2(L_i/L_i^\ell))\rceil$ function evaluations for initial estimates $L_i^\ell$. Here the learned metric can rotate outside any supplied family. There is no per-geometry initialization, radius guess or enumeration cost. We pay two gradients per trial, use the target accuracy for tuning, and incur $J$ additively and $JB$ in the accelerated term. A short list already including a favorable norm can be much better.

**Separation from any fixed list.** Fix an $(r+1)$-dimensional subspace $W$ in ambient dimension $d\ge r+1$. For each of any $k$ predeclared norms $N$, take a Euclidean unit vector $z_N$ in $W$ minimizing $N$ on its unit sphere. There exists a Euclidean unit $u\in W$ with $|\langle z_N,u\rangle|\le\sqrt{3}/2$ for all $N$ whenever $2k\exp(-3(r+1)/8)<1$. Indeed take independent random signs divided by $\sqrt{r+1}$ in an orthonormal basis of $W$. The scalar product has moment generating function bounded by $\exp(t^2/(2(r+1)))$ using $\cosh s\le\exp(s^2/2)$. The two tails and a union bound give the claim.

Choose an orthonormal basis $v_1,\ldots,v_r$ of $V=W\cap u^\perp$. For the Huber loss $h(t)=t^2/2$ on $[-1,1]$ and $|t|-1/2$ outside, consider the robust regression objectives

$$
f(x)=\sum_j c_j h(a_j^\top(x-u))+\kappa\sum_{i=1}^r h(v_i^\top(x-u)),\qquad
c_j>0,\quad I/4\preceq\sum_j c_j a_j a_j^\top\preceq I .
$$

The first group can contain dense, nonorthogonal features mixing $V$ with its complement, for example a scaled orthonormal basis plus additional dense features with total squared weighted length below $1/2$. The Hessian can jump and rotate as features saturate. The coefficient $\kappa$ represents a high-weight group of observations. The gradients are globally Lipschitz but there is no global strong convexity. Curvature along the solution displacement from zero ignores this group. In fact $R=\rho=B=1$, $P=\kappa\Pi_V$, $J=r\log(1+\kappa)$ suffice by the scalar smoothness of $h$. At the minimizer, curvature along $z_N$ is at least $\kappa\|\Pi_V z_N\|_2^2\ge\kappa/4$. Since $N(z_N)\le N(u)$, **every listed benchmark** satisfies $L_N N(u)^2\ge\kappa/4$.

Thus even ignoring every overhead of list adaptation, the ideal listed accelerated scale is at least $\sqrt{\kappa/\varepsilon}/2$. The new total cost is smaller in order when $1+J=o(\kappa)$ and $\varepsilon J^2=o(\kappa)$. With $r=\lfloor d^{1/3}\rfloor$, $\kappa=d^2$, $\varepsilon=d^{-1/3}$ the comparison is $O(d^{1/3}\log d)$ versus an ideal listed scale of at least order $d^{7/6}$. This separates guarantees, without any lower bound on an algorithm's actual performance. In particular, supplying the right ellipsoid after seeing the instance would change the comparison. The theorem is the Lean result. The infimum interpretation and this family are mathematical consequences explained here.

## Other baselines and limits

* [Bubeck, Theorems 2.1 and 3.19](https://arxiv.org/pdf/1405.4980) give the center-of-gravity and Euclidean acceleration benchmarks. On the radius ball the range is at most $2LR^2$ by smoothness at the minimizer. Even granting values for best-point selection, the former costs $O(d\log(2+LR^2/\varepsilon))$ queries of each kind. Acceleration costs $O(1+\sqrt{LR^2/\varepsilon})$ gradients. Both bounds are larger in the displayed regime. Cutting planes can win at very high precision. Regularizing by $\varepsilon\|x\|^2/(2R^2)$ still leaves Euclidean condition number of order $1+LR^2/\varepsilon$ in the example. A change of coordinates using the unknown model is unavailable.
* [Kunstner et al., Theorems 1.1 and 5.3](https://arxiv.org/pdf/2306.02527v1) learn diagonal step sizes under strong convexity with a dimension-dependent competitive factor and backtracking count. [Gao et al., Theorem 6.6](https://arxiv.org/pdf/2505.23081v2) compare with matrix feedback on a trajectory, with an unaccelerated general convex bound. [Chu et al., Theorem 4.2](https://arxiv.org/pdf/2502.11229v2) retain a Euclidean accelerated term and use an AGD warm start. The directional benchmark makes no assumption of favorable trajectory feedback.
* A known basis is a substantial advantage. For instance, summing block regret terms $\|u_i\|\sqrt{S_i}$ with squared residual sums $S_i$ gives at most $\sqrt{(\sum_i w_i\|u_i\|^2)(\sum_i S_i/w_i)}$ for every positive diagonal scaling, by Cauchy–Schwarz. This argument with the learners of Radiant Dissent does not select an unknown rotation. [Kovalev, ICLR 2026, Assumption 4 and Theorem 2](https://proceedings.iclr.cc/paper_files/paper/2026/file/928170bcb050fe64a63fe781b82265aa-Paper-Conference.pdf) require commutation for acceleration. [Accelerated Leon, Theorem 5](https://arxiv.org/pdf/2604.02505v1) handles noncommuting structure, with a trace-normalized smoothness model and radius in the associated constraint norm. For a full left metric on a single column, the noiseless smooth scale is $\mathrm{tr}(H)R^2$, which includes the large eigenvalues irrespective of displacement.
* [Liu et al., Theorems 10 and 12](https://arxiv.org/pdf/2312.03218v1) give a sharper spectral tradeoff for quadratics, up to logs, with an additive count of large eigenvalues. Their nonlinear result uses a Lipschitz Hessian and a sublevel diameter. [Mokhtari and Patitucci, Assumption 2.1](https://arxiv.org/pdf/2610.40608v1) also require Hessian Lipschitzness. A quadratic subspace calculation cannot handle the switching curvature in the Huber family. Even a nested scheme that knew $V$ and spent order $r$ queries per outer accelerated step would pay order $r\sqrt{\rho R^2/\varepsilon}$ before logarithms. The new bound can improve this product when $B$ is small. It does not settle whether the $JB$ term is necessary or give the quadratic spectral rate in general.

The comparison covers the cited primary results and searches through December 15, 2026. Radiant Dissent was available as a recent preprint. No claim of exhaustive priority, optimality or uniform dominance is intended.
