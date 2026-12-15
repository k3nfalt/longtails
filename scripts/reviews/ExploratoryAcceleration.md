# Exploratory acceleration with a partially known geometry

[ExploratoryAcceleration.result](../../LongTails/Theorems/ExploratoryAcceleration.lean) proves that for every [admissible instance](../../LongTails/Setups/AdaptiveNormMixture.lean) and every seed, the [exact-gradient algorithm](../../LongTails/Algorithms/ExploratoryAcceleration.lean) returns the last completed epoch’s point (initially zero) with $f(y)-f(U)\le\varepsilon$.

In any finite dimension, the public inputs are $R,\varepsilon>0$ and $k\ge1$ norms $N_i$ with continuous 1-strongly convex unit-ball regularizers valued in $[0,c_i]$, zero at zero. For all $x,v,i$, convex differentiable $f$ satisfies
$0\le 2D_x(v)=2(f(x+v)-f(x)-\nabla f(x)^\top v)\le L_iN_i(v)^2$, $L_i>0$.
A minimizer splits as $U=u+\sum_i z_i$, $N_i(z_i)\le r_i$. Unless $u=0$, require $\|u\|_2\le R$ and, for some $P\succeq0$, all $x,v,s$,
$$
\log\det(I+P)\le J,\qquad 2D_x(v)\le\rho v^\top(I+P)v,\qquad 2D_x(su)\le Bs^2.
$$
The split and bounds are hidden, with $\rho,B,J\ge0$ (all can vanish for $u=0$). Writing $a_i=N_i^*(\nabla f(0))$, the external gradient budget is
$$
O\!\left(
1+J+\frac{\sum_i r_i\sqrt{(1+\log k+c_i)L_i}+\sqrt{\rho R^2+(1+J)B}}{\sqrt\varepsilon}
+\sum_i\log\!\left(1+\frac{\sqrt{L_i}}{a_i}
\left[\sum_j r_j\sqrt{(1+\log k+c_j)L_j}+\sqrt{\rho R^2+(1+J)B}+J\sqrt\varepsilon\right]\right)
\right).
$$
A zero initial gradient keeps output zero and cancels the logs by Lean convention. [Execution](../../LongTails/Proofs/ExploratoryExecution.lean) counts one initial query then two per trial, including retries, across doubling epochs $T=1,2,4,\ldots$ with scale $\varepsilon T^2/2048$. Exact ball solves and matrix arithmetic are uncharged. There is no stopping certificate.

## Common test and total gradient counts

Use the [note’s distance example](../../LongTails/Theorems/ExploratoryAcceleration.md) with even $n=\varepsilon^{-1/4}\to\infty$, $d=n^4$, $R=2$. For a half-dimensional subspace $E$, take unit $e\in E$ and orthonormal $w,v_1,\ldots,v_n\in E^\perp$. Set $U=e+w/\sqrt n$, $C=\operatorname{conv}(\text{unit ball in }E\cup\{U\})$. With unit-threshold Huber loss $h$,
$$
f(x)=\tfrac14\operatorname{dist}(x,C)^2+\tfrac1{16}h((w+v_1)^\top(x-U))+(n^8-1)\sum_j h(v_j^\top(x-U)).
$$
The middle term singles out $U$ on $C$. Firm nonexpansiveness and scalar 1-smoothness bound the first two curvatures together by $5I/8$. Thus $P=(n^8-1)\Pi_{\mathrm{span}(v_j)}$, $\rho=L_1=r_1=1$, $J=8n\log n$, $u=w/\sqrt n$, $B=1/n$ work for the sole norm $N^2=\|\Pi_E x\|^2+n^8\|\Pi_{E^\perp}x\|^2$ with prox $N^2/2$, $c_1=1/2$. Here $a_1=\sqrt2/(16n^{9/2})$, giving an additive $O(\log n)$ list correction in the budget.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| [AdaptiveGeometry.result](https://github.com/k3nfalt/longtails/blob/612c8eff0622b7643dd4767f7159ae8f3c49fbe2/LongTails/Theorems/AdaptiveGeometry.lean), Dec 15 2026, 14:22 UTC, whole-radius overlap | $\varepsilon^{-5/8}\sqrt{\log(1/\varepsilon)}\to\varepsilon^{-1/2}\sqrt{\log(1/\varepsilon)}$ | Factor $\varepsilon^{-1/8}$ as above | Whole minimizer radius → residual radius | None on overlap | Requires supplied geometry and pays list logs |
| [Martínez-Rubio & Orabona, preprint v1, Dec 8 2026, Thm 5.1, App E](https://arxiv.org/pdf/2612.12891v1), supplied radius | $\varepsilon^{-11/8}\log(1/\varepsilon)\to\varepsilon^{-1/2}\sqrt{\log(1/\varepsilon)}$ | Factor $\varepsilon^{-7/8}\sqrt{\log(1/\varepsilon)}$ for tuning below | None for objectives | Listed radius → unknown | Requires target accuracy in updates, epoch point replaces weighted average |
| [Bubeck, 2015 monograph, Thm 3.19](https://arxiv.org/pdf/1405.4980v2), known listed smoothness | $\varepsilon^{-11/8}\to\varepsilon^{-1/2}\sqrt{\log(1/\varepsilon)}$ | Factor $\varepsilon^{-7/8}/\sqrt{\log(1/\varepsilon)}$ | None | Known $L_1$ → unknown | Terminal AGD point → epoch point |

Indeed $N(U)^2=1+n^7$, and whitening the listed norm costs one gradient per AGD step. For Radiant Dissent give radius $2n^4$, $\delta=D_0=1$. Equation (33) gives $O(\log n)$ doublings plus initialization, and (2), Appendix D and (25) give inverse step $O(\log^2 n)$ at polynomial horizons, so $O(n^{11/2}\log n)$ accepted steps suffice.

AdaptiveGeometry charges $1+J+\sqrt{(\rho R^2+JB)/\varepsilon}$ with $B$ now for $U$, hence $B=\Theta(1)$ by boundedness of $C$ along long rays and the upper model. Taking $\rho\ge n^2$ already costs order $n^3$ or more, otherwise local steep curvature forces $J\ge n\log((n^8-1)/\rho)$.

Even for any one predetermined metric $Q\succ0$, choose $w$ maximizing $w^\top Qw=m$ on the unit sphere in $E^\perp$, signed so $U^\top QU\ge m/n$. Then $\rho m\ge n^3$ costs at least order $n^3$ calls in the bound. Otherwise $n$ generalized eigenvalues are at least $(n^8-1)/m$ by restriction to the steep span, forcing $J=\Omega(n\log n)$.

Lifting to $f(z+u)$ preserves whole-direction curvature, and queries confined to $E$ cannot distinguish $\pm e$ since projection there reduces to ball projection. [Norm aggregation](https://arxiv.org/pdf/2210.16664v2) (Thm 2.1, Prop 2.1) supplies fixed geometry only. The [shared energy](../../LongTails/Proofs/ExploratoryEnergy.lean) couples softmax weights to AdaptiveGeometry’s [rank-one correction](../../LongTails/Proofs/ExploratoryMetric.lean), capped at $T$ corrections so unsuccessful exploration preserves the listed guarantee.

As of 2026-12-15 UTC (introduction `90c44a12`, 17:22 UTC), Git, arXiv, ICML, ICLR and NeurIPS searches found no matching extension or correction. [Liu et al., Thm 12](https://arxiv.org/pdf/2312.03218v1) requires a Lipschitz Hessian and [Leon, Thm 5](https://arxiv.org/pdf/2604.02505v1) charges trace-normalized smoothness on a constraint ball. The note agrees with Lean on the guarantee. The note’s examples are informal.

## Conclusion

**Yes, splitting the displacement can reduce the proved gradient budget polynomially.** AdaptiveGeometry already learns an unknown metric, but its bound charges for curvature along the entire path from zero to the minimizer. Here a supplied norm handles the large component, leaving only a short residual for metric learning.

On the nonlinear family above, with $d=1/\varepsilon$ and fixed public radius, the AdaptiveGeometry and split budgets scale as
$$
\varepsilon^{-5/8}\sqrt{\log(1/\varepsilon)}
\quad\longrightarrow\quad
\varepsilon^{-1/2}\sqrt{\log(1/\varepsilon)}.
$$
Even granting Radiant Dissent a listed radius leaves its single listed norm expensive on the residual. These comparisons separate guarantees and give no lower bound on actual trajectories.

The advantage reverses for many redundant norms. For $f(x)=(x-1)^2/2$, $R=1$, fixed $0<\varepsilon<1/2$ and $k$ identical Euclidean entries, AdaptiveGeometry with $J=0$ costs constant order while the new correction sum alone costs at least order $k$. The evidence supports simultaneous adaptation to supplied and hidden geometry in one run, with priority plausible but optimality open.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**

**Confidence: medium**
