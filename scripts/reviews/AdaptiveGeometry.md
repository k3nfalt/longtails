# AdaptiveGeometry — acceleration with an unknown metric

For every admissible objective, [AdaptiveGeometry.result](../../LongTails/Theorems/AdaptiveGeometry.lean) under [HiddenGeometry.spec](../../LongTails/Setups/HiddenGeometry.lean) guarantees that the [algorithm](../../LongTails/Algorithms/AdaptiveGeometry.lean) returns the last completed epoch’s point with $f(y)-f(u)\le\varepsilon$ for every seed, using only exact gradients.

In any finite dimension, only $d,R,\varepsilon$ are public, with $R,\varepsilon>0$. From zero, a minimizer $u$ satisfies $\|u\|_2\le R$. For all $x,v,s$, the tangent remainder $D_x(v)=f(x+v)-f(x)-g(x)^\top v$ satisfies
$$
0\le 2D_x(v)\le\rho v^\top(I+P)v,\qquad 2D_x(su)\le Bs^2.
$$
These imply convexity and $g=\nabla f$. Hidden witnesses satisfy $\rho>0$, $P\succeq0$, $J\ge\log\det(I+P)$ and $B\ge0$. Including rejections and doubling restarts, the external budget is
$$
8\left\lceil8J+16\sqrt{(\rho R^2+JB)/\varepsilon}\right\rceil.
$$
There is no stopping certificate. At $J=0$ this is Euclidean acceleration. At $B\le2\varepsilon$ zero already suffices by taking $x=u,s=-1$.

## Comparable guarantees

Counts are big-O gradient calls. The determinant gives Euclidean smoothness $\rho e^J$, sharp for one exceptional direction.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| [Bubeck, 2015, Thm 3.19](https://arxiv.org/pdf/1405.4980v2) and [OracleTemplate.RelativeErrorConvex.result](../../LongTails/Theorems/AcceleratedRelativeErrorConvex.lean), $\alpha=0$, Oct 14 2026 | $1+\sqrt{\rho e^J R^2/\varepsilon}\to1+J+\sqrt{(\rho R^2+JB)/\varepsilon}$ | Strict if $\varepsilon(1+J)^2+\rho R^2+JB=o(\rho e^J R^2)$ and scalar bound tight | None | Known smoothness → hidden | Epoch output replaces terminal point. For large $B$, reuse the scalar model with $P=0$. |
| [Kovalev, Accelerated Leon, Apr 2026 preprint, Thm 5](https://arxiv.org/pdf/2604.02505v1), scalar operators | $1+\sqrt{\rho e^J R^2/\varepsilon}\to1+J+\sqrt{(\rho R^2+JB)/\varepsilon}$ | Factor $d/\sqrt{\log d}$ on family below | None | None for smoothness | Both use two gradients per trial. Leon returns its accelerated average. |
| [Martínez-Rubio & Orabona, Dec 8 2026 preprint, Thm 5.1, App E](https://arxiv.org/pdf/2612.12891v1), fixed-size ellipsoid lists below | $d^{3/2}\log d\to\sqrt{d\log d}$ | Factor $d\sqrt{\log d}$ for displayed tuning, at least $d/\sqrt{\log d}$ against ideal listed scale | None | Supplied candidates and radii → no list, weighted average → epoch point | Favorable supplied geometry can win. Current updates need $\varepsilon$. |
| [Bubeck, Thm 2.1](https://arxiv.org/pdf/1405.4980v2), refined volume argument below | $J+d\log(2+\rho R^2/\varepsilon)\to1+J+\sqrt{(\rho R^2+JB)/\varepsilon}$ | Factor $\sqrt{d\log d}$ below | None | Best by value → epoch point | Removes values, but loses as $\varepsilon\downarrow0$ at fixed positive parameters. |

Leon’s (4) with scalar operators gives radius $R/\sqrt d$, trace-one matrix $I/d$ and smoothness $d\rho e^J$. Set $\eta=R/\sqrt d,\delta=\varepsilon/(R\sqrt d)$ in (22) and take noise to zero. Full matrices instead charge trace. For centroid cuts on the $2R$ ball, until success every cut retains $\{u+(I+P)^{-1/2}z:\|z\|\le\min(R,\sqrt{2\varepsilon/\rho})\}$. Its volume fraction is at least $e^{-J/2}(\min(1,\sqrt{2\varepsilon/(\rho R^2)})/2)^d$. Constant fractional shrinkage gives the row with one value per gradient.

**Rotation test.** Take $R=\rho=B=1,\ \varepsilon=1/d,\ J=\log(1+d^2)$. In a plane choose orthogonal unit $u,v$ and set
$$
f(x)=\sum_{i=1}^d h(a_i^\top(x-u))+d^2h(v^\top(x-u)),
$$
with $a_i$ a generic orthonormal basis and unit-threshold Huber loss. Scalar 1-smoothness and $v\perp u$ give $P=d^2vv^\top$ and equality locally. For any fixed number of predeclared norms choose $v$ a constant angle away from perpendicular to each norm’s minimizing unit vector in the plane (exclude short arcs). Testing there gives $L_i N_i(u)^2\gtrsim d^2$ for every candidate.

The table includes Euclidean and considers ellipsoids with unit-sphere minimum one and maximum at most $d^2$. Quadratic regularizers give constant $C_i$. With radii $d^2$, $\delta=D_0=1$, tight $1\le L_i\le1+d^2$, (33) gives polynomial residual bounds, hence $O(\log d)$ discarded gradients plus initialization. Equations (2), (25) and Appendix D give inverse step $O(\log^2 d)$ for polynomial horizons, so Appendix E’s Euclidean term suffices at the stated count.

**Reduction check.** Adding $\varepsilon I$ by regularization still leaves condition number of order $d^3$ here, and whitening needs the hidden basis. Beyond standard acceleration and [diagonal backtracking](https://proceedings.neurips.cc/paper_files/paper/2023/file/07e436cdeb48e2a67618274f5d5eff85-Paper-Conference.pdf) (NeurIPS 2023, §5), [progress](../../LongTails/Proofs/AdaptiveGeometryProgress.lean) charges each rejected rank-one correction at most $B/4$ in energy while dropping $\log\det(F+\sigma P)-\log\det F$ by at least $1/4$, with $\sigma=\varepsilon T^2/(256R^2)$ for epoch length $T$ once $\sigma\ge\rho$.

**Search, 2026-12-15 UTC.** Git dates 612c8eff to today. Repository, arXiv, ICML, ICLR, NeurIPS and COLT searches found no later match, correction or material [note](../../LongTails/Theorems/AdaptiveGeometry.md) mismatch. [Liu et al., Thms 10, 12](https://arxiv.org/pdf/2312.03218v1) require quadratics or Lipschitz Hessians, and [Kelner et al., Def 1](https://proceedings.mlr.press/v178/kelner22a/kelner22a.pdf) require strongly convex independent blocks. Neither covers this family, nor does November’s [OracleTemplate.BlackBoxDiagonal.result](../../LongTails/Theorems/BlackBoxDiagonalAcceleration.lean), which needs strong convexity and values.

## Conclusion

**Yes, learning an unknown curvature direction can substantially reduce the proved total cost.** On the rotated Huber examples, Accelerated Leon already needs no smoothness input and Radiant Dissent can choose among supplied geometries. Yet even giving a fixed list its best benchmark without overhead leaves the following comparison.

$$
\text{Euclidean or ideal fixed list including Euclidean}\quad
d^{3/2}\quad\longrightarrow\quad\sqrt{d\log d}.
$$

The expensive direction is perpendicular to the solution displacement, and its orientation can evade every listed norm. Even centroid cuts with values cost order $d\log d$ in the comparison. These are separations between guarantees, not lower bounds on actual runs.

Supplying the correct ellipsoid changes the answer. Ordinary acceleration in that metric takes $O(\sqrt d)$ gradients here because the squared starting distance is one. The evidence supports a new gradient-only tradeoff for hidden geometry on the usual smooth convex class, without establishing exhaustive priority or optimality.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**

**Confidence: medium**
