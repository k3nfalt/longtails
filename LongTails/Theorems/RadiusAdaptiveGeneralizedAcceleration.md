# Optimal query complexity for radius-only generalized smoothness

A convex function can have exponentially large initial gradient in the dimensionless radius $q=L_1R$. Even when the starting point is within $R$ of a minimizer, finding the accelerated step by search can take several gradients per update. The theorem eliminates the resulting logarithm. With $s=\sqrt{L_0R^2/\varepsilon}$, a single run returns a point of objective gap at most $\varepsilon$ after $\lceil 2^{20}(1+q+s)\rceil$ exact gradients. Its updates use only the starting point and the two smoothness constants. The companion converse proves the order is sharp in high dimension, even with access to the entire local function germ. [Upper theorem](RadiusAdaptiveGeneralizedAcceleration.lean) · [Lower theorem and model comparison](LocalGeneralizedSmoothLowerBound.md)

## Problem and output

Let $f$ be convex and continuously differentiable on a real Hilbert space. For all $x,y$ require
$$
 \|\nabla f(x)-\nabla f(y)\|
 \le \bigl(L_0+L_1\sup_{z\in[x,y]}\|\nabla f(z)\|\bigr)\|x-y\|.
$$
Here $L_0,R,\varepsilon>0$, $L_1\ge0$, and some minimizer $u$ satisfies $\|x_0-u\|\le R$. This is the symmetric segment condition of Everest I, Definition 2.1. In finite dimension differentiability of a finite convex function on the whole space gives continuity of its gradient. The condition also makes sense where the gradient itself has no derivative. The oracle returns the exact gradient. The algorithm returns its maintained point $x_N$. Every realization of the template execution has $f(x_N)-f(u)\le\varepsilon$. For each admissible oracle the output is deterministic, so this also gives an integrable gap and the same expected accuracy. The radius and accuracy determine when the guarantee applies and are hidden from the update rule. [Setup](../Setups/SegmentGeneralizedSmoothConvex.lean) · [Public input](../Setups/RadiusOnlyGeneralizedSmoothConvex.lean) · [Everest I v2](https://arxiv.org/pdf/2610.21461)

An example with interacting coordinates is $f(x)=\sum_i\ell_i((Bx)_i-c_i)$, where $B$ has linearly independent, possibly nonorthogonal rows. Take $\ell_i(t)=\cosh(t)$, optionally adding $\max(t,0)^2/2$ to individual losses. The minimum is attained when $Bx=c$. Almost everywhere $0\le\ell_i''\le2+|\ell_i'|$. If $w_i=\ell_i'((Bx)_i-c_i)$, then $\nabla f=B^Tw$ and $\|w\|\le\|\nabla f\|/\sigma_{\min}(B)$, using the smallest positive singular value. Integrating along a segment gives the displayed condition with $L_0=2\|B\|^2$ and $L_1=\|B\|^2/\sigma_{\min}(B)$. Rows and ambient dimension may grow. Nonorthogonal rows couple the coordinates, the cosh terms have unbounded curvature, and a squared positive-part term can destroy twice differentiability. The algorithm requires none of this representation.

## One gradient per update

Start at $A=0, x=v=x_0$. At step $k$, set $C=1/(16L_0)$, $\theta=1+\sqrt{k}/128$, and $\tau=C e^{-2\theta-2}$. Choose the trial weight and query point before seeing the gradient,
$$
 t=\min\{\max(\tau,A/\theta),\max(C,\sqrt{CA})\},
 \qquad y=(Ax+tv)/(A+t).
$$
Query $g=\nabla f(y)$, set $G=\|g\|, L=L_0+L_1G$, and use $P=\theta/(L_1G)$ when $L_1G\ge2L_0e^{2\theta}$, with $P=0$ otherwise. The accepted weight is $b=\min\{t,(A/t+1)/(8L)+P\}$. With $z=y-g/(4L)$ and $w=b/t$, update
$$
 v'=v-bg,\qquad A'=A+b,\qquad
 x'=\frac{(1-w)Ax+w(A+t)z}{A+b}.
$$
Both a full and a damped update consume the single observation at $y$. There are no trial evaluations of $f$, initialization calls, or validation gradients. [Algorithm and output](../Algorithms/RadiusAdaptiveDamping.lean)

The extra weight $P$ comes from the surplus in the convex supporting inequality at a large gradient. The surplus pays for $P G^2$. Combined with normalized descent and the partial interpolation defining $x'$, it makes $A(f(x)-f(u))+\|v-u\|^2/2$ decrease by at least $b^2G^2/2$. Whenever $b<t$, one has $16L_1bG\ge\theta$. The delicate case is $t=\tau$ with small accumulated weight. A gradient large enough to damp that exponentially small trial activates the surplus. This covers the first update even when the initial gradient is exponentially large. [Supporting inequality and energy](../Proofs/RadiusAdaptiveEnergy.lean) · [Damped movement and full-step progress](../Proofs/RadiusAdaptiveCounting.lean)

For a terminal window from $n$ to $2n$, freeze $T=1+\sqrt{2n}/128$. A full step increases $4T\log(1+A/\tau_T)+4\sqrt{A/C}$ by at least one. A damped step pays one unit from the energy decrease scaled by $2048(L_1/T)^2$. If the final gap exceeds $\varepsilon$, monotonicity and energy bound the terminal weight by $R^2/(2\varepsilon)$. The progress term is at most $32T^2+16\sqrt{A/C}$, and the total charge from damping is at most $1024q^2/T^2$. For $n$ a sufficiently large multiple of $1+q+s$, these two charges sum to less than $n$, contradicting the number of updates in the window. The same trajectory works at every horizon, including $L_1=0$. [Terminal-window proof](../Proofs/RadiusAdaptiveRate.lean)

## Comparison and limits

Rudomanov, Fomin, Gasnikov and Stonyakin give $O(s+(1+q)\log(2+q))$ gradient calls in Theorem 3.7 of the *Descending Everest I* preprint, v2. Section 5 explicitly asks whether the logarithms can be removed. Their $O(q)$ large-gradient iteration estimate counts successful steps of a search. This theorem controls every physical call and gives an order improvement when $q\to\infty$ and $s=o(q\log q)$, with a full logarithmic gain when $s=O(q)$. For $s\gtrsim q\log q$, both bounds have the same order. Appendix B treats additional initial-gap information. Plugging a radius-based worst-case initial gap into its Theorem B.7(b) retains a logarithmic factor. Everest II analyzes finite sums and also retains logarithmic factors in its general guarantee. [Everest I, Theorems 3.7 and B.7](https://arxiv.org/pdf/2610.21461) · [Everest II, Theorem 7.1](https://arxiv.org/pdf/2611.04171)

Partial damping in acceleration has prior art in Carmon, Hausler, Jambulapati, Jin and Sidford, Algorithm 1. Their generic movement accounting in Theorem 1, applied directly with a normalized large-gradient step of length of order $1/L_1$, retains dependence on the logarithm of the initial curvature scale, which can itself be of order $q$. Here the thresholded support surplus certifies a minimum dual movement on every damped update, and the changing trial floor allows those movements to be counted without knowing the radius. The repository's earlier gradient lower bound already established $\Omega(s+q)$. The new upper attains that order, while the companion result strengthens the information model of the converse. Constants and required lower-bound dimension are loose. The result addresses exact oracle calls and makes no finite-precision or wall-clock claim. [Carmon et al., NeurIPS 2022](https://arxiv.org/pdf/2205.15371) · [Earlier gradient lower bound](LogFreeGeneralizedSmoothLowerBound.md)
