# How accurate must a subgradient be for linear convergence?

For a globally sharp convex objective, the margin between sharpness and relative error determines the dimension-independent query complexity. Write
\[
  m=\mu/L,\qquad \beta=m-\alpha.
\]
At \(0\le\alpha<m\), the [upper theorem](RelativeSharp.lean) guarantees expected distance at most \(\varepsilon\) to the solution set after
\[
  \left\lceil\frac{8\log(D/\varepsilon)}{\beta^2}\right\rceil_+
\]
calls. The ceiling into the natural numbers gives zero calls if the initial radius suffices. For \(m\le1/64\), \(0<\varepsilon\le D/16\) and sufficiently large dimension, the [companion lower theorem](RelativeSharpLowerBound.lean) proves that the dependence on **both** the precision margin and the target accuracy is necessary even for arbitrary randomized algorithms. See the [construction and dimension bound](RelativeSharpLowerBound.md).

The new contribution of this pair is the converse. The sufficient noise condition and the distance recursion have a classical antecedent. For example, fixing \(m\le1/64\) and setting \(\alpha=(1-\tau)m\) multiplies the clean minimax order by \(\tau^{-2}\) as \(\tau\downarrow0\). The same loss occurs even when repeated queries return precisely the same vector, and no better choice of optimization method can eliminate it in the stated high-dimensional regime.

## Problem and feedback

The [setup](../Setups/RelativeSharp.lean) takes \(d,x_0,L,\mu,D,\varepsilon,\alpha\) as public inputs. On all of Euclidean space, \(f\) is convex and \(L\)-Lipschitz, with a nonempty minimizer set \(X_*\) within distance \(D\) of \(x_0\). It satisfies
\[
  f(x)-f_*\ge\mu\,\mathrm{dist}(x,X_*).
\]
The Lean witness formulation is equivalent because a nearest minimizer exists for a nonempty closed set in finite dimension. Multiple minimizers are allowed. One query gives only a vector \(G(x)\) from a fixed map. For every point some subgradient \(g\in\partial f(x)\) satisfies
\[
  \|G(x)-g\|\le\alpha\|g\|.
\]
There are no values, samples, unbiasedness conditions, restrictions on queries or prescribed output rules. Success requires integrable distance and expectation at most \(\varepsilon\) under the product of algorithm and oracle seed laws.

Global sharpness is [Nedić and Bertsekas, §3, (3.1)](https://web.mit.edu/dimitrib/www/sgd_noise_an6.pdf). Relative distortion is the nonsmooth analogue of [Vasin et al., v3, Assumption 2](https://arxiv.org/pdf/2503.06628v3). For example, a deterministic compressor that retains the largest \(s\) coordinates in magnitude leaves at most \((1-s/d)\|g\|^2\) squared error by averaging. More generally, deterministic rounding on a directional net with Euclidean covering radius \(\alpha\), retaining the norm, gives the required guarantee. The worst-case lower bound concerns the whole oracle class. It does not establish hardness for a specific compressor.

A nonlinear example is grouped absolute deviation \(\sum_j\|A_j x-b_j\|_2\) with dense matrices. Suppose \(z\) fits the groups in \(I\) and
\[
  \inf_{\|v\|=1}\left(\sum_{j\in I}\|A_jv\|-\sum_{j\notin I}\|A_jv\|\right)\ge\mu>0.
\]
The reverse triangle inequality gives growth from \(z\) and \(L=\sum_j\|A_j\|_{\rm op}\) suffices. This includes inconsistent groups and an unknown optimum value. A consistent single rectangular matrix with a kernel also gives a nonunique example, with sharpness equal to its smallest positive singular value.

## What the algorithm uses

The [method](../Algorithms/RelativeSharp.lean) starts with \(r_0=D\), queries the current point once, and sets
\[
  x_{t+1}=x_t-\frac{\beta r_t}{4L}G(x_t),\qquad
  r_{t+1}=(1-\beta^2/8)r_t.
\]
It returns the last iterate. The algorithm uses the stated parameter bounds, has no test calls, and gives a deterministic guarantee.

For \(d_t=\mathrm{dist}(x_t,X_*)\) and a nearest minimizer \(z\), Lipschitzness gives \(\|g\|\le L\). Consequently \(\|G\|\le2L\) and \(\langle G,x_t-z\rangle\ge L\beta d_t\). At stepsize \(\eta\), squared distance is bounded by \(d_t^2-2\eta L\beta d_t+4\eta^2L^2\). Over \([0,r_t]\) this convex quadratic is largest at an endpoint. Substitution gives at most \(r_{t+1}^2\) at both endpoints. The [proof](../Proofs/RelativeSharpDescent.lean) carries this invariant through the actual execution and uses exponential decay to round the call count.

## Comparison

* [Nedić and Bertsekas, Lemma 3.1 and Assumptions 3.1–3.2](https://web.mit.edu/dimitrib/www/sgd_noise_an6.pdf) give the distance inequality with additive noise bounded by \(R<\mu\). Setting the approximate-subgradient slack to zero and \(R=\alpha L\) yields the recursion above. The upper rate follows by the envelope calculation. The converse requires constructing oracles with the smaller pointwise relative allowance even where a subgradient has norm below \(L\).
* [Wang, v1, Theorems 1–2](https://arxiv.org/pdf/2512.13863v1) treats exact subgradients and general growth profiles, with a span restriction in the lower bound. The linear profile gives the clean distance order. We impose global linear growth, and no value information is needed. [Stonyakin et al., §2, Theorem 1](https://crm-en.ics.org.ru/uploads/crmissues/crm_2024_7/26_stonyakin.pdf) study Polyak steps with value information, additive errors and weak convexity. Their sufficient sharpness condition after the same substitution is \(\mu>4\alpha L\).
* The result concerns distance. Lipschitzness immediately gives expected objective error at most \(L\varepsilon\). We do not claim a matching objective-error complexity or a fixed-dimensional threshold.
