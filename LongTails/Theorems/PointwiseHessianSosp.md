# Tight second-order stationarity under pointwise third-derivative growth

How many joint value, gradient and Hessian calls does it take to escape saddles when the Hessian may change arbitrarily fast at large gradients? The [upper theorem](PointwiseHessianSosp.lean) and [lower theorem](PointwiseHessianSospLowerBound.lean) give the same answer up to universal constants. Even in the pure relative class \(L_0=0\), where the third derivative must vanish at every stationary point, the curvature tolerance can force order \(\Delta L_1/\delta\) exact joint calls. This addresses the curvature question in [Fang, Marumo and Takeda, §7](https://arxiv.org/pdf/2607.10741v1#page=19). The [lower-bound note](PointwiseHessianSospLowerBound.md) explains why this cost is necessary.

## Model and guarantee

Both results use [one setup](../Setups/PointwiseHessianSosp.lean). In Euclidean dimension \(d\), let \(f\) be any real \(C^3\) function satisfying, everywhere,
\[
 f(0)-f(x)\le\Delta,\qquad
 \|D^2\nabla f(x)\|_{\rm op}\le L_0+L_1\|\nabla f(x)\|.
\]
The norm takes the supremum over two unit input directions of the output vector norm. This is the trilinear operator norm of the third derivative. The public data are \(d,L_0,L_1,\Delta,\varepsilon,\delta\), with positive gap allowance and tolerances, and nonnegative coefficients of positive sum. The origin is a translation convention. No initial gradient bound, minimizer, convexity, global gradient Lipschitz constant or prescribed relation between the tolerances is assumed.

One call at any point returns the value, gradient and entire Hessian together. The setup allows unrestricted adaptive randomized algorithms. For their measurable output \(X\) the two errors must be integrable and satisfy
\[
 \mathbb E\|\nabla f(X)\|\le\varepsilon,\qquad
 \mathbb E[(-\lambda_{\min}(\nabla^2 f(X)))_+]\le\delta.
\]
Expectations use the product of algorithm and oracle seed laws. Exact replies are independent of the seed and history. Taking the positive part prevents averaging a saddle against a region of positive curvature. The deterministic upper bound satisfies both inequalities pointwise.

Write
\[
 B=L_0+\delta\sqrt{L_1},\qquad
 S=\Delta\max\left\{\frac{\sqrt{L_0+L_1\varepsilon}}{\varepsilon^{3/2}},
                         \frac{B^2}{\delta^3}\right\}.
\]
For the common public regime
\(d\ge 2^{400}(1+\lceil S+\varepsilon B/\delta^2\rceil)^4\),
the least sufficient worst-case call budget \(N\) satisfies
\[
 \lfloor 2^{-500} S\rfloor+1 \ \le N \le\
 \lfloor 8\,000\,000 S\rfloor+2 .
\]
The dimension restriction comes entirely from hiding the hard instance. The [upper execution lemma](../Proofs/PointwiseSospExecution.lean) uses only the scalar conditions in `regular` and applies in every finite dimension. The constants are conservative and the lower bound does not characterize small dimensions.

For example, take \(f(x)=\sum_i h_i((Ax+b)_i)\) with invertible dense \(A\) and a mix of cosines and hyperbolic cosines. Such objectives can be nonconvex, couple coordinates and have unbounded third derivative. Since \(|h_i'''|=|h_i'|\), the tensor norm is at most \(\|A\|^3\|h'(Ax+b)\|_2\), hence \(L_0=0\) and \(L_1=\|A\|^3/\sigma_{\min}(A)\) suffice. The gap is finite since each term is bounded below. This illustrates the class. The worst-case family uses interacting neighboring coordinates and a radial cutoff.

## What one call buys

The [algorithm](../Algorithms/PointwiseHessianSosp.lean) starts at zero. Put \(q=\min\{\varepsilon,\delta^2/B\}\). At each query \(x\) write \(g=\nabla f(x)\), \(H=\nabla^2 f(x)\).

* If \(\|g\|>q\), use the [stopped quadratic-model flow](PointwiseHessianModelFlow.md) at tolerance \(q\). Integrate \(-v(t)=-e^{-tH}g\) until the first time \(\|v\|=q/2\) or \(\int_0^t\|v(s)\|^2ds=q^{3/2}/(8\sqrt{L_0+L_1q})\). Add the resulting displacement. The [flow estimates](../Proofs/HessianModelFlowDescent.lean) give nonincrease, with either gradient at most \(q\) at the new point or decrease of at least three quarters of the energy cap. We query that point again because the flow alone gives no Hessian certificate there.
* If \(\|g\|\le q\) and \(H\succeq-\delta I\), keep \(x\) fixed.
* Otherwise take a capped cubic step of radius \(r=\delta/(1000 B)\). Choose a feasible \(s\) with multiplier \(\mu\ge0\), setting \(\lambda=200B\|s\|+\mu\), such that
  \[
    (H+\lambda I)s=-g,\quad H+\lambda I\succeq0,\quad
    \mu(\|s\|-r)=0.
  \]
  A global minimizer of the quadratic model plus \(200B\|s\|^3/3\) on the ball supplies such a certificate. The [escape proof](../Proofs/PointwiseSospEscape.lean) also covers \(g=0\). A negative Rayleigh quotient below \(-\delta\) forces \(\mu\ge3\delta/4\) and \(\|s\|=r\). Since \(L_0+L_1q\le2B\) and \(L_1r^2\le10^{-4}\), the [local step estimate](../Proofs/GradientDependentLocal.lean) gives decrease at least \(\delta^3/(4\,000\,000 B^2)\). The certificate controls \(Hs\) even when \(\|H\|\) is unbounded.

The flow and cubic computations use only a single reply and public scalars. Exact real operations, the first hitting time, eigenvalue tests and certified model solution have no separate charge. This is an oracle result with no finite-precision or arithmetic complexity claim.

For \(\rho=S/\Delta\), [the tuning proof](../Proofs/PointwiseSospComplexity.lean) gives \(\sqrt{L_0+L_1q}/q^{3/2}\le2\rho\). Thus either decrease pays at least \(a=1/(4\,000\,000\rho)\). A flow step with smaller decrease earns credit \(a\) for reaching small gradient. Before success, \(2(f(0)-f(x))+a\,\mathbf1_{\{\|\nabla f(x)\|\le q\}}\) grows by at least \(a\) at every call, including an escape that spends the credit. It is bounded by \(2\Delta+a\). The fixed budget therefore suffices. The algorithm returns its last state and counts even the repeated calls after success.

## Comparison and scope

[Fang, Marumo and Takeda, arXiv:2607.10741v1](https://arxiv.org/abs/2607.10741v1), Assumption 1 and Corollary 1, give a parameter-free cubic method for \(L_0>0\) with the same leading four terms
\[
 \Delta\left(\sqrt{L_0}\varepsilon^{-3/2}
    +\sqrt{L_1}/\varepsilon+L_0^2/\delta^3+L_1/\delta\right)
\]
and additive initialization and backtracking costs. In their (41), \(k_0\) depends logarithmically on \(\max\{\sigma_{\rm init},4L_1\|g_0\|\}/(L_0+L_1^{3/2}\Delta)\) above a constant threshold. A quadratic of arbitrarily high stiffness can have fixed gap and unbounded initial gradient. Our bound removes that dependence and includes \(L_0=0\), trading away parameter-free tuning and the paper's flexibility in subproblem accuracy. We claim no new leading exponent for the upper bound. The contribution of the pair is a matching minimax law, especially the independent necessity of the relative curvature cost.

The [earlier first-order result](PointwiseHessianModelFlow.lean) already removes initialization costs for gradient accuracy. Repeatedly running a full gradient budget after each escape would charge up to a product of the two costs. The per-step accounting above avoids this. Merely tightening gradient tolerance cannot certify curvature, since an exact stationary point can be a strict saddle. At \(L_1=0\) the rate recovers classical Lipschitz-Hessian dependence. At \(L_0=0\) it becomes \(\Theta(1+\Delta\max\{\sqrt{L_1}/\varepsilon,L_1/\delta\})\). For \(L_0\ll\delta\sqrt{L_1}\) and \(\delta\ll\varepsilon\sqrt{L_1}\), the curvature term exceeds both the classical curvature term and the first-order rate by unbounded factors. These comparisons concern exact joint calls at a deterministic budget cap.
