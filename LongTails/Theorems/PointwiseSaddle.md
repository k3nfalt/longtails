# Sharp joint-oracle complexity for second-order stationarity

How expensive is it to rule out a saddle when the Hessian can change faster at points with large gradients? The [upper theorem](PointwiseSaddle.lean) and [lower theorem](PointwiseSaddleLowerBound.lean) give the same answer up to universal constants. When the third derivative is controlled entirely by the gradient, the complexity is
\[
 \Theta\!\left(1+\Delta\max\left\{\frac{\sqrt{L_1}}{\varepsilon},
                               \frac{L_1}{\delta}\right\}\right).
\]
The second term inside the maximum can dominate by an arbitrarily large factor. In the [hard family](PointwiseSaddleLowerBound.md) for that term the initial gradient is already zero.

## One problem and two bounds

The [setup](../Setups/PointwiseSaddle.lean) admits arbitrary \(C^3\) objectives on \(\mathbb R^d\) satisfying
\[
 f(0)-f(x)\le\Delta,\qquad
 \|D^3 f(x)\|_{\rm op}\le L_0+L_1\|\nabla f(x)\| \quad\text{for every }x.
\]
The public data are \(d\), nonnegative \(L_0,L_1\) with positive sum, and positive \(\Delta,\varepsilon,\delta\). Translation puts the starting point at zero. There is no initial gradient allowance, Hessian bound, convexity assumption or query radius. One call at any point returns the value, gradient and full Hessian together. Adaptive randomized methods are unrestricted.

For a measurable output \(X\), require
\[
 \mathbb E\|\nabla f(X)\|\le\varepsilon,\qquad
 \mathbb E\big[(-\lambda_{\min}(\nabla^2 f(X)))_+\big]\le\delta.
\]
Expectations use the product of the algorithm and oracle laws. The setup requires integrability and expresses the second condition through an integrable nonnegative \(\kappa\) with mean at most \(\delta\) and \(v^\top\nabla^2 f(X)v\ge-\kappa\|v\|^2\) for every outcome and vector. The smallest pointwise bound is the positive part above, measurable by continuity of the minimum eigenvalue. This is a property of the output and supplies no extra information to the algorithm.

Write
\[
 M=L_0/\delta+\sqrt{L_1},\quad
 S=\frac{\Delta\sqrt{L_0+L_1\varepsilon}}{\varepsilon^{3/2}},\quad
 C=\Delta M^2/\delta,\quad T=\max\{S,C\}.
\]
For \(d\ge 2^{252}(1+S+C+\varepsilon M/\delta)^4\), the least sufficient worst-case call budget lies between
\[
 \left\lfloor T/2^{190}\right\rfloor+1
 \quad\text{and}\quad
 \left\lfloor 32768\,T\right\rfloor+2.
\]
The public results share this dimension condition. Only the lower proof uses it. The upper proof works in every finite dimension. The constants and the sufficient dimension are large, and there is no fixed-dimension optimality claim.

The class includes nonlinear interactions even at \(L_0=0\). For a dense invertible matrix \(A\) with extreme singular values \(s>0\) and \(B\), take \(f(x)=\sum_i c_i\phi_i((Ax)_i)\), with \(c_i>0\) and each \(\phi_i\) either cosine or hyperbolic cosine. One can take \(\Delta\ge 2\sum_{\phi_i=\cos}c_i\). For \(w_i=c_i\phi_i'((Ax)_i)\), the third derivative has norm at most \(B^3\|w\|_2\) by Cauchy–Schwarz, while the gradient has norm at least \(s\|w\|_2\). Thus \(L_1=B^3/s\) works. Mixing both types gives a nonconvex objective with unbounded third derivative. Nonorthogonal rows couple the directions in the Euclidean geometry. No representation by such a matrix is assumed.

## Algorithm and proof

The [algorithm](../Algorithms/PointwiseSaddle.lean) starts at zero and returns the current iterate after the displayed number of calls. Set \(\tau=\min\{\varepsilon,\delta/M\}\). At each call write \(g=\nabla f(x)\), \(H=\nabla^2 f(x)\).

* If \(\|g\|>\tau\), use the [existing stopped quadratic flow](PointwiseHessianModelFlow.md) with tolerance \(\tau\). Put \(v(t)=e^{-tH}g\), \(r_f=\sqrt{\tau}/(4\sqrt{L_0+L_1\tau})\) and \(h=\tau r_f/2\). Stop at the first \(t\ge0\) with \(\|v(t)\|\le\tau/2\) or \(\int_0^t\|v(u)\|^2du\ge h\). Move to \(x-\int_0^t v(u)du\). The auxiliary flow parameters set the unused initial gradient allowance to zero. Only the local estimates are invoked, so no such bound on the objective is assumed. These estimates give nonincrease and either a gradient of norm at most \(\tau\) or decrease of at least \(3h/4\).
* Otherwise take any Hessian eigenstep \(s\) of length \(r=1/(64M)\) with eigenvalue \(-a<-\delta\), choosing the sign so that \(g^\top s\le0\). If none exists, the point meets both targets and remains fixed. All further calls are counted.

For the [escape estimate](../Proofs/PointwiseSaddleEscape.lean), let \(g'=\nabla f(x+s)\) and \(D=L_0+L_1(\|g\|+\|g'\|)\). Local Taylor control gives \(\|g'\|\le\|g\|+ar+2Dr^2\). Since \(L_0r,L_1\tau r\le\delta/64\) and \(L_1r^2\le1/4096\), substitution absorbs the unknown endpoint term and gives \(2Dr\le a/4\). The function remainder is at most \(2Dr^3\), so the decrease is at least \(\delta r^2/4\). An eigenvector controls the full norm of \(Hs\) even when the positive spectrum is arbitrarily large.

Let \(q=\min\{3h/4,\delta r^2/4\}\). When \(\tau=\delta/M\), \(L_0+L_1\tau\le\tau M^2\), so the extra gradient accuracy costs at most the curvature order. When \(\tau=\varepsilon\), the usual gradient order applies. The [budget proof](../Proofs/PointwiseSaddleBudget.lean) obtains \(\Delta\le16384\,Tq\). Until certification, each call increases
\[
  2(f(0)-f(x))+q\,\mathbf 1_{\{\|\nabla f(x)\|\le\tau\}}
\]
by at least \(q\). This pays for querying the new Hessian even after a flow step that only reached small gradient. The expression is bounded by \(2\Delta+q\). The [execution proof](../Proofs/PointwiseSaddleExecution.lean) therefore certifies the actual last iterate for every seed. The flow, first hitting time and eigensolve are exact internal operations. The theorem bounds calls, with no assertion about arithmetic complexity.

## Comparison

[Fang, Marumo and Takeda, v1](https://arxiv.org/pdf/2607.10741v1), Assumption 1, Theorems 1–2, Corollary 1 and §7, study this pointwise model with \(L_0>0\). Their parameter-free cubic method already gives the four polynomial terms in \(T\) for deterministic second-order stationarity. With \(D_0=L_0+L_1^{3/2}\Delta\), their call bound also contains
\[
 k_0+\left[\log(D_0/\sigma_{\rm init})\right]_+,\qquad
 k_0=\max\left\{1,\left\lceil\log_2
 \frac{\max\{\sigma_{\rm init},4L_1\|\nabla f(0)\|\}}{D_0}\right\rceil\right\}
\]
by (41) in the PDF. Even optimizing the initializer leaves the initial-gradient term in this estimate. At fixed gap a shifted quadratic with increasing curvature can make that gradient arbitrarily large. Here the bound is uniform and includes \(L_0=0\), at the cost of using the smoothness parameters and exact model computations. Their result allows inexact subproblem solves and adapts to unknown constants. The new bounds do not settle the cost of that adaptivity.

The [prior first-order stationarity result](PointwiseHessianModelFlow.md) already removes initialization dependence for first-order stationarity. The upper proof extends its local estimates with curvature descent and a common accounting argument. Repeatedly invoking its full worst-case budget after each escape would give order \((1+C)(1+S(\tau))\), where \(S(\tau)\) substitutes \(\tau\) for \(\varepsilon\). The descent proof charges the initial gap only once. The main advance of the pair is establishing necessity of the relative curvature term asked about in §7, including against randomized methods with full Hessians. See the [lower comparison and obstruction to classical scaling](PointwiseSaddleLowerBound.md). For \(L_1=0\) the classical order is already known from [cubic regularization](https://doi.org/10.1007/s10107-006-0706-8) and classical lower bounds.

Two other generalized-smoothness results address different questions. [Cao et al., v3, Assumptions 1.1–1.2 and Theorem 3.4](https://arxiv.org/pdf/2503.04712v3) control derivatives by objective values and obtain a list of perturbed-GD candidates containing a successful one with high probability at curvature tolerance \(\sqrt{\varepsilon}\). Even the Hessian at a minimizer can be arbitrarily large at fixed public parameters here. [Agafonov et al., v1, Theorem 4.1](https://arxiv.org/pdf/2609.32977v1) address convex minimization with inexact Hessians, where the negative-curvature requirement is automatic.
