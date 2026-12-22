# The relative curvature cost of escaping saddles

Even from an exact stationary point, ruling out negative curvature can require order \(\Delta L_1/\delta\) joint calls under the pointwise bound \(\|D^3 f(x)\|\le L_1\|\nabla f(x)\|\). The [lower theorem](PointwiseSaddleLowerBound.lean) gives the full complexity together with the [upper theorem](PointwiseSaddle.lean), on [one setup](../Setups/PointwiseSaddle.lean). This resolves the relative curvature question in [Fang, Marumo and Takeda, v1, §7](https://arxiv.org/pdf/2607.10741v1) in the high-dimensional worst case.

## Guarantee and scope

Let \(f\in C^3(\mathbb R^d)\) satisfy \(f(0)-f(x)\le\Delta\) and \(\|D^3 f(x)\|_{\rm op}\le L_0+L_1\|\nabla f(x)\|\) everywhere. The dimension, nonnegative \(L_0,L_1\) with positive sum and positive \(\Delta,\varepsilon,\delta\) are public. Each call reveals \(f,\nabla f,\nabla^2 f\) together at an arbitrary point. Success requires a measurable output \(X\) with integrable gradient norm of mean at most \(\varepsilon\) and expected positive part of \(-\lambda_{\min}(\nabla^2 f(X))\) at most \(\delta\). The latter is represented by an integrable nonnegative upper bound of mean at most \(\delta\) for the negative Rayleigh quotients, equivalently the positive part itself by continuity on symmetric matrices. The joint law is the product of the algorithm and oracle laws.

Put
\[
 M=L_0/\delta+\sqrt{L_1},\qquad S=\Delta\sqrt{L_0+L_1\varepsilon}/\varepsilon^{3/2},
 \qquad C=\Delta M^2/\delta,\qquad T=\max\{S,C\}.
\]
For every \(d\ge 2^{252}(1+S+C+\varepsilon M/\delta)^4\), every adaptive randomized algorithm and every integer call budget
\[
 b<\lfloor T/2^{190}\rfloor+1,
\]
there is a single admissible objective and exact oracle on which its actual output fails. The instance may depend on the algorithm and budget, independently of the realized seed. The [algorithm](../Algorithms/PointwiseSaddle.lean) uses stopped quadratic flow and signed negative-eigenvalue steps. Its last iterate meets both targets deterministically after \(\lfloor32768\,T\rfloor+2\) calls, as detailed in the [upper note](PointwiseSaddle.md). The bounds match up to universal constants for all tolerance ratios. The constants and polynomial dimension requirement are sufficient and very conservative. For instance, \(L_0=0\), \(L_1=\varepsilon=\delta=1\) give \(S=C=\Delta\) and any integer \(d\ge 2^{252}(2+2\Delta)^4\) suffices. Taking \(\Delta\ge 2^{190}\) includes positive call budgets in the lower theorem.

Since \(C\) lies between \(\Delta(L_0^2/\delta^3+L_1/\delta)\) and twice this quantity, the new term dominates both classical curvature and gradient costs when \(L_1>0\), \(L_0\ll\delta\sqrt{L_1}\) and \(\varepsilon\gg\delta/\sqrt{L_1}\). For example, keep \(\Delta,L_1,\varepsilon\) fixed and positive, set \(L_0=0\) or \(L_0=\delta^2\), and let \(\delta\) decrease with sufficient dimension. The gradient cost stays bounded while the curvature cost diverges. With fixed \(L_0>0\) and \(\delta\) tending to zero, the classical curvature term eventually dominates the relative one. This is a joint stationarity lower bound. A point far from the chain can fail by gradient alone.

## Why classical scaling fails

Fang, Marumo and Takeda's Assumption 1 has \(L_0>0\). Theorem 2 and Corollary 1 already give the polynomial upper terms plus initialization logarithms, with a parameter-free cubic method. The [existing gradient lower bound](PointwiseHessianStationarityLowerBound.md) establishes the relative gradient term. Its success test does not involve \(\delta\), and substituting a smaller gradient tolerance is unjustified even on quadratics with positive Hessian.

For Lipschitz Hessians, [Arjevani et al., COLT 2020](https://proceedings.mlr.press/v125/arjevani20a.html), [Theorem 6 and the noiseless discussion around (13)](https://arxiv.org/pdf/2006.13476v1), obtain the classical curvature order for zero-respecting methods. [Chen et al., v2](https://arxiv.org/pdf/2610.16832v2), Theorem 4.2, treat persistent stochastic sample reuse, uniform sample smoothness, bounded noise and bounded population gradients, with fixed positive model constants and small tolerances. Their deterministic construction in §6.1 gives curvature cost of order \(\delta^{-3}\) against arbitrary randomized algorithms even with complete second-order replies. Their (3.2) requires probability at least \(2/3\), and Theorem 4.2 explicitly covers a unit-cost joint oracle although Definition 2 bills the derivatives separately. The comparison here concerns their actual hard family, independently of any conversion between accuracy criteria.

In Chen et al.’s §6.1.1 notation, \(q_3\) at \((0,1,0)\) has zero gradient but
\[
 \partial_2\partial_3^2q_3=a'(1)b''(0)=-8e^{-2}.
\]
The radial term in §6.1.2 is flat in the core. Hence scaling the core as \(\kappa\delta h^2 q_n(\cdot/h)\) forces \(L_0\ge 8e^{-2}\kappa\delta/h\), regardless of \(L_1\). Their gap allocation of order \(\Delta/(\delta h^2)\) thus gives at most the classical order and cannot handle \(L_0=0\).

Even adding \(\alpha\|y\|^2/2\) to that core fails at the pure relative endpoint. For \(0<\alpha<2a(1)\), the point \((t,0,\ldots)\) with \(t=2\sqrt{\log(2a(1)/\alpha)}\) is stationary. If \(t>1/2\), the mixed derivative \(a'(t)b''(0)\) is nonzero. Otherwise \(a(1)b'''(t)\ne0\). This applies whenever the point lies in the core, in particular for fixed \(\alpha\) and sufficiently large core. For \(\alpha\ge2a(1)\) the origin has no negative curvature. The obstruction comes from controlling third derivatives at *all* critical points, including mixed derivatives on coordinates beyond the first saddle.

## A chain with zero third derivative throughout the small-gradient region

For \(b\ge1\) and \(2^{190} b\le C\), choose \(N=b+2\) distinct hidden coordinate axes. In normalized coordinates \(y\), let \(t_i\) be the projections onto those axes in order. Define
\[
 F(y)=\tfrac12\|y\|^2+\chi_R(y)\sum_{i=0}^{N-1}
 (B(t_i)-u_iP(t_i)),\qquad u_0=1,\quad u_i=A(t_{i-1})\ (i>0).
\]
Here \(\chi_R\) is a smooth cutoff equal to one inside \(R\) and zero beyond \(2R\). The [switch](../Proofs/BarrierSaddleSwitch.lean) \(g_a\) rises from zero to one across \([a,a+1/2]\). Use even [profiles](../Proofs/BarrierSaddleProfiles.lean) with \(B(0)=0\), \(P(0)=256\) and, for \(t\ge0\),
\[
 A(t)=g_{9/4}(t),\quad P'(t)=4t(1-g_3(t)),\quad
 B'(t)=-2(t-1)g_1(t)+2(t-3)g_3(t)+4g_5(t).
\]
Three properties must hold simultaneously.

1. **Curvature.** At the first \(|t_i|\le5/2\), the incoming weight is at least \(1/2\). Here \(P''=4\), \(B''\le0\), \(A''\ge0\) and \(P\ge0\). The [diagonal Hessian entry](../Proofs/BarrierSaddleChain.lean) in the core is at most \(1-2=-1\), including the isotropic quadratic.
2. **Third derivatives.** The coordinate gradient is \(t+B'(t)-uP'(t)-A'(t)z\), with \(z=P(t_{i+1})\) or zero at the end. On the positive gate transition \(t+B'(t)=2-t\le-1/4\), and both remaining terms are nonpositive. Reflection covers negative \(t\). If the whole gradient has norm below \(1/4\), every gate is constant through third order with value zero or one. For either incoming value the other smoothing intervals also force slope magnitude at least \(1/4\). The [scalar argument](../Proofs/BarrierSaddleCritical.lean) thus kills all third derivatives, including the mixed ones. Away from this region [bounded overlap](../Proofs/BarrierSaddleJets.lean) gives a chain third-derivative norm at most \(2^{70}\), independent of \(N\).
3. **Information.** When two consecutive coordinates are small, the corresponding link vanishes on a neighborhood. The quadratic is independent of the hidden axes. Hence small unrevealed coordinates allow replies to be computed from a prefix with one new axis. Beyond the cutoff, even arbitrarily large queries see only the quadratic.

Take \(R=2^{120}(N+\varepsilon M/\delta)\). The [localization estimates](../Proofs/BarrierSaddleLocalization.lean) give \(\|\nabla F\|\ge R/2\) outside the core, global gap at most \(2048N\), and
\[
 \|D^3F\|\le 2^{71},\qquad \|D^3F\|\le 2^{73}\|\nabla F\|.
\]
The [scaled instance](../Proofs/BarrierSaddleInstance.lean) is \(f(x)=aF(\beta x)\) with \(\beta=M/2^{84}\) and \(a=16\delta/\beta^2\). If \(L_0/\delta\) dominates \(\sqrt{L_1}\), use \(2^{71}a\beta^3\le L_0\). Otherwise \(2^{73}\beta^2\le L_1\) pays for the entire third derivative. The [gap and dimension calculations](../Proofs/BarrierSaddleTuning.lean) allow this scale for the full stated budget.

## Randomized queries and the other terms

For each fixed seed, [simulate](../Proofs/BarrierSaddleSimulation.lean) query \(j\) using the first \(j+1\) axes to determine the query point, starting with \(j=0\). Count the output as observation \(b\), even if never queried. A normalized observation of norm at most \(2R\) has at most \(16R^2\) coordinates of magnitude above \(1/2\). The [finite prefix count](../Proofs/BarrierSaddleCounting.lean) over ordered distinct axes bounds the fraction of embeddings with any such hit in the hidden suffix by \(1/4\). For the rest, induction gives exactly the true execution. Its final point has either curvature at most \(-16\delta\) inside or gradient norm at least \(16\varepsilon\) outside.

If every embedding succeeded, the mean of \(\delta\|\nabla f(X)\|+\varepsilon\kappa\) would be at most \(2\varepsilon\delta\) for each. The average across embeddings at every seed is at least \(12\varepsilon\delta\). [Integrating the finite sum](../Proofs/BarrierSaddleHardness.lean) contradicts this, without requiring measurability of intermediate decisions or choosing an instance after seeing the seed.

The [remaining cases](../Proofs/PointwiseSaddleLower.lean) use the prior [gradient construction](../Proofs/RelativeHessianHardness.lean) with auxiliary initial allowance \(16\varepsilon\) when \(b\ge1\) and \(2^{190}b\le S\). Those instances satisfy the new problem's assumptions, and success would imply the old gradient target. At zero calls use quadratics of curvature \(16\varepsilon^2/\Delta\) centered at opposite points of norm \(\Delta/(4\varepsilon)\). At any common output the two gradient norms sum to at least \(8\varepsilon\).

The new ingredient is compatibility of sequential curvature revelation with pointwise third-derivative control, even at \(L_0=0\). The sequential hiding principle, classical curvature order and prior gradient cost are credited above. Neither a bound for a curvature-only test nor optimal dimension or finite-precision complexity follows from this pair.
