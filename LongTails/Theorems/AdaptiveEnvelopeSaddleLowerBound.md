# Why a scale search is necessary for second-order stationarity

[Lower theorem](AdaptiveEnvelopeSaddleLowerBound.lean) · [Upper theorem](AdaptiveEnvelopeSaddle.lean) · [Shared setup](../Setups/EnvelopeSaddle.lean) · [Matching algorithm](../Algorithms/AdaptiveSaddle.lean)

Even knowing the exact order of the tuned complexity does not tell an algorithm how far to move. There can be arbitrarily many possible distances to a stationary point **at the same tuned complexity**. A single query can distinguish at most two groups of remaining scales and possibly find one scale directly. This remains true with access to function values and all second derivatives.

## The common problem

The public data are \(d,\varepsilon,\delta\), with independent positive gradient and curvature tolerances. Queries at arbitrary points return \((f,\nabla f,\nabla^2 f)\). On an unconstrained \(C^3\) objective in \(\mathbb R^d\), return one point \(X\) for which
\[
 \|\nabla f(X)\|\le\varepsilon,\qquad \nabla^2 f(X)\succeq-\delta I
\]
jointly with probability at least \(1-\eta\), \(0<\eta\le1/2\). The event must be measurable under the product of the algorithm and oracle seed laws. There are no span, query-size or output restrictions.

Fix any nonnegative nondecreasing shape \(\ell\) on \([0,\infty)\), positive for positive arguments and with \(\ell(s)/s\) nonincreasing there. For some hidden witnesses \(c,\Delta>0\) the function satisfies, for every \(x\),
\[
 f(0)-f(x)\le\Delta,\qquad \|D^3 f(x)\|_{\rm op}\le L(\|\nabla f(x)\|),\qquad L=c\ell.
\]
Write \(D=\varepsilon^2/\delta\), \(uL(u)=\delta^2,\ u>0\), \(t=\min(\varepsilon,u)\) and \(T=\Delta\sqrt{L(t)/t^3}\). The [scale proof](../Proofs/EnvelopeScale.lean) establishes existence and uniqueness. All witnesses with
\[
 D2^{-K}\le\Delta\le D2^K,\qquad T\le B
\]
are allowed. \(B\ge2^{34}\) and \(K\ge0\) are integers. The shape, risk and indices are private as well. Holding the tuned benchmark fixed separates uncertainty about scale from the difficulty of moving along a long chain. For the pure relative shape and suitable bounds the class includes nonlinear interacting mixtures of cosine and hyperbolic cosine with a dense change of coordinates, as detailed in the [upper note](AdaptiveEnvelopeSaddle.md). Adding a stiff quadratic can give arbitrarily large initial gradients without changing the third derivative.

Let \(J=\lceil\log_2(K+1)\rceil\). For \(d\ge1\) with \(d\ge4B^4\) or \(B\le J\), every randomized algorithm at every integer call budget
\[
 0\le b<1+\left\lfloor\max\{B/2^{330},J/16\}\right\rfloor
\]
fails on some admissible instance fixed before the seed is realized. This includes policies tuned to the class indices because the assertion holds separately for every valid parameter tuple. The [upper theorem](AdaptiveEnvelopeSaddle.md) uses at most \(3(2^{15}B+3J)\) calls deterministically. It brackets a target decrease using full second-order trials, bisects their log scales, then halves only on failed validation. Thus the sharp order is \(\Theta(B+J)\) for the same information, class and joint criterion. We prove two obstructions on different instances. Their maximum suffices up to a factor two.

## Hidden distances at fixed difficulty

Take any unit vector \(e\) and, for \(0\le i<\lfloor K/4\rfloor\), let
\[
 r_i=2^{32+2i}\varepsilon/\delta,\qquad
 f_i(x)=\varepsilon r_i\,\phi(\langle e,x\rangle/r_i).
\]
Both tails must give the same full replies across scales. Even a scale-dependent intercept would reveal the index from a single value. Also a generic smooth change of slope can violate the pure relative condition \(\ell(s)=s\) near a zero gradient.

The [profile](../Proofs/SaddleWindow.lean) uses the [monotone spline](../Proofs/RelativeHessianGate.lean) \(g\) equal to zero up to \(1/10\) and one from \(1/5\) onward. Set
\[
 \phi(z)=-2z+g(256(z-3)+1/10)(z-3)^2
    +g((z-5)/10+1/10)\,[4z-(z-3)^2].
\]
It is \(C^3\), bounded below by \(-16\), and exactly \(-2z\) on the left of 3 and \(2z\) on the right of 6. It agrees with \((z-4)^2-7\) between the transitions. On the first transition the spline slope multiplies a second-order zero, keeping \(\phi'\le-1\). On the second transition the new affine piece lies above the quadratic and both slopes are at least 2. Hence wherever \(|\phi'|<1\), the third derivative vanishes. Globally \(|\phi'''|\le2^{60}\).

The [rescaling](../Proofs/SaddleScaleFamily.lean) takes
\[
 \Delta_i=16\varepsilon r_i,\qquad c_i=\frac{2^{60}\varepsilon}{r_i^2\ell(\varepsilon)}.
\]
Where the third derivative is nonzero the gradient has norm at least \(\varepsilon\), so monotonicity gives the law for every shape. The gap fits the band for \(K\ge128\), and \(\varepsilon c_i\ell(\varepsilon)\le\delta^2\). Thus \(t_i=\varepsilon\) and **every** \(T_i=2^{34}\). This explains the fixed lower cutoff on \(B\). It is sufficient for the proof, with no claim that it is necessary.

The windows \([3r_i,6r_i]\) are disjoint. Outside its window the function agrees locally with one of the two rays \(\pm2\varepsilon\langle e,x\rangle\), which imply identical triples on each side and fail gradient accuracy. For each seed, from any algorithm state, an arbitrary output with no queries left succeeds on at most one index. A query can hit one window and creates at most two common successor states for all other indices. Thus the [decision tree](../Proofs/SaddleDecisionTree.lean) covers at most \(2^{b+1}-1\) indices. If \(16b\le J\) and \(J\ge16\), then \(K\ge128\) and \(3\cdot2^{b+1}\le\lfloor K/4\rfloor\). Averaging over the finite family and the seed gives a fixed failing instance. In particular the cost grows without bound as \(K\) grows at fixed \(B\), even in dimension one. This part only needs the gradient target.

## Why the second-order part still costs order B

For the other branch use the [calibration](../Proofs/SaddleCalibration.lean)
\[
 \Delta=D,\qquad t=\varepsilon/\sqrt B,\qquad
 c=\delta^2/(t\ell(t)).
\]
Now \(t^2\sqrt{L(t)/t^3}=\delta\) and \(T=B\). In this branch curvature can be the bottleneck. For example, with \(\ell(s)=s\) the gradient contribution \(\Delta\sqrt c/\varepsilon\) is only \(\sqrt B\), while \(\Delta c/\delta=B\). The hard instance must enforce curvature failure even if an unseen coordinate has a gradient below tolerance. A uniform bound on the third derivative alone does not ensure admissibility when the gradient becomes small.

Our construction superimposes two chains at different spatial scales **on the same hidden axes**. A product on separate coordinates would permit the gradient of one chain to vanish while the other violates relative growth. Write \(y_i=\langle v_i,x\rangle\) for \(N=b+2\) orthonormal axes, indexed here from 1. Use the repository's [gate](../Proofs/RelativeHessianGate.lean) \(g\), a \(C^3\) monotone spline equal to zero up to \(1/10\) and one from \(1/5\) onward. The [base chain](../Proofs/RelativeHessianGeometry.lean) is
\[
 P(y)=-\Phi(y_1)+\sum_{i=2}^N
 \left[g(-y_{i-1})\Phi(-y_i)-g(y_{i-1})\Phi(y_i)\right],
 \qquad \Phi(r)=\pi/2+\arctan r .
\]
Its [quadratic guard](../Proofs/RelativeHessianGuard.lean) is \(a\|x\|^2/2\), \(a=3\sqrt3/4\). At the first coordinate with \(|y_i|\le1/5\) the guarded gradient component is at most \(-0.7\). When all coordinates exceed that threshold in magnitude, the scalar identity behind the base proof is \(|\Phi'''(r)|\le12|ar-\Phi'(r)|\). The guard cancels the gradient at a zero of the third derivative.

Set \(H=2^{80}\), \(S(z)=g(z)+g(-z)\), \(W(z)=256g(3/25+z/40)\). Subtract the [second chain](../Proofs/SaddleOverlay.lean)
\[
 Q(y)=H^{-2}\left[W(Hy_1)+\sum_{i=2}^N S(Hy_{i-1})W(Hy_i)\right].
\]
Three properties must hold together.

* The gradient perturbation in each hidden coordinate is at most \(1/10\). Only adjacent links contribute, and the factor \(H^{-1}\) survives one derivative. Hence the first small base coordinate still forces gradient norm at least \(1/2\), independently of \(N\).
* At the first coordinate with \(|Hy_j|\le3/20\), the incoming multiplier is at least \(1/2\), \(W''(Hy_j)\ge48\), and the outgoing term is nonnegative since \(S''(Hy_j)\ge0\) and \(W\ge0\). Two derivatives cancel \(H^{-2}\). Thus the diagonal of \(Q\) is at least 24, while the guarded base diagonal is at most 8 there. The combined Hessian has a unit direction with curvature at most \(-16\).
* When all \(|y_i|\ge1/5\), the second chain is locally constant. This preserves the scalar cancellation wherever the base chain could have arbitrarily small gradient. Elsewhere the gradient floor converts a dimension-independent third-derivative estimate into relative control. The absolute estimate uses the bounded overlap of adjacent coordinates in the trilinear form.

See [profile estimates](../Proofs/SaddleProfiles.lean), [coordinate estimates](../Proofs/SaddleCoordinates.lean) and [combined bounds](../Proofs/SaddleCore.lean). In particular, the fast chain's own gate transitions are protected by the slower chain's gradient.

Multiply \(P-Q\) by a smooth cutoff equal to one inside radius \(R=2^{75}(N+\varepsilon/t)\) and zero beyond \(2R\). Leave the guard intact. For this function \(F\), [localization](../Proofs/SaddleLocalization.lean) yields
\[
 F(0)-F(x)\le10N,\quad
 \|D^3F\|\le\min\{2^{152},2^{153}\|\nabla F\|\},\quad
 \|\nabla F(x)\|\ge\|x\|/2\quad(\|x\|\ge R).
\]
The last estimate excludes exterior outputs even when gradient accuracy is loose.

Write \(\rho=\sqrt{L(t)/t^3}\). For \(b\ge1\) take
\[
 f(x)=\frac{2^{320}}{\rho} F\!\left(\frac{t\rho}{2^{160}}x\right).
\]
The gradient multiplier is \(2^{160}t\) and the curvature multiplier is \(t^2\rho\). The two third-derivative estimates give the required envelope everywhere via \(L(r)\ge L(t)\min\{1,r/t\}\) for \(r\ge0\). The gap fits since \(10N2^{320}\le T\). Either \(t=\varepsilon\), so a hidden coordinate forces excessive gradient, or \(t^2\rho=\delta\), so it forces excessive negative curvature. The [scaling proof](../Proofs/SaddleScaling.lean) therefore requires every successful output in normalized coordinates to lie within radius \(2R\) and have every hidden projection larger than \(2^{-85}\) in magnitude.

## Arbitrary queries and random seeds

Choose the axes by an injection into the ambient coordinate set. The [simulation](../Proofs/SaddleSimulation.lean) retains only a prefix, exposing at most one new axis per call after the first initially available axis. A query beyond \(2R\) receives a common quadratic reply. Within \(2R\), if every as yet hidden projection has magnitude at most \(2^{-85}\), omitted links of both chains vanish on a neighborhood. This establishes exact equality of values, gradients and entire Hessians, even for adaptive queries. The arbitrary final output is included as an additional observation.

For a fixed seed, a vector of norm at most \(2R\) has at most \((2R)^2/2^{-170}\) large coordinates. With \(D=d/2\) the finite injection count uses \(D+N\le d\) and \(3(b+1)N(2R)^2/2^{-170}\le D\). Both follow from \(N\le T/2^{165}\) and the high-dimensional condition. At most one third of injections can succeed. [Finite averaging](../Proofs/SaddleAveraging.lean) integrates success indicators over the actual product law if all events are measurable. Otherwise an instance already fails the specification. Intermediate queries need no measurability assumption. The contradiction uses \(1-\eta\ge1/2\).

At zero calls, three quadratics with curvature \(3\varepsilon/r\) and collinear centers \(0,re,2re\), \(r=\Delta/(8\varepsilon)\), have disjoint gradient-success balls, admissible gaps and zero third derivatives. [Hardness and tuning](../Proofs/SaddleHardness.lean) cover all integer budgets below the polynomial threshold. When \(J\ge B\) the scale argument alone covers the entire lower budget.

## What the comparison establishes

The information argument has precedents. [Chewi, Bubeck and Salim, §2.4 and Theorem 5](https://arxiv.org/abs/2209.07513v2) obtain logarithmic hardness for one-dimensional smooth stationarity with values and gradients. [Zhou and Suzuki, Theorem 6.1, Lemma 6.2 and Appendix E.1](https://arxiv.org/abs/2610.16295v1) obtain logarithmic hardness with all derivatives up to order \(p\) using a periodic hidden interval. Their scales are fixed. For \(p=2\) with Lipschitz Hessian the dimensionless ratio inside their logarithm is at most \(L_2^{1/3}\Delta^{2/3}/\varepsilon\), the two-thirds power of the uniform gradient benchmark. Substitution gives no divergence at fixed \(T\). The variable scales here preserve **both** full affine replies and exact relative control through each turn. [Carmon and Hinder, Theorem 2](https://arxiv.org/abs/2402.10898v3) also use a geometric packing and noisy binary search for adaptation to distance in stochastic Lipschitz convex optimization. That oracle and error comparison do not imply a lower bound for deterministic full jets.

[Jiang et al., Theorems 4.1 and 5.1](https://arxiv.org/abs/2612.08428v1) lower-bound the multiplicative price of adaptivity for two restricted deterministic trust-region classes finding first-order stationary points under rectangular gap and Lipschitz uncertainty. The present additive comparison fixes an upper level of tuned complexity, allows arbitrary randomized methods and requires simultaneous second-order accuracy. The upper note derives a separate ratio for specified rectangular ranges under our joint accuracy and oracle model. [Fang, Marumo and Takeda, Corollary 1 and §7](https://arxiv.org/abs/2607.10741v1) obtain the affine polynomial terms plus initialization logarithms and ask about necessity of relative terms. [Concurrent PR #342](https://github.com/k3nfalt/longtails/pull/342) addresses the tuned affine question with public constants and two expected errors. Its [hard family](https://github.com/k3nfalt/longtails/blob/c9ca286b1a7e216d685cd88a279febd3549c2b7b/LongTails/Theorems/PointwiseSaddleLowerBound.md) already supplies simultaneous absolute and relative estimates. The same envelope comparison above can transfer such estimates even to nonaffine laws. The tuned affine powers and this transfer are not our priority claim. Separate expected errors alone would require a probability conversion, and the tuned construction by itself gives no growing lower bound at fixed \(T\). Our contribution is the matched cost of hiding both scales under a single oracle model and the same tunable success criterion.

[Carmon, Duchi, Hinder and Sidford, v3, Theorem 2](https://arxiv.org/abs/1710.11606v3) with derivative order two supplies the classical gradient term. [Arjevani et al., v1, Theorem 6, its noiseless discussion and Appendix G.2](https://arxiv.org/abs/2006.13476v1) give classical curvature hardness for zero-respecting methods. [Chen et al., v2, §6.1, Lemmas 3–4](https://arxiv.org/abs/2610.16832v2) give a deterministic hard family for unrestricted randomized queries in their sample-reuse analysis, including a stronger joint oracle. They enforce uniform Hessian smoothness and further boundedness conditions and obtain order \(\delta^{-3}\) for fixed positive scales and small tolerances. We claim neither the classical powers nor the general idea of robust curvature chains.

The dimension threshold for the polynomial branch is sufficient. We leave open the optimal dependence in smaller dimensions when \(B>J\), the best constants, and extensions to noisy or Hessian-vector oracles. The scale term dominates only for very large uncertainty, though the absence of any dependence on the initial gradient matters even for bounded uncertainty.

The literature search through 19 December 2026 UTC covered public 2025 and 2026 ICML, ICLR and NeurIPS title indexes, recent arXiv submissions and revisions, and older cited work. Some virtual conference pages were inaccessible to search. We used the public catalogues and primary manuscripts and treat the cited Fang, Jiang, Zhou–Suzuki and Chen manuscripts as preprints. The adaptation gap is inferred from the scopes and proofs above. We found no prior matched characterization for this model.
