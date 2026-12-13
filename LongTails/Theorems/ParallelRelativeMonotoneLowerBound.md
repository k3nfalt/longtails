# A fixed relative error can change the exponent for monotone root finding

[Theorem and budget](ParallelRelativeMonotoneLowerBound.lean) · [Problem and oracle](../Setups/ParallelRelativeMonotone.lean) · [Hard instance](../Proofs/RelativeMask.lean) · [Execution proof](../Proofs/RelativeParallelExecution.lean)

For every fixed relative tolerance \(0<\alpha<1\), finding a zero of a monotone Lipschitz operator can require
\[
\Omega_\alpha\!\left((LR/\varepsilon)^{\pi/(2\arccos\alpha)}\right)
\]
**adaptive rounds**, even with randomized algorithms and parallel queries. At \(\alpha=1/2\) this is a power of \(3/2\). The exact-oracle benchmark is linear in \(LR/\varepsilon\). The lower bound needs high dimension. The dependence of the sufficient dimension on the number of simultaneous queries is only logarithmic.

The significant separation is between two information models for the same root problem. For every algorithm there is an affine, strongly monotone, globally Lipschitz operator and a fixed Lipschitz implementation of its relative-error oracle on which the guarantee fails. The construction selects both maps before the random seed is drawn. It permits arbitrary off-trajectory probes, including probes of unbounded magnitude, and any final output rule.

The case for oral-level significance rests on the combination of three conclusions. An arbitrarily small fixed bias allowance can change the accuracy exponent. The change survives unrestricted randomized exploration even though the same continuous oracle answers every query. And increasing the number of simultaneous probes exponentially in the block size still permits the obstruction at fixed angular slack, provided the displayed dimension condition holds. Together these conclusions rule out recovering the exact-oracle rate by changing algorithms, leaving the span of earlier replies or parallelizing probes in the stated regime. A spectral obstruction for a span method alone would leave all three possibilities open. Determining the matching upper complexity remains a separate question.

## Exact scope

Write \(Q=LR/\varepsilon\). In real Euclidean dimension \(2dm\), presented as \(2d\) blocks of size \(m\), the true map \(F\) satisfies
\[
\langle F(x)-F(y),x-y\rangle\ge0,\qquad
\|F(x)-F(y)\|\le L\|x-y\|,\qquad F(x_*)=0,\quad \|x_*\|\le R.
\]
The origin is the reference point. Every call submits \(P\ge1\) points simultaneously and receives the values of the same function \(G\) at them. For all points,
\[
\|G(x)-F(x)\|\le\alpha\|F(x)\|,\qquad
\|G(x)-G(y)\|\le10L\|x-y\|.
\]
Only \(G\) is observable. No Jacobian, adjoint, true residual, or scalar objective oracle is available. The Lipschitz guarantee on the implementation is an additional regularity property of the hard oracle. Thus the obstruction applies also when that guarantee is dropped. It allows continuous systematic errors and rules out attributing hardness to discontinuous or history-dependent answers.

The parameters \(L,R,\varepsilon\) are positive. Choose a public exponent parameter \(0<p\le1\). Put
\[
\theta=p\pi/2,\quad \beta=\cos\theta<\alpha<1,\quad
s=\sin\theta,\quad K=(Qp/40)^{1/p}.
\]
Require
\[
Qp\ge80,\quad 2d\ge\lceil K\rceil+4,\qquad
m(\alpha^2-\beta^2)\ge1024\log(32d^2P).
\]
The parameter \(p\) selects a lower bound and dimension tradeoff. It imposes no further condition on the operators. For example \(p=1,\alpha=1/2,Q=80,d=3,m=30000,P=1\) is valid. For every fixed positive tolerance the superlinear regime is available by taking \(2\arccos(\alpha)/\pi<p<1\) and increasing \(Q\).

The Lean theorem proves failure at every integer budget
\[
0\le b\le \left\lfloor\frac12\left(\frac{LRp}{40\varepsilon}\right)^{1/p}\right\rfloor.
\]
The target requires an integrable true residual and \(\int\|F(\hat x(\omega))\|\,d\mathbb P(\omega)\le\varepsilon\) under the execution law. The proof bounds a finite average for each seed and then integrates. It also rules out a uniform root-mean-square guarantee at the same accuracy by Jensen's inequality. One round costs \(P\) point evaluations, so a full execution uses \(bP\) evaluations. The sequential call bound takes \(P=1\). Algorithms using fewer queries can pad with repetitions and ignore replies. This result concerns fixed round budgets, with no conversion claimed for expected stopping times or constant-probability accuracy.

For the headline rate take \(p_0=2\arccos(\alpha)/\pi\) and \(p=p_0+1/\log Q\) for sufficiently large \(Q\). Then \((1/p_0-1/p)\log Q=1/(p_0p)\), \(s\) stays bounded away from zero and \(\alpha^2-\beta^2=\Theta_\alpha(1/\log Q)\) by the mean value theorem. Thus \(K=\Theta_\alpha(Q^{1/p_0})\), with sufficient dimension \(O_\alpha(K\log Q\log(KP))\). Constants can deteriorate sharply at the endpoints. Alternatively, \(p=80/Q\) and \(\alpha=(1+\beta)/2\) for \(Q\ge80\) give \(Qp\ge80\) and \(K\ge 2^{Q/80}\). This exponential regime has \(1-\alpha=\Theta(Q^{-2})\) and also requires exponentially growing dimension. The explicit finite-parameter inequality is formalized. These asymptotic readings follow from it.

## Why this problem

Unconstrained variational inequalities include smooth games with rotational interactions. For example, take \(u=x-x_*\) and \(F(x)=Su+A^\top\tanh(Au)\) with skew-symmetric \(S\), dense nonorthogonal rows of \(A\), and componentwise hyperbolic tangent. The symmetric part of the Jacobian is positive semidefinite and \(L=\|S\|+\|A\|^2\) suffices. A fixed linear distortion \(G=(I+D)F\) with \(\|D\|\le\alpha\) already illustrates the oracle class. The lower bound uses a nonlinear implementation of the oracle and an affine true map. It makes no claim that linear distortions alone are equally hard. The nonlinear example illustrates the problem class, while the actual hard maps exploit rotations across coordinates. A scalar monotone map cannot produce the complex angles used below.

Relative error on the whole operator follows [Vasin et al., arXiv:2503.06628v3](https://arxiv.org/abs/2503.06628v3), especially the Nash equilibrium discussion around Assumptions 14–15, equation (9), and Theorem 16. Their Theorem 16 gives a distance contraction for inexact extragradient under quasi-strong monotonicity when the tolerance is below a constant times \(\sqrt{\mu/L}\). Each step makes two operator evaluations. In the hard family here \(\mu=8\varepsilon/R\), so the sufficient tolerance vanishes as \(Q\) grows. Their method-specific instability examples do not exclude algorithms that choose different queries. Separate relative error bounds on individual partial gradients are stronger than the joint norm bound used here.

## What changes in the proof

**From acute to obtuse angles.** Let \(T=b\), \(r=1-1/K\), \(\mu=8\varepsilon/R\), and \(c=rLp/5\). The [spectral construction](../Proofs/RelativeSpectralModel.lean) starts with
\[
w(z)=\mu-c(1-z)^p/z,\qquad |z|=1.
\]
The power uses the principal branch. The scale uses \(p\le\sin(p\pi/2)\) by concavity of sine, so \(\mu+2c/s\le L/10+2L/5=L/2\). The identity \(\mu r=c(1-r)^p\) places a zero at the interior point \(r\). The [angle estimate](../Proofs/RelativeSector.lean) gives \(\operatorname{Re}v\ge-\beta|v|\) for \(v=-(1-z)^p/z\). Indeed the phase can be taken as \((p-2)\arg(1-z)\). This allows the observed spectrum to extend into the left half-plane even though the true operator is strongly monotone.

For \(\operatorname{Re}v\ge0\), keep \(v\). Otherwise replace it in the true spectrum by \(a=i\,\mathrm{sign}(\operatorname{Im}v)|v|/s\). The imaginary component of \(v\) has magnitude at least \(s|v|\), so \(|v-a|\le\beta|a|\). Shifting both by \(\mu\) after scaling by \(c\) gives true and observed real-linear maps \(A,B\) diagonal in complex coordinates. They obey
\[
\langle u,Au\rangle\ge\mu\|u\|^2,\quad \|A\|\le L/2,\quad
\|(B-A)u\|\le\beta\|Au\|,\quad \|B\|\le L.
\]
This realization is critical. An arbitrary matrix with an unfavorable spectrum need not approximate any monotone operator with the required relative guarantee.

**A finite certificate.** The [quadrature proof](../Proofs/SectorQuadrature.lean) uses real parts of the \(T+1\) functions
\[
z^{T-j}\big(\mu z-c(1-z)^p\big)^j,\qquad 0\le j\le T.
\]
They are holomorphic inside the disk and continuous on its closure. By separation and the maximum modulus principle applied to the exponential of a linear combination, their real values at \(r\) lie in the convex hull of boundary values. Carathéodory gives at most \(T+2\) atoms with weights \(w_i\). With zero-weight padding, take \(x_* = R(\sqrt{w_i})_i\) and \(y=(\sqrt{w_i}\overline{z_i^T})_i\). The unit vector \(y\) annihilates \(B^j x_*\) for \(1\le j\le T\), yet \(\langle y,x_*\rangle=Rr^T\ge R/2\). Gram–Schmidt identifies the coordinates in each successive span, taking explicit account of zero vectors. These spans constrain the information revealed by the oracle. The algorithm itself need not obey a span restriction.

**Hiding directions at every scale.** Embed each of the \(2d\) real basis vectors as an independent normalized sign vector in its own block. Write \(U\) for the resulting isometry, \(h=U^*x\) and \(e=x-Uh\). In those coordinates define
\[
F(x)=UA(h-x_*)+Le,\qquad
G(x)=Lx+U\big[B(\tilde h-x_*)-L\tilde h\big].
\]
Here \(\tilde h_i\) soft-thresholds \(h_i\) at \(\delta\|e_i\|\), with \(e_i\) the orthogonal part in the same block and \(\delta=\sqrt{\alpha^2-\beta^2}/4\). The actual root is \(Ux_*\). By [the block estimates](../Proofs/RelativeBlocks.lean), \(\|\tilde h-h\|\le\delta\|e\|\). Thus
\[
\|G(x)-F(x)\|\le\beta\|A(h-x_*)\|+2\delta L\|e\|
\le\alpha\sqrt{\|A(h-x_*)\|^2+L^2\|e\|^2}.
\]
Using the orthogonal part makes the threshold vanish on the hidden subspace itself, including at the root. Scaling the threshold with the probe prevents an algorithm from exposing directions by multiplying its queries by large constants. The global Lipschitz bound follows from a factor-four bound for the thresholded map.

**Adaptive parallel queries.** The [simulation](../Proofs/RelativeParallelHiding.lean) truncates the input coordinates to the current span. Its correction lies in the next span, so the state before a round is independent of every unrevealed sign block. Resampling one such block bounds the fraction of large correlations by \(2\exp(-m\delta^2/8)\) even for adaptively generated probes. A union bound over the \(P\) simultaneous points, the \(2d\) blocks and \(T+1\) stages including the output costs at most \(1/4\). Outside those events the truncated and real replies coincide. The output's thresholded projection remains at least \(R/2\) from the hidden solution. The complementary part is itself charged in the true residual, yielding \(\|F(\hat x)\|\ge\mu R/4=2\varepsilon\). The finite average is at least \(3\varepsilon/2\). The execution proof integrates this inequality for an arbitrary seed law assuming all instances succeed, which is contradictory. The budget and dimension estimates are [proved separately](../Proofs/RelativeParallelRates.lean).

## Comparison and limitations

* [Tran-Dinh, arXiv:2302.04099v2, Theorem 3.1, equation (9)](https://arxiv.org/abs/2302.04099v2) gives the exact benchmark on the entire operator class here. Set the inclusion term to zero, take \(\rho=0\), \(\gamma=1/(2L)\) and start at zero. Since \(\|F(0)\|\le LR\), the bound becomes \(\|F(x^k)\|^2\le40L^2R^2/(k+2)^2\). The AEG updates use at most two new exact evaluations per iteration plus the initial evaluation. Thus \(O(Q)\) sequential calls suffice deterministically, without differentiability or a stronger accuracy conversion.
* [Rudomanov et al., arXiv:2611.20296v1, Assumptions 2.1–2.3, Definition 2.7 and Theorem 2.8](https://arxiv.org/abs/2611.20296v1) give the linear \(Q\) scale at \(L_1=0\) with exact values. Their deterministic upper bound controls the true residual, while their randomized lower benchmark uses probability at least \(2/3\) and expected calls. Their differential smoothness formulation differs from a global Lipschitz inequality. The affine hard maps here satisfy both. [Yoon and Ryu, ICML 2021, Theorems 1–2](https://proceedings.mlr.press/v139/yoon21d.html) give the exact anchored extragradient squared-residual rate for smooth convex-concave minimax problems. The monotonicity and Lipschitz inequalities in that analysis concern the operator being evaluated. The observed map here need not be monotone.
* [Vasin and Gasnikov, arXiv:2611.38643v1, Theorem 4.1 and Appendix D](https://arxiv.org/abs/2611.38643v1) obtain a relative-error lower bound for gradient-span methods on smooth strongly convex quadratics with fixed affine perturbations. Their constant-factor distance obstruction at fixed tolerance scales as \(\kappa^{\pi/(2\pi-2\arcsin\alpha)}\), with exponent below one. Putting \(\mu\asymp\varepsilon/R\) and using strong monotonicity in a distance-to-residual reduction cannot give the exponent above. The distinction is the rotational component permitted in a monotone equation, and the freedom of the algorithm here. [Azizian et al., AISTATS 2020, Section 4](https://proceedings.mlr.press/v108/azizian20a.html) already develop spectral lower bounds for games. Polynomial approximation and spectral geometry are prior tools. A sector argument alone would leave an unrestricted randomized oracle lower bound unproved.
* [Shamir, arXiv:2609.10874v1, Theorem 1 and Section 3](https://arxiv.org/abs/2609.10874v1) uses randomized rotations for symmetric indefinite linear systems with a different oracle, at a quadratic dimension scale in the query bound. An indefinite symmetric matrix is generally neither monotone nor an admissible relative approximation to a monotone matrix. Treating a batch as sequential would lose a factor \(P\) in the round bound. Related parallel hiding arguments, for example [Liu, arXiv:2611.07675v1, Sections 2–3](https://arxiv.org/abs/2611.07675v1), concern weakly convex stationarity with subdifferential access. The new ingredient here is the simultaneous realization of a wide spectral sector and a fixed, globally Lipschitz relative oracle that hides directions on unbounded queries with only logarithmic dependence on parallel width.

Repeated queries return identical answers. Averaging cannot reduce this bias. Clipping a vector changes its length without correcting its direction. Regularizing by \(\lambda x\) permits a residual bias of size \(\alpha\|F(x)\|\), which need not vanish at a zero of \(F(x)+\lambda x\). In particular, substituting an inexact extragradient theorem that assumes relative accuracy for the regularized operator is unjustified. The lower bound covers algorithms using these operations.

There is no matching upper bound established here. For comparison, a net of the radius-\(R\) ball with mesh \(\varepsilon(1-\alpha)/(L(1+\alpha))\) has at most \((1+2Q(1+\alpha)/(1-\alpha))^{2dm}\) points by volume packing. One point lies within the mesh of a root. Returning the point minimizing \(\|G\|\) gives true residual at most \(\varepsilon\) by the two relative-error inequalities. This uses one evaluation per net point and rounds up the point count divided by \(P\). It is only a dimension-dependent upper benchmark. The result leaves open the optimal rate, the smallest sufficient dimension, the sharp vanishing-error threshold, and the complexity with an affine observed map. It makes no lower-bound claim for gradients of convex functions alone.

The literature comparison was checked through December 12, 2026 UTC, including searches of recent ICML, ICLR and NeurIPS editions and 2025–2026 arXiv submissions and revisions for relative-error oracles, monotone equations, spectral obstructions and parallel lower bounds. Some conference virtual pages were inaccessible. The linked arXiv versions are used as preprints without an assertion of conference acceptance.
