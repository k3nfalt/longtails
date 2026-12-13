# A sharp robustness threshold for dimension-independent root finding

[Theorem and budget](RelativeQuasiStrongMonotoneLowerBound.lean) · [Problem specification](../Setups/RelativeQuasiStrongMonotone.lean) · [Hard field and oracle](../Proofs/RelativeMintyField.lean) · [Execution proof](../Proofs/RelativeMintyLowerBound.lean)

How much systematic relative error can an algorithm tolerate while retaining a complexity bound independent of dimension? For Lipschitz, quasi-strongly monotone equations, the answer is of order \(1/\sqrt{\kappa}\), where \(\kappa=L/\mu\). Below this scale extragradient converges geometrically. Above it even **reducing the root-mean-square distance by a factor of four** can require arbitrarily many queries at fixed \(\kappa\). The lower bound applies to every randomized algorithm, including algorithms with arbitrary probes, memory, and output selection.

## Problem and guarantee

The unknown field \(F:\mathbb R^d\to\mathbb R^d\) has a root \(z\) within distance \(R\) of the given \(x_0\). For all \(x,y\),
\[
 \|F(x)-F(y)\|\le L\|x-y\|,\qquad
 \langle F(x),x-z\rangle\ge\mu\|x-z\|^2.
\]
The second inequality implies uniqueness. It only compares points to the root. Pairwise strong monotonicity would narrow the problem substantially. These are [Vasin et al., v3, Assumption 14](https://arxiv.org/pdf/2503.06628v3#page=11) for nonlinear equations. The oracle returns a single vector \(G(x)\) with
\[
 \|G(x)-F(x)\|\le\alpha\|F(x)\|
\]
at every point, as in their Assumption 15. The same deterministic map answers every call. There are no values, Jacobians, or independent noise samples. This models, for example, an approximate evaluation certified to relative tolerance. No particular rounding implementation is assumed.

Given \(d,x_0,\mu,L,\alpha,R,\varepsilon\) with
\[
 \mu>0,\quad 0<\alpha<1,\quad \alpha^2 L\ge2048\mu,\quad
 0<\varepsilon\le R/4,\quad d\alpha^2\ge262144,
\]
the Lean theorem proves failure of a uniform guarantee
\(\int\|\widehat x-z\|^2\,dP\le\varepsilon^2\) with integrable loss under the execution law, at **every** integer budget from zero through
\[
 \left\lfloor \frac{(d\alpha^2)^{1/3}}{128}\right\rfloor .
\]
The displayed budget becomes positive at \(d\alpha^2\ge128^3\). One call evaluates the entire vector. The instance may depend on the algorithm and budget, and is fixed before sampling the algorithm seed. The [budget proof](../Proofs/RelativeMintyLowerBound.lean) includes a valid parameter witness. At any fixed positive tolerance below one, one can fix a sufficiently large condition number and send dimension to infinity.

## Why this identifies the threshold

[Vasin et al., Theorem 16 and Appendix C](https://arxiv.org/pdf/2503.06628v3#page=32) give the complementary small-error regime for inexact extragradient. Their reference to “Theorem 14” in the statement is read as Assumption 14. For clarity, a direct comparison uses \(\eta=1/(4L)\), \(u=G(x)\), \(y=x-\eta u\), \(v=G(y)\), \(q=x-\eta v\). When \(\alpha\le1/(8\sqrt\kappa)\),
\[
 \|F(y)\|\le(8/7+1/4)\|u\|,\qquad
 \|v-u\|\le(1/4+\alpha(8/7+1.4))\|u\|<0.58\|u\|
\]
for nonzero \(u\). For zero \(u\) we are already at the root. Expanding the square gives
\[
 \|q-z\|^2=\|x-z\|^2-2\eta\langle v,y-z\rangle+
 \eta^2(\|v-u\|^2-\|u\|^2).
\]
Young's inequality charges the error at most
\(\eta\mu\|y-z\|^2+\eta\alpha^2\|F(y)\|^2/\mu\).
Consequently the decrease is at least
\(\eta\mu\|y-z\|^2+\eta^2\|u\|^2/2\ge(\eta\mu/2)\|x-z\|^2\).
This gives deterministic last-point accuracy in \(2\lceil 8\kappa\log(R^2/\varepsilon^2)\rceil\) calls on the common radius and accuracy range. This comparison is separate from the formal lower bound. The comparison leaves a constant-factor gap between \(1/8\) and \(\sqrt{2048}\). Neither constant is optimized.

The obstruction in that analysis is the factor \(\alpha^2 L/\mu\) in the error charge. The lower bound shows why changing algorithms cannot remove this scale. Batching a fixed reply gives exactly the same bias. Clipping and repeated regularized subproblems are included among the adaptive algorithms covered, counting all their calls. Regularizing around a center \(c\) also leaves an error proportional to \(\|F(x)\|\), which need not vanish where \(F(x)+\lambda(x-c)=0\).

## The nonlinear construction

Use coordinates translated by \(x_0\) and scaled by \(R/H\), where \(H=64/\alpha\). For \(n\) allowed calls choose an ordered injection of \(n+1\) distinct coordinate labels. Write \(j\) for the last, \(z=H e_j\) in these coordinates, \(M=H^2/32\), and \(\theta=1/\sqrt{n+1}\).

Start a [rotation recurrence](../Proofs/RelativeMintyField.lean) at \((v,a)=(0,1)\). For each label \(i\) in order set
\[
 t_i=\frac{\pi}{2}\min(1,(|x_i|-\theta)_+),\qquad
 (v,a)\gets(\cos(t_i)(v+a e_i),\sin(t_i)).
\]
Write \(v(x)\) for its final vector. Later coordinates multiply every earlier component. This interaction makes the field nonlinear and nonseparable. Three features matter simultaneously.

* The state has unit squared norm because each label is fresh. For two inputs the new squared state distance equals the old one times \(\cos t_i\cos t'_i\), plus \(2(1-\cos(t_i-t'_i))\). Summing gives a dimension-independent Lipschitz constant of two.
* A second potential gives \(\langle x,v\rangle+a^2\le8+k\theta^2\) after \(k\) rotations. If the angle saturates, the potential resets to one. Otherwise \(|x_i|\le\theta+\sin t_i\), and Young's inequality absorbs the term involving the old \(a\). This controls the radial component even when the query norm is huge.
* At a coordinate below threshold the outgoing scalar is zero. Subsequent below-threshold coordinates make no further change. If the last is small then \(\|v(x)\|=1\). If its magnitude reaches \(1+\theta\) then \(v(x)=0\).

The normalized true field is
\[
 c(x)x-z-Mv(x),\qquad
 c(x)=1+M\left(1-\frac{H}{\max(H,\|x\|)}\right).
\]
The radial correction vanishes on the root ball and contributes nonnegative alignment outside it. Since \(v_j\ge0\), the adverse inner product costs at most \(9M\). Whenever \(v\ne0\) the distance to the root is at least \(H-2\), enough to cover twice that cost. Thus the normalized quasi-strong monotonicity constant is \(1/2\), and the Lipschitz constant is at most \(1+4M\). Multiplying field and reply by \(2\mu R/H\) restores the original units.

For \(\|x\|\ge2H\) the reply is just \(c(x)x\). The true norm is at least \(MH/2\), so omitting both hidden terms fits the tolerance. For smaller queries with \(|x_j|\le\theta\), omit only \(z\). If \(c(x)\le M/32\), expanding the squared norm gives at least \(M^2-18Mc(x)\) since \(\langle z,v\rangle\ge0\). Otherwise \(\|x\|>H\) and \(c(x)\|x\|\ge2M\), while \(H\le M/2\). Both cases give true norm at least \(M/2=H/\alpha\). Else return the true field. This fixed oracle may be discontinuous. The field itself is globally Lipschitz.

For a small-coordinate transcript the next reply depends on the known prefix and at most one fresh label. The [finite prefix averaging argument](../Proofs/FinitePrefixExpectation.lean) counts bad injections, including guesses in the final output. In a ball of radius \(2H\), at most \((2H/\theta)^2\) coordinates exceed threshold. The size condition \(d\ge n+1+2(n+1)^2(2H/\theta)^2\) suffices to leave at least half the injections good for each fixed seed. On them the output misses by at least \(R/2\), including outputs outside the ball. Finite averaging over injections and integration over the seed then rule out the required accuracy. No distribution on the inputs is supplied to the algorithm.

## What the lower bound adds and what remains open

The distinction from the failure examples for particular updates in [Vasin et al., Theorems 9 and 11](https://arxiv.org/pdf/2503.06628v3#page=9) is the quantifier over algorithms. Those saddle examples do not preclude a different algorithm. Here the nonlinear field can keep a large component almost orthogonal to the displacement at all the points seen by an arbitrary algorithm. Omitting the small informative component then fits the relative tolerance. Maintaining that property with bounded Lipschitz and radial constants, even at unbounded probes, is the key step. The result concerns general nonlinear equations. It does not establish such a barrier for gradients, pairwise strongly monotone operators, or convex-concave saddle gradients.

[Vasin and Gasnikov, v1, Theorem 4.1](https://arxiv.org/pdf/2611.38643v1) study span algorithms with affine perturbations on strongly convex quadratics. [Chen et al., v1, Theorems 1.4 and 1.7](https://arxiv.org/pdf/2611.31955v1) lift polynomial barriers to randomized matrix-vector algorithms. For normal systems with a fixed angular gap and bounded conditioning their rates remain dimension independent. A linear field with the root inequality is automatically pairwise strongly monotone. Neither comparison gives the divergence in dimension here.

The power of \(d\) in the Lean theorem is **not claimed sharp**. At fixed parameters, a net of the radius-\(R\) ball with spacing \((1-\alpha)\mu\varepsilon/((1+\alpha)L)\) suffices by selecting the smallest reply norm, since that norm lies between \((1-\alpha)\mu\|x-z\|\) and \((1+\alpha)L\|x-z\|\). Such a net costs exponentially many calls in \(d\).

### Comparison with fixed-point hardness

There is a separate way to see why a stronger dimension dependence is plausible. [Rubinstein, Corollary 4.4](https://arxiv.org/pdf/1606.04550) and the scaling in [Attias et al., v2, Theorem 5.1](https://arxiv.org/pdf/2501.10884v2) give exponential randomized query hardness for constant-accuracy fixed points of bounded-Lipschitz self-maps of a Euclidean ball. Their fields need not satisfy the root inequality. The following reduction explains the connection and the additional work needed. It is a mathematical comparison outside the Lean theorem.

Take such a map \(h\) of the unit ball in the first \(m\) coordinates with hard residual tolerance \(\rho\in(0,1)\). Write \(P\) for projection to this block. In a disjoint \(m\)-dimensional block choose a uniform sign vector \(v\) normalized to length one. Set \(K=8/(\alpha\rho)\), \(\delta=1/(32K)\), \(u=\Pi_{\rm ball}(Px/\delta)\), \(W=u-h(u)\), and let \(g\) be one on \(|\langle x,v\rangle|\le1/2\), then equal to the square of a linear taper to zero at one. Use the field
\[
 F(x)=x-v+ (8K/\alpha)(x-\Pi_{2{\rm ball}}x)+K g(x) W.
\]
Extend \(W\) by zeros. The root is \(v\). Projection is nonexpansive, so the Lipschitz constant is \(O(K^2)\). The radial term has nonnegative alignment. When \(\|Px\|\ge\delta\), \(\langle W,Px\rangle\ge0\). Otherwise the loss is at most \(2K\delta g(x)\). The squared taper gives \(g(x)\le4\|x-v\|^2\). The root inequality then holds with constant at least \(3/4\).

For probes of norm at most three with \(|\langle x,v\rangle|\le1/2\) and \(\|W\|>\rho\), omit \(-v\) from the reply. The norm in the first block is at least \(K\rho-3\) when the projection saturates since the radial correction then has nonnegative inner product with \(W\). In the unsaturated case the radial correction there has norm at most \(8K\delta/\alpha\), so the lower bound \(K\rho-3-1/(4\alpha)>1/\alpha\) suffices. For larger probes one can omit both hidden terms because the radial correction’s norm exceeds \(8K/\alpha\) and the omitted norm is at most \(1+2K\). In all remaining cases answer exactly.

A simulator ignoring the sign block's hidden direction needs at most one call to \(h\) per small probe, reports a \(\rho\)-approximate fixed point if the residual test succeeds, and answers large probes without \(h\). Until a small probe correlates with the hidden direction it agrees with the actual transcript unless it has already found an approximate fixed point. Condition on the simulated queries for a fixed seed and \(h\). The sign tail bound and a union bound put the probability of such a correlation at most \(2(n+1)e^{-m/72}\) for \(n\) probes, including a final guess of norm at most three. Larger guesses cannot be close to the root. Root-mean-square error \(1/4\) gives probability at least \(3/4\) of distance at most \(1/2\) by Markov, which entails correlation at least \(1/2\). Thus in the usual randomized query model with measurable algorithms this route transfers exponential hardness for a possibly much larger universal threshold constant. The direct Lean construction avoids invoking a black-box fixed-point hardness theorem, gives explicit constants and uses finite averaging requiring only output-loss integrability.

### Literature coverage

The search through 2026-12-12 UTC covered official ICML, ICLR and NeurIPS 2025 and 2026 programs, recent arXiv submissions and revisions and earlier cited work on relative errors, spectral lower bounds and fixed points. The arXiv comparisons above refer to the indicated versions. [Krivchenko, Programming and Computer Software 4 (2026)](https://journals.rcsi.science/0132-3474/article/view/466350) discusses robustness of basic methods. Only the abstract was accessible for that article. The novelty assessment concerns the all-algorithm threshold under the stated oracle and root assumptions. It does not rely on priority for an extragradient analysis or on formalization alone.
