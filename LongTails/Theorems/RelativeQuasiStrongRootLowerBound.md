# When relative error destroys dimension-free root finding

The [lower bound](RelativeQuasiStrongRootLowerBound.lean) concerns the relative precision needed to solve a nonlinear equation. Write $\kappa=L/\mu$. Extragradient tolerates relative error of order $1/\sqrt{\kappa}$ on Lipschitz quasi-strongly monotone equations. We prove a converse for **every randomized oracle algorithm** up to universal factors in the error threshold. At sufficiently large multiples of that same error scale, even reducing expected distance by a factor of four requires a number of calls growing with dimension. The constants separating the two regimes are large.

## Model and theorem

The [setup](../Setups/RelativeQuasiStrongRoot.lean) follows [Vasin et al., arXiv:2503.06628v3](https://arxiv.org/pdf/2503.06628v3), Assumptions 14 and 15. In Euclidean dimension $d$, a map $F$ has a root $z$ with $\Vert x_0-z\Vert\le R$ and satisfies, globally,

$$
\Vert F(x)-F(y)\Vert\le L\Vert x-y\Vert, \qquad
\langle F(x),x-z\rangle\ge\mu\Vert x-z\Vert^2.
$$

The second condition compares each point only with the root and implies uniqueness. A relative error model allows, for example, a fixed biased compression rule with a uniform relative distortion bound. The theorem concerns the full class of such errors and does not assert hardness for any particular compressor. In games the secant inequality applies to a joint field of player gradients, but we make no claim for the smaller class of convex-concave saddle gradients or for pairwise strongly monotone fields. An interacting example is $F(x)=\mu(x-z)+b\sin(\log(1+\Vert x-z\Vert))J(x-z)$ for a skew matrix $J$ of norm one with $2|b|+\mu\le L$. The second summand contributes zero to the secant inequality. Its Lipschitz constant is at most $2|b|$ by splitting the difference at the smaller radius and using the derivative of the logarithm. The hard fields below use different interactions.

The algorithm knows $d,L,\mu,\alpha,R,\varepsilon,x_0$. Each call at an arbitrary point returns one vector $G(x)$ from a fixed function with $\Vert G(x)-F(x)\Vert\le\alpha\Vert F(x)\Vert$. Neither the root nor exact function information is provided. Repetition returns the same vector, so averaging a batch cannot remove bias. The algorithm may randomize, use all previous replies and return any point. Success requires integrable distance and $\mathbb E\Vert\hat x-z\Vert\le\varepsilon$ under the execution law. This target is weaker than a root mean square bound at the same distance scale.

Let $M=4096/\alpha$. Assume $\mu>0$, $0<\alpha<1$, $0<\varepsilon\le R/4$, $\kappa\ge128M^2$ and $d\ge32768M^2$. For every algorithm and every call budget from zero through

$$
\left\lfloor\min\left\{\sqrt{\frac{d}{8192M^2}},
\left(\frac{d}{524288}\right)^{1/3}\right\}\right\rfloor-2
$$

there exists a fixed admissible instance on which success fails. The instance may depend on the algorithm and budget, independently of the realized seed. For integrable distances this means strict excess over $\varepsilon$. The proof uses [actual execution and scaling](../Proofs/RelativeRootLowerBound.lean) and [budget algebra](../Proofs/RelativeRootBudget.lean).

For example, take $\alpha=1/2$, $\mu=R=1$, $\varepsilon=1/4$, $L=128\cdot8192^2$ and any integer $d\ge32768\cdot8192^2$. More generally, the threshold condition is $\alpha\ge4096\sqrt{128/\kappa}$. The necessary call count scales at least as $\min\{\alpha\sqrt{d},d^{1/3}\}$ up to universal factors. The first term controls the small-error regime up to dimensions of order $\alpha^{-6}$. At fixed admissible $\alpha,\kappa$, the bound grows as $d^{1/3}$ for large $d$. No sharp dependence on $d$ or on smaller $\varepsilon$ is asserted.

## Why the threshold matters

[Vasin et al., Theorem 16 and Appendix C](https://arxiv.org/pdf/2503.06628v3) give linear convergence for inexact extragradient at sufficiently small relative error. Here is an explicit comparison under identical access. Set $\eta=1/(8L)$, $\alpha\le1/(16\sqrt{\kappa})$, $y=x-\eta G(x)$ and $x^+=x-\eta G(y)$. With $a=\eta\Vert G(x)\Vert$, $b=\Vert y-z\Vert$, Lipschitz continuity gives $\eta\Vert F(y)\Vert\le2a$ and $\eta\Vert G(y)-G(x)\Vert\le(1/8+4\alpha)a\le a/2$. Expanding the squared distance gives
$$
\Vert x^+-z\Vert^2-\Vert x-z\Vert^2
=-a^2+\eta^2\Vert G(y)-G(x)\Vert^2-2\eta\langle G(y),y-z\rangle
\le-3a^2/4-2\eta\mu b^2+4\alpha ab.
$$
Young's inequality costs $\eta\mu b^2+4\alpha^2 a^2/(\eta\mu)$, with $4\alpha^2/(\eta\mu)\le1/8$. Thus the squared distance contracts by a factor at most $1-1/(16\kappa)$. Two calls per step and $\lceil32\kappa\log(R/\varepsilon)\rceil$ steps suffice for last-iterate distance $\varepsilon$. This calculation explains where the error scale enters the upper bound. The lower bound shows why a different method cannot remove that scale while keeping complexity dimension-free. The interval between the sufficient and necessary constants remains unresolved.

In fixed dimension a finite net still works. Query a radius-$r$ net of the initial ball with $r=\varepsilon(1-\alpha)/(\kappa(1+\alpha))$ and minimize reply norm. The closest net point to the root gives a reply norm at most $(1+\alpha)Lr$, while every reply has norm at least $(1-\alpha)\mu\Vert x-z\Vert$. A maximal separated net uses at most $(1+2R/r)^d$ calls by volume comparison. There is a large gap in dimension dependence.

## Construction and proof

The obstacle is to conceal a unique root without violating either the global secant inequality or the relative precision requirement. A common nonzero offset would be detectable by querying at a zero of the visible field. We construct a visible field with large displacement until the algorithm discovers a long sequence of coordinates. We then hide the root along a separate direction. The construction uses attraction in that direction quadratic in the ratio between the displacement scale and the root radius.

Work first at radius $M$ with initial point zero. At budget $k$, let $K=k+2$ and $\delta=1/\sqrt{\max\{M^2,64K\}}$. Choose $K$ distinct coordinate axes, the first $k+1$ for a chain and the last for the unit vector $e$. The [embedding](../Proofs/RelativeRootEmbedding.lean) projects the input of the chain onto the radius-32 ball. This internal projection leaves the algorithm's query set unrestricted.

For projected chain coordinates $u_i$, subtract the projection of $u_i$ onto $[-\delta,\delta]$, then clip to $[-1,1]$, giving $v_i$. Put $s_i=\sqrt{\sum_{j\ge i}v_j^2}$. The vector $T(x)$ starts with 1 and has coordinate $i+1$ equal to $4v_i\max(0,\min(1,3-s_i))$ along the chain, with zero entries elsewhere. The [suffix estimates](../Proofs/RelativeRootChain.lean) give $\Vert T\Vert\le13$ and Lipschitz constant 50 uniformly in chain length. All contributing entries lie in a suffix of squared mass at most 9. Bounding changes of the gates against the mass of the active suffix avoids a factor growing with $k$.

For $\Vert x\Vert\le32$ with last chain coordinate at most $\delta$ in magnitude, $\Vert x-T(x)\Vert\ge1/4$. Otherwise induct backward from the zero final clipped entry. If the next suffix has squared mass at most $1/4$, the current one has mass at most $5/4$ since $|v_i|\le1$. Thus every remaining gate is one. In the next suffix there was no saturation and $u_j^2\le2v_j^2+2\delta^2$. Comparing that suffix of the response to the input gives
$$
16s_i^2\le2\Vert x-T(x)\Vert^2+4s_{i+1}^2+4(k+1)\delta^2,
$$
which propagates $s_i^2\le1/4$. At the first entry this contradicts closeness to 1. The argument also covers a one-coordinate chain.

Write $h=\langle e,x\rangle$, $y=x-he$ and $q=\min(1,|h-M|/M)$. The [true field](../Proofs/RelativeRootField.lean) is
$$
F_0(x)=y-qT(x)+\frac{256}{M^2}(h-M)e.
$$
Its root is $Me$. It is 128-Lipschitz. Orthogonality gives the secant product $\Vert y\Vert^2-q\langle T(x),y\rangle+256(h-M)^2/M^2$. The cross term costs at most $13|h-M|\Vert y\Vert/M$, leaving at least $\Vert x-Me\Vert^2/M^2$ by completing the square. In original units put $t=M/R$ and use $F(x)=(\mu M^2/t)F_0(t(x-x_0))$. This gives the claimed global constants.

The [fixed oracle](../Proofs/RelativeRootOracle.lean) tries to return $x-T(x)$ in normalized units, falling back to $F_0(x)$ whenever the relative bound fails. Its candidate discrepancy is at most $14|h|+256/M$. For near queries with both hidden final coordinates small, this is at most $270/M$ and the true norm is at least $1/8$. For $\Vert x\Vert>32$, small hidden height after projection gives $|h|\le\Vert x\Vert/M$. The discrepancy is then at most $22\Vert x\Vert/M$ while the visible norm is at least $\Vert x\Vert-13$. Thus the candidate is valid on both kinds of simulated queries. This explains why arbitrarily large probes do not circumvent the construction.

The [finite hiding argument](../Proofs/RelativeRootHiding.lean) uses the repository's counting method for coordinate injections. For each fixed algorithm seed, simulate the next query using only the already exposed prefix. If every unexposed projected coordinate has magnitude at most $\delta$, shrinkage zeros the whole unknown suffix. The response requires at most one new axis. Each projected query or output has at most $32^2/\delta^2$ large coordinates. Counting over injections and observation times bounds the bad fraction by $K^2\cdot32^2/(\delta^2(d/2))\le1/4$. On good injections even the output remains at distance at least $M/2$ from the root. This yields a pointwise lower bound on a finite sum of losses. If every instance met the expectation guarantee, integrating that sum would contradict the guarantee. The proof requires no measurability of intermediate adaptive queries and chooses one injection for the whole seed law.

## Comparisons and limits

[Applying Potential Theory to Lower Bounds for Gradient Methods with a Relative Error Oracle, Theorem 4.1](https://arxiv.org/pdf/2611.38643v1) studies linear-span methods on strongly convex quadratics with affine distortion. Its sector bound quantifies deterioration of acceleration. It does not rule out dimension-free methods in the present model. Indeed gradients of smooth strongly convex objectives admit descent for every fixed $\alpha<1$ by taking step $1/L$ and using the smooth upper model. The hard instances here exploit nonlinear, non-gradient interactions.

[Rubinstein, Section 2 and Corollary 4.4](https://arxiv.org/pdf/1606.04550) proves exponential randomized oracle hardness of approximate Brouwer fixed points on a cube in normalized Euclidean norm. That problem supplies neither the root secant inequality nor relative-error replies. The new step here is the conversion of large visible displacement into a hidden, quasi-strongly monotone root with small relative distortion, uniformly over unbounded queries. The Lean proof constructs displacement directly and uses no external hardness assumption. A different proof could seek stronger dimension dependence by scaling the cube by $1/\sqrt{n}$, projecting inputs to it, and embedding its fixed-point problem with an independent random direction for the hidden root. Such a transfer would require controlling adaptive probes and the probability of revealing the root. The displayed polynomial bound leaves that question open.

For the threshold question, the decisive difference from exact-operator Minty bounds such as the [Euclidean weak-Minty theorem](EuclideanWeakMintyLowerBound.md) is that the field here has positive quasi-strong monotonicity and the oracle can hide information through bias. Exact extragradient already has a dimension-independent linear rate on this smaller field class.

The contribution is the transition in **dimension-free solvability**, under the same relative access and root-distance criterion as the upper analysis. It addresses an inferred gap between an algorithmic tolerance guarantee and an all-algorithm obstruction. It does not establish a sharp constant, an optimal fixed-dimensional complexity, or a comparable barrier for monotone operators. The mathematical evidence for significance is the universal obstruction together with the matching threshold scale, independently of formal verification or any venue decision.
