# Polynomial acceleration with fixed adversarial relative gradient error

[Main Lean theorem](ConstantPrecisionAcceleration.lean) · [Existing setup](../Setups/RelativeErrorSmoothConvex.lean) · [Recursive algorithm](../Algorithms/SparseEnvelope.lean) · [Direct algorithm](../Algorithms/DampedAccelerated.lean)

## Question and result

Can a gradient-only method improve the exponent of the smooth convex objective-error bound when the relative error of every gradient is a fixed positive constant, however many queries are made? The theorem gives a positive answer for sufficiently small constants. For example, at relative error \(10^{-4}\) the number of gradient calls is \(O(T^{0.942})\), and at \(10^{-6}\) it is \(O(T^{0.752})\), where \(T=\max\{2,LR^2/\varepsilon\}\). Both comparisons are asymptotic. The constants make the crossover very large.

The setup is unchanged. On a real Hilbert space, including arbitrary finite dimension, a differentiable convex function satisfies
\[
0\le f(y)-f(x)-\langle\nabla f(x),y-x\rangle\le (L/2)\|y-x\|^2.
\]
A minimizer \(u\) exists with \(\|x_0-u\|\le R\). Public inputs are the space, the starting point \(x_0\), \(L>0\), \(R\ge0\), \(\varepsilon>0\) and \(0\le\alpha<1\). Each reply \(h\) at \(y\) obeys
\[
\|h-\nabla f(y)\|\le\alpha\|\nabla f(y)\|.
\]
The inequality holds for every history and oracle seed. Bias, discontinuity and dependence on past queries are permitted. No objective values, minimizer, exact proximal map, independence, distributional tail, bounded domain or strong convexity are required. The setup allows unrestricted algorithms. The constructed algorithm is deterministic. Its returned point satisfies \(f(\widehat x)-f(u)\le\varepsilon\) for every seed sequence, hence almost surely under the product of algorithm and oracle laws used by the template.

For example, \(f(x)=\sum_j w_j\log\cosh(a_j^\top(x-u))\) for positive weights and dense nonorthogonal vectors has interacting coordinates, variable curvature, and smoothness at most \(\sum_j w_j\|a_j\|^2\). It need not be strongly convex. In any dimension, rounding each nonzero gradient component's magnitude down to the nearest power of \(1+\alpha\) for positive \(\alpha\) gives a biased oracle satisfying the bound by summing squared component errors. This example presumes unrestricted exponent range. The cost model counts vector calls, without pricing arithmetic or bits.

## Explicit budget and improvement regime

Put \(V=LR^2/((1-\alpha)\varepsilon)\) and \(N=\lceil7\sqrt V+11\alpha^2V\rceil\). For \(\alpha\le1/64\) define
\[
a=\max\{2048\alpha^2,1/T\},\qquad
d=\left\lceil\frac{\log T}{-2\log a}\right\rceil,\qquad
k=16T^{1/(2d)},\qquad B=\lceil16k\log k\rceil.
\]
The budget is \(\min\{N,2(4B)^d\}\) in this range and \(N\) otherwise. The direct branch, including ties, is [damped acceleration](AcceleratedRelativeErrorConvex.md). The recursive branch runs only when its bound is smaller. Both choices use only public parameters. The \(1/T\) floor keeps the formula defined at zero error. The direct bound retains the exact-gradient rate there, including zero calls when \(R=0\).

For fixed \(0<\alpha\le1/64\), write \(S=1/(2048\alpha^2)\), \(K=16S\), \(C=4\lceil16K\log K\rceil\). Once \(T\ge S\), \(d\le 1+\log T/(2\log S)\) and \(k\le K\). Consequently
\[
2(4B)^d\le 2C T^{\beta},\qquad \beta=\frac{\log C}{2\log S}.
\]
Whenever \(C<S^2\), this improves the linear-in-\(T\) fixed-error asymptote of the direct bound by a polynomial factor. The condition holds throughout \(0<\alpha\le 10^{-4}\) since \((1024 S\log(16S)+4)/S^2\) decreases for \(S\ge 48828\) and is below one there. The two examples above give \(C=678432528\) and \(11389495426008\), respectively. The excess exponent above one half is \(O(\log\log(1/\alpha)/\log(1/\alpha))\) as \(\alpha\downarrow0\). These are upper bounds. There is no claim of a new exponent for every \(\alpha<1\), a uniform finite-horizon speedup or an optimal dependence on precision.

## Why the recursion can use fixed precision

The [geometry](../Proofs/RecursiveEnvelopeGeometry.lean) and the idea of recursively approximating Moreau envelope gradients come from earlier work in this repository. Each level reduces smoothness by \(q=k^2/256\), with \(q^d=T\). For a child objective \(f\), let \(\mu\) be its smoothness divided by \(q\). At center \(c\) write \(p=\arg\min_x f(x)+\mu\|x-c\|^2/2\). The exact envelope gradient is \(\mu(c-p)\). The solver starts \(x=z=c\), uses \(t=1/k\), queries the child at \(y=(x+tz)/(1+t)\), and updates
\[
z'=z-t(z-c+h/\mu),\qquad x'=(1-t)x+tz'.
\]
It returns the last primal state \(x\) for a recovery solve and \(\mu(c-x)\) for a gradient request. Starting at the top center \(x_0\), recovery passes each returned primal state down as the next center. The final state is a point for the original objective.

The first ingredient is a two-term accuracy invariant. Set \(A=t/32\), \(\rho=1-t/4\). At any level, a gradient request with extra iteration count \(i\) certifies, for true gradient \(v\),
\[
\|h-v\|^2\le A\|h\|^2+A\rho^i\|v\|^2.
\]
The physical oracle satisfies even the first term alone since \(128\alpha^2\le t\) and \(\|v\|\le2\|h\|\). The coefficient on the reply itself is unchanged at every depth. The decaying second term lets a finite solve leave transient error.

For the [energy estimate](../Proofs/SparseEnvelopeEnergy.lean), translate \(p\) to zero and divide function and gradient by \(\mu\). In these coordinates define \(\phi\) by subtracting the tangent at zero from the normalized objective, \(G=\nabla\phi(y)\), \(e=h/\mu-c-G\) and \(r=z+e+G\). With \(W(z)=\|z\|^2-A\|c-z\|^2\), use
\[
U=2\phi(x)+W(z)+\tfrac{t}{16}\|x-z\|^2.
\]
The negative term is essential. Since \(z'=z-tr\),
\[
t\|h/\mu\|^2=\|c-z'\|^2-(1-t)\|c-z\|^2+t(1-t)\|r\|^2.
\]
This cancels the persistent part of the error precisely. Convexity at zero and at \(x\), followed by smoothness at \(y\), gives a linear term \(2t\langle G,z'\rangle\). Combining it with the momentum norm leaves negative terms \(-t(1-t)\|z+e\|^2-t^2\|G\|^2\). The last term of \(U\) controls the separation of the two states. Using \(qt^2=1/256\) yields
\[
U'\le(1-t)U+2t A\rho^i\|c\|^2.
\]
The [trajectory induction](../Proofs/SparseEnvelopeTrajectory.lean) bounds \(U_i\) by \((q+2)\rho^i\|c\|^2\) and \(W(x_i)\) by twice that amount, using convexity of \(W\). After \(B+m\) steps these estimates imply the same accuracy invariant for the parent with extra count \(m\). The [inner proof](../Proofs/SparseEnvelopeInner.lean) also yields \(f(x)\le f(p)+\mu\|p-c\|^2/2\) in original coordinates. Thus recovery never increases the error bound. The top envelope gap at \(x_0\) is at most \(LR^2/(2q^d)\).

The second ingredient is the allocation of work. Step \(i=0,\ldots,B+m-1\) requests exactly extra count \(i\) from its child. Giving every child the same highest precision would make the required iteration counts grow with depth. The actual physical-call recurrence is
\[
C_0(m)=1,\qquad C_{j+1}(m)=\sum_{i=0}^{B+m-1}C_j(i).
\]
With \(s=1-1/(2B)\), \(s^B\ge1/2\) and the geometric sum give \(s^m C_j(m)\le(4B)^j\). [Summing](../Proofs/SparseEnvelopeCost.lean) the recovery calls \(C_j(0)\) over all levels costs at most \(2(4B)^d\). The [execution proof](../Proofs/SparseEnvelopeGuarantee.lean) tracks the physical reply index through the nested plans. The template uses the full allocated budget, querying \(x_0\) after the plan ends without changing its output. No exact inner solve or uncounted validation call occurs.

## Closest guarantees and limits of the comparison

The following comparisons concern physical single-vector calls and objective gap, with the same relative tolerance unless indicated. The cited arXiv versions are preprints. The literature check extends through 12 December 2026 UTC.

* [Kornilov et al., v1, Theorem 3.1](https://arxiv.org/pdf/2310.00506v1) analyze intermediate gradient methods for smooth convex objectives. Their displayed bound includes an \(\alpha^2LR^2\) term independent of the iteration count. That estimate alone cannot certify arbitrarily small error at fixed precision.
* [Vasin and Gasnikov, March v1, Theorem 9.3](https://arxiv.org/pdf/2603.12376v1) require \(\alpha\le(2T)^{-\tau}/9\) in the large-\(T\) regime. At fixed positive error this forces \(\tau=O(1/\log T)\), so the \(T^{1-\tau}\) term remains linear up to a constant. [Vasin, Tyurin and Gasnikov, October v1, Theorems 3.2–3.3 and Remark 3.1](https://arxiv.org/pdf/2610.24863v1) include composite error and adaptive smoothness estimation. Even setting additive error to zero, the strongly convex factor for condition number \(\kappa\) in Theorem 3.2 is \(\max\{\sqrt\kappa,9\alpha^2\kappa\}\). This uses the known-\(L\) specialization. Their adaptive Theorem 3.1 uses \(\kappa_*=L_*/\mu\) and a line search with values. Ordinary regularization at curvature of order \(\varepsilon/R^2\) leads to \(\kappa\) of order \(T\). Even granting the corresponding relative oracle for the regularized problem leaves a linear term. In fact, adding the regularizer gradient can make the true sum vanish while the error stays nonzero. The analysis here treats that cancellation explicitly.
* A stronger direct baseline for this oracle is the [existing damped bound](AcceleratedRelativeErrorConvex.lean), whose full formula is retained. [Two-level acceleration](TwoLevelRelativeErrorConvex.md) has a branch of order \((\alpha^{-2}+\sqrt T+\alpha^4 T)\log(1/\alpha)\) as an upper bound. Its displayed call count remains linear for fixed positive \(\alpha\) as \(T\) grows, but may be smaller at intermediate accuracies. Our minimum includes only the direct baseline. The [growing-depth](RecursiveRelativeErrorConvex.md) and [last-distance](NearAcceleratedPolylogPrecisionRelativeErrorConvex.md) constructions obtain near-half exponents with tolerances that vanish with accuracy. The latter requires \(\alpha\le 1/[100(33(1+\log(2+LR^2/\varepsilon)))^{12}]\). Its [absorption estimate](../Proofs/SharpDistanceEnergy.lean) requires squared precision at most \(\tau t/2\), where the allowed per-level slack \(\tau\) tends to zero with depth. Retuning the inner length cannot satisfy that condition at fixed positive precision and unbounded depth. Even keeping only a constant number of levels leaves the fixed-error obstruction to taking the smoothing ratio arbitrarily large in that proof. Here the signed radius cancels persistent error and the allocation by step index makes finite transient error affordable. Neither batching identical biased replies nor clipping can remove a fixed angular bias. These are limitations of specific reductions, not lower bounds for all earlier algorithms.

### Relation to proposed lower bounds

[Theorem 10.2 and Appendix G.4 of the March preprint](https://arxiv.org/pdf/2603.12376v1) propose a restriction that would rule out polynomial acceleration at fixed relative error, including a bound of one on the objective-rate exponent. Appendix G.4 uses the strongly convex lower bound via restarts. [Remark 2.1 of the November follow-up](https://arxiv.org/pdf/2611.38643v1) identifies the incorrect oracle reduction behind that earlier strongly convex argument. A lower bound for a broader inexact model need not hold for its restricted gradient oracle.

The present guarantee gives constructive counterevidence to the fixed-precision oracle-complexity reading of that restriction. For \(C<S^2\), take a sufficiently large horizon \(n\), set \(T=(n/(2C))^{1/\beta}\), and request \(\varepsilon=LR^2/T\) for \(R>0\). The cost is at most \(n\) and the output gap is at most \((2C)^{1/\beta} LR^2/n^{1/\beta}\), with \(1/\beta>1\). The sparse method uses affine combinations of past points and scalar multiples of replies. This follows inductively from its displayed updates, since each simulated gradient is a scaled difference of such points. Its queries, final output and any padding at \(x_0\) therefore lie in the translated span of past physical replies. This inversion concerns a horizon-tuned output. It makes no assertion that every intermediate query of an anytime sequence has this guarantee.

[Theorem 4.1 of the November preprint](https://arxiv.org/pdf/2611.38643v1) proves a different, compatible lower bound for span methods on strongly convex quadratics with fixed affine perturbations. Taking \(\mu=8\varepsilon/R^2<L\), objective error at most \(\varepsilon\) requires distance at most \(R/2\). Their distance bound then requires \(\Omega_\alpha(T^{\gamma})\) calls for large \(T\), with \(\gamma=\pi/(2(\pi-\arcsin\alpha))\) and dimension growing with the horizon. This leaves a substantial gap to \(\beta\). The lower bound concerns span methods and the Lean setup allows arbitrary algorithms. The new theorem establishes an upper bound only.
