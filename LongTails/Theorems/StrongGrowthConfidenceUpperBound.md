# The price of confidence under strong growth

[Upper theorem](StrongGrowthConfidenceUpperBound.lean) · [Setup](../Setups/StrongGrowthConfidence.lean) · [Algorithm](../Algorithms/StrongGrowthConfidence.lean) · [Lower theorem](StrongGrowthConfidenceLowerBound.lean) · [Hard instances](StrongGrowthConfidenceLowerBound.md)

## What changes at high confidence

For smooth nonconvex optimization with a fresh stochastic gradient per call, write
\[
 T=L\Delta/\varepsilon^2,\quad D=\log(1+1/B),\quad \ell=\log(16/\delta).
\]
The [executed plan](../Proofs/StrongGrowthExecution.lean) returns a single measurable point \(X\) with
\[
 \Pr\{\|\nabla f(X)\|\le\varepsilon\}\ge 1-\delta
 \quad\text{within}\quad
 \left\lceil 2^{88}\left[(1+B)T+\frac{\sqrt T\,\ell}{D}\right]\right\rceil
\]
gradient calls. At \(B=0\) the fractional term is zero by continuity and by Lean's division convention. The confidence cost vanishes for exact gradients. The constants in these proofs are large.

The [companion bound](StrongGrowthConfidenceLowerBound.md) makes this the minimax order, with no logarithmic gap, for \(T\ge 2^{26}\) and \(d\ge 2^{40}(1+(1+B)T)^4\). It uses exactly the same oracle, parameters and returned-point criterion. The upper theorem holds for all finite dimensions and \(T\ge1\). Both require \(0<\delta\le1/16\). The lower dimension requirement is independent of confidence. Tightness in smaller dimensions is open here.

For \(B>0\), confidence becomes rate determining when \(\ell\) exceeds order \((1+B)D\sqrt T\). At \(B=1\), all the way to \(\delta=\exp(-\sqrt T)\), order \(T\) calls suffice. At \(\delta=\exp(-T)\) the answer is order \(T^{3/2}\). A single reliable relative measurement would cost only order \(T\) then. This separation between estimation and search persists with arbitrarily small positive relative variance. For \(B\ll1\) the marginal cost per unit log confidence scales as \(\sqrt T/\log(1/B)\), and for \(B\gg1\) as \(B\sqrt T\).

## Model and motivation

The public parameters are \(d,L,B,\Delta,\varepsilon,\delta,x_0\), with dimension \(d\ge0\), \(L,\Delta,\varepsilon>0\) and \(B\ge0\). The differentiable objective on Euclidean space has \(L\)-Lipschitz gradient, finite infimum \(f_*\) and \(f(x_0)-f_*\le\Delta\). Neither \(f_*\) nor function values are given. Each query at \(x\) receives only \(g(x,\xi_k)\), with fresh IID samples of arbitrary law \(p\), independent of the algorithm seed. The [ABC specification](../Setups/AbcNoiseNonconvex.lean) at \(A=C=0\) requires joint measurability, integrable replies and squared errors, and
\[
 \int g(x,z)\,dp(z)=G(x)=\nabla f(x),\qquad
 \int\|g(x,z)-G(x)\|^2\,dp(z)\le B\|G(x)\|^2.
\]
Thus the uncentered second moment constant is \(1+B\). Samples cannot be reused. There is no almost-sure error bound, exponential moment, convexity, sample smoothness, gradient bound or restriction on the query strategy. The existential sample space keeps it private. The [stream proof](../Proofs/StrongGrowthStream.lean) obtains the needed product laws from independence.

This model includes unreliable gradient transmission. Independently keeping each coordinate with probability \(r\), scaling retained entries by \(1/r\) and filling missing entries with zero gives \(B=(1-r)/r\) by summing coordinate variances. A random scalar multiplier of mean one and variance \(B\) also works, including heavy tails. For instance take a sum of \(c_i(1-\cos(a_i^\top x))\) with positive weights and dense nonorthogonal directions. The Hessian norm is at most \(\sum_i c_i\|a_i\|^2\), the infimum is zero and \(2\sum_i c_i\) bounds the gap. The directions couple the coordinates and the gradient can change direction throughout training. Adding a positive quadratic gives examples with unbounded gradients and unbounded absolute noise variance under either mechanism. The proof handles these instances without assuming any such structure.

## How the algorithm finds a point it can certify

Set
\[
 n=1+\lceil4096\sqrt T\rceil,\quad b=1+\lceil2^{30}B\rceil,\quad
 k=2^{26}\left(1+\left\lceil\ell/[n(1+B)D]\right\rceil\right),
 \qquad w=1+\ell/n .
\]
Use the same zero convention for \(k\). At each of \(2n^2\) iterates form \(k\) means of \(b\) independent samples. Use the existing [center rule](../Algorithms/AffineGradientEstimator.lean), taking the first mean \(v\) with a strict majority within \((\|v\|+\varepsilon/64)/64\), or zero if none exists. Record the point if \(\|v\|\le\varepsilon/4\). Step opposite \(v\) by distance \(\varepsilon/(128L)\), staying put at zero. The report need only satisfy
\[
 \|v-G\|\le(\|G\|+\varepsilon/64)/16 .
\]
The [moment proof](../Proofs/StrongGrowthEstimate.lean) and [tuning](../Proofs/StrongGrowthTuning.lean) bound the conditional chance of violation by \(\exp(-2^{20}w)\). Keeping the dependence of the majority tail on the individual block error recovers \(D\) at small \(B\).

A rare misleading direction at high gradient can increase the objective by much more than a typical successful step decreases it. Counting mistakes alone cannot certify descent. Put \(a_t=\|G_t\|/\varepsilon\), let \(I_t\) indicate a violation, and set
\[
 H_t=\min(a_t/n,1)(I_t-1/8),\qquad F_t=128L(f(x_t)-f_*)/\varepsilon^2 .
\]
While \(a_t\le n\), [smoothness and normalization](../Proofs/StrongGrowthDescent.lean) give
\(F_{t+1}\le F_t-a_t/2+1/128+2nH_t\).
The [exponential moment](../Proofs/StrongGrowthDrift.lean) of \(2^{18}wH_t\) is conditionally at most one. [Prefix control](../Proofs/StrongGrowthConcentration.lean) keeps every partial sum below \(n/4096\) except with probability at most \(e^{-nw}\). This closes the induction using \(\|G_t\|^2\le 2L(f(x_t)-f_*)\), and yields \(\sum_t a_t\le n^2/16\). A separate count bound, with the same failure allowance, keeps the total violations strictly below \(\max(n,n^2 e^{-w})\). Thus at least \(n^2\) points qualify.

Use the first \(n^2\) qualifying ranks. Take the first \(n\) and another \(n\) uniform ranks with replacement from this list. A missing rank defaults to the initial point. If fewer than \(n\) violations occurred, the deterministic part contains a point with gradient norm at most \(\varepsilon/2\). Otherwise the bad fraction is below \(e^{-w}\), so the chance that all random ranks miss is at most \(e^{-nw}\). The deterministic part is crucial when \(e^{-w}<1/n\), where the count estimate alone gives only a \(1/n\) fraction. This [selection rule](../Proofs/StrongGrowthSelection.lean) avoids multiplying the validation cost by an extra log confidence factor.

Validate each slot, including duplicates, with \(nk\) fresh block means of size \(b\). Return a slot passing the \(3\varepsilon/4\) threshold, defaulting to slot zero. With failure at most \(e^{-nw}\) all these estimates satisfy the report inequality, so a good candidate ensures acceptance and every accepted point succeeds. The [combined proof](../Proofs/StrongGrowthUpper.lean) uses \(4e^{-nw}\le\delta\). Training and validation each cost \(2n^2kb\). The [budget lemma](../Proofs/StrongGrowthBudget.lean) includes rounding and both stages. The template runs for the full public budget. After the plan completes it queries \(x_0\) and ignores each remaining reply, as justified by [the sampled-plan execution lemma](../Proofs/SampledQueryPlan.lean). These calls are included in the displayed ceiling.

## Prior results and reductions

[Vaswani, Bach and Schmidt, AISTATS 2019, Theorem 3 and Appendix B.2](https://proceedings.mlr.press/v89/vaswani19a.html) use the same strong growth constant \(\rho=1+B\). Their stated minimum of expected squared gradient norms and the sum estimate in its proof give a uniform random iterate with expected squared norm at most \(2\rho L\Delta/m\) after \(m\) SGD steps of size \(1/(\rho L)\). The same sum follows from [Khaled and Richtárik, v3, Assumption 2 and Lemma 2](https://arxiv.org/pdf/2002.03329v3) at \(A=C=0\) and uncentered coefficient \(\rho\). The expected squared criterion controls a constant failure probability by Markov at constant rescaling. The present tail theorem does not imply an expectation bound on failure outcomes.

For \(B>0\), independent restarts of this baseline give order \(\ell\) candidates at cost \(O(\rho T\ell)\). To make one successful run identifiable, validate each to failure \(\delta/O(\ell)\) by a relative majority estimate. Blocks of size \(\lceil cB\rceil\) for large universal \(c\) have constant failure or better by Chebyshev. The majority exponent per sample is of order \(D\) or larger, using the actual \(O(B)\) block failure when \(B\) is small. This adds \(O(\rho\ell+\ell^2/D)\) calls. Alternatively, enforce accurate reports at every normalized step with per-step failure \(\delta/O(T)\), then return a passing point. This costs \(O(\rho T+T(\ell+\log T)/D)\). For fixed positive \(B\) and \(\ell=T\), both costs are quadratic in \(T\). Our bound saves a factor of order \(\sqrt T\) there. The new result concerns oracle complexity with known parameters. It gives neither the simplicity of plain SGD nor adaptation to unknown scales.

[Attia and Koren, ICML 2023, Theorem 1 and Appendix A](https://proceedings.mlr.press/v202/attia23a.html) obtain adaptive guarantees for average squared gradients with almost-sure affine noise control or stronger tail assumptions than finite variance. [Wu, v2, Assumption 8.1 and Theorems 8.2 and 8.5](https://arxiv.org/pdf/2609.30499v2) uses a moment above two for objective-gap confidence bounds. Smoothness gives a gap envelope for our second moment, but cannot supply that higher moment.

[Hübler, Fatkhullin and He, AISTATS 2025, v3, Theorem 4 and Appendix C.2](https://arxiv.org/pdf/2410.13849v3) give a directly applicable weighted average guarantee for normalized SGD. Only their Corollary 5 specialization needs a uniform central moment. In Theorem 4 take means of \(\lceil64(1+B)\rceil\) fresh samples. The conditional mean error norm \(\sigma_t\le\|G_t\|/8\) by independence and Jensen, so the \(4\sigma_t\) term absorbs into the left side. For \(N\) constant steps of length \(\eta\), their \(C_N=(N-1)\eta^2\) gives average norm
\[
 O\left(\Delta/(N\eta)+L\eta+(\sqrt{L\Delta}/N+L\eta)\ell\right).
\]
Taking \(\eta=c\varepsilon/(L\ell)\) and \(N=\lceil C T\ell\rceil\) for small \(c\) and sufficiently large \(C\) gives average at most \(\varepsilon/8\) with failure \(\delta/2\). This costs \(O((1+B)T\ell)\) before selection. Sampling \(O(\ell)\) uniform iterates and validating as for restarts adds \(O((1+B)\ell+\ell^2/D)\).

Varying steps alone in that displayed inequality faces a specific barrier. Write \(S=\sum_t\eta_t\), \(Q=\sum_t\eta_t^2\) and \(C_N=\max_t\eta_t\sum_{j<t}\eta_j\). Expansion gives \(S^2\le Q+2NC_N\). Making each term of the bound small requires \(S\gtrsim\Delta/\varepsilon\) in the worst case, \(LQ\lesssim\varepsilon S\) and \(LC_N\ell\lesssim\varepsilon S\). Hence \(T\lesssim 1+N/\ell\). This limits that direct analysis even with an ideal selector. Our weighted prefix estimate avoids bounding gradient growth by cumulative travel distance.

The closest local [absolute variance pair](SharpConfidenceStationarityUpperBound.md) already exhibits a search penalty and uses normalized steps and robust selection. Its variance assumption is incomparable. Here gradients may be unbounded. Even granting a localized bound of order \(BL\Delta\) on the variance would put \(v=O(BT)\) into its \((1+v)T\) cost, losing a factor of order \(T\) for fixed \(B\) at moderate confidence. Clipping replies does not preserve unbiasedness in general. In the other direction, its pulse oracle has positive variance at zero gradient. Neither transfer proves this pair. The new upper argument couples drift control at the local gradient scale to a count threshold that switches between deterministic coverage and random sampling. It removes the selection overhead for this relative model. The accompanying lower construction explains why even noise that disappears at stationary points still forces the search cost.

The case for oral-level significance is the change of power in the minimax cost on a standard model. Despite exact replies at roots, high confidence costs more than a reliable gradient measurement by a factor of order \(\sqrt T\) in the confidence term. Observable selection attains the transition without a logarithmic loss.
