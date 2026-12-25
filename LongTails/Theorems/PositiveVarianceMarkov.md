# How much can a nearly exact Markov gradient cost?

[Upper theorem](PositiveVarianceMarkov.lean) · [Problem](../Setups/PositiveVarianceMarkov.lean) · [Algorithm](../Algorithms/MarkovNonconvexBurnInBatches.lean) · [Lower theorem and proof idea](PositiveVarianceMarkovLowerBound.md)

A gradient estimate can have arbitrarily small variance at every fixed point and still be unreliable at the next point chosen from earlier replies. For a single stationary trajectory and \(T\ge2^{26}\), the worst-case number of calls in sufficiently high dimension is
\[
  \Theta\!\left(\tau T(1+v)\right),\qquad
  T=L\Delta/\varepsilon^2,\qquad v=\sigma^2/\varepsilon^2>0.
\]
This includes the regime \(v\to0\) with growing \(\tau\). The mixing factor multiplies the optimization term even there. The reason this separation merits attention is that even an unrestricted adaptive algorithm can pay for mixing at every optimization step while its stationary oracle becomes arbitrarily accurate. Neither the oracle model nor the requested accuracy changes between the bounds. The main contribution of the pair is the new low-noise lower bound. The upper theorem makes the matching guarantee explicit over the enlarged parameter range.

## Oracle and output

The [underlying specification](../Setups/MarkovSmoothNonconvex.lean) has an arbitrary differentiable objective on finite-dimensional Euclidean space, an \(L\)-Lipschitz gradient and \(f(x_0)-f(x)\le\Delta\) for all \(x\). Convexity, existence of a minimizer and bounded gradients are unnecessary. The upper theorem uses all dimensions, \(L,\varepsilon,\Delta,\sigma>0\) and \(\tau\ge1\). The public data are these bounds, the dimension and the starting point. A call at \(x\) returns only \(g(x,Z_t)\) and advances the hidden chain once. Its stationary law is \(\pi\), and
\[
  \sup_z\|P^t(z,\cdot)-\pi\|_{\rm TV}\le2e^{-t/\tau},\quad
  \int g(x,z)\,d\pi(z)=\nabla f(x),\quad
  \int\|g(x,z)-\nabla f(x)\|^2\,d\pi(z)\le\sigma^2.
\]
The oracle is jointly measurable with integrable vectors and squared errors at each fixed point. No samplewise smoothness, conservative field, conditional unbiasedness or independent restarts are assumed. For instance, take \(f(x)=\sum_j a_j(1-\cos\langle b_j,x\rangle)\) with positive weights and dense nonorthogonal directions. One can take \(L=\sum_j a_j\|b_j\|^2\) and \(\Delta=2\sum_j a_j\). Add a measurable point-dependent orthogonal transformation of a centered stationary vector of second moment at most \(\sigma^2\), held between independent refreshes of probability \(1/\tau\). This is a simple example of correlated simulation noise. The hard family uses much more irregular point dependence.

The [instantiation](../Proofs/PositiveVarianceMarkovUpper.lean) takes \(K=\lceil8T\rceil\) blocks, each with \(b=\lceil\tau\log16\rceil\) discarded calls followed by \(m=\lceil1024\tau v\rceil\) consecutive retained calls at the same iterate. With \(u\) the sum of the retained vectors, subtract \(\varepsilon u/(2L\|u\|)\), using zero displacement for a zero sum. An independent uniform index selects one of the \(K\) pre-update iterates. The actual execution uses
\[
  \lceil8T\rceil\big(\lceil\tau\log16\rceil+\lceil1024\tau v\rceil\big)
\]
calls and returns a measurable \(X\) with integrable gradient norm and \(\mathbb E\|\nabla f(X)\|\le\varepsilon\) under the product of algorithm randomness and the stationary trajectory law.

## Why the cost is tight

The [earlier burn-in theorem](MarkovNonconvexBurnInBatches.lean) imposed the dimension, gap and large-noise conditions of the earlier lower construction. Its [alignment lemma](../Proofs/MarkovNonconvexBurnInBatchesAlignment.lean) needs only a positive retained count with \(m\varepsilon^2\ge1024\tau\sigma^2\) and mixing error at most \(1/8\) after burn-in. The bounded normalized direction allows a total-variation comparison even for unbounded replies. Its expected inner product with the gradient is at least \(3\mathbb E\|\nabla f\|/4-\varepsilon/4\). The [trajectory argument](../Proofs/MarkovNonconvexBurnInBatchesTrajectory.lean) sums smooth descent. Both rounded counts remain positive for every positive variance bound. This reuses the existing algorithm and analysis.

The [companion lower bound](PositiveVarianceMarkovLowerBound.lean) applies for \(T\ge2^{26}\) and the [stated dimension threshold](../Setups/HighDimensionalPositiveVarianceMarkov.lean). Its cost is at least \(\tau T\max(2^{24},v)/2^{56}\) up to integer rounding. Thus the two budgets agree within universal factors throughout that overlap. The sufficient dimension grows rapidly as \(v\) decreases. No fixed-dimensional transition is claimed. At exactly zero stationary variance, exact GD follows its deterministic path almost surely by a finite union over its deterministic queries. Smooth descent then costs \(O(T)\) for large \(T\). This endpoint observation is outside the Lean pair.

[Beznosikov et al., NeurIPS 2023, March 2024 revision, A3–A4 and Corollary 2](https://arxiv.org/pdf/2305.15938v2) with \(\delta=0\) in A4 obtain a related rate up to logarithms for average squared gradients with samplewise error control. [Huynh et al., NeurIPS 2025, Assumptions 3.2 and 4.3 and Theorem 4.5](https://proceedings.neurips.cc/paper_files/paper/2025/file/ba0dd55207ef557f6774bc85332f94a8-Paper-Conference.pdf) give a minibatch bound involving a transition density ratio and a pseudo-spectral gap under uniformly bounded errors. Their squared-norm target implies the first-moment target at the corresponding scale. The stationary variance assumption alone allows large errors on rare states. The lower theorem explains why additional regularity matters when trying to remove the mixing factor at small noise. See the [detailed lower-bound comparison](PositiveVarianceMarkovLowerBound.md) for the distinction from hitting-time results.

[Podzorova et al., NeurIPS 2026, poster A4, Theorem 1 and Corollary 3](https://neurips.cc/media/PosterPDFs/NeurIPS%202026/149977.png) display a nonconvex high-probability cost of order \(T+\tau_{\rm mix}v+\tau_{\rm mix}Tv\) up to logarithms. They bound the error at every point and state. Their Theorem 1 controls an average of squared norms with high probability and Theorem 3 counts gradient evaluations. The present theorem counts every transition and bounds the expected norm of one returned point. The poster's convex result uses additional conditional control. The small-noise lower bound here explains why a mixing-independent optimization term cannot generally carry over to the stationary second-moment model for our output and costs. This comparison uses the [official conference presentation](https://neurips.cc/virtual/2026/poster/149977). The OpenReview PDF was inaccessible during review.
