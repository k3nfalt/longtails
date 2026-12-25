# How much does a burst of bad stochastic gradients cost?

[Upper theorem](CorruptedStochasticStationarityUpperBound.lean) · [Setup](../Setups/CorruptedStochasticStationarity.lean) · [Algorithm](../Algorithms/CorruptionClippedSearch.lean) · [Lower bound](CorruptedStochasticStationarityLowerBound.md)

A gradient service has ordinary sampling noise, and up to \(k\) replies can be replaced arbitrarily. The replacements can all occur at the same point or be targeted at rare informative samples. How many individual gradients suffice to return one point \(X\) with \(\mathbb E\|\nabla f(X)\|\le\varepsilon\)?

Write \(T=L\Delta/\varepsilon^2\), \(S=1+T\) and \(v=\sigma^2/\varepsilon^2\). The theorem gives a deterministic call budget of
\[
 \left\lceil 2^{42}\big[S(1+v)+k(\sqrt S+v)\big]\right\rceil .
\]
For \(T\ge 2^{26}\) and \(d\ge 2^{40}(1+T(1+v))^4\), the [paired theorem](CorruptedStochasticStationarityLowerBound.lean) proves that the order \(T(1+v)+k(\sqrt T+v)\) is necessary up to universal factors. In fact the lower bound holds with the promise that **either the gradients are noiseless before replacement or there are no replacements at all**, provided the algorithm is not told which. The upper bound permits both effects together.

At \(v=T,\ k=\lceil T^{3/2}\rceil\), knowing which case holds permits \(O(T^2)\) calls by setting the unused bound to zero. Without that bit, the optimal order is \(T^{5/2}\). More generally the hidden case costs an extra order when \(kv\) dominates both \(T(1+v)\) and \(k\sqrt T\). This is a cost of missing information even for unrestricted adaptive algorithms.

## What a call reveals

The function on \(\mathbb R^d\) has \(L\)-Lipschitz gradient and a lower bound \(a\) with \(f(x_0)-a\le\Delta\). The public data include the dimension and starting point, \(L>0\), \(\Delta,\sigma\ge0,\ \varepsilon>0\) and the integer cap \(k\ge0\). Neither values nor sample identities are available. A clean gradient is a jointly measurable \(g(x,\xi)\) with mean \(\nabla f(x)\) and \(\mathbb E\|g(x,\xi)-\nabla f(x)\|^2\le\sigma^2\) at every \(x\). Each call uses a fresh sample. There is no paired evaluation, sample smoothness, almost-sure norm bound, or independence requirement on the faults.

The [stream specification](../Setups/CorruptedStochasticStationarity.lean) uses real-valued latent samples with an arbitrary probability law, including discrete laws. The clean samples are IID on the oracle tape. Every future clean tail is independent of the raw oracle seed prefix up to that time. Replies are measurable in the tape and query and reply histories. Almost surely, every consistent transcript prefix differs from its clean replies at most \(k\) times. This coupling includes causal strategies that observe the query and current clean sample before deciding to replace it. The fresh-tail condition is the precise assumption used for the upper proof. The setup does not require a particular implementation of the coupling. The independent algorithm seed is private. The expectation uses the product of both laws, and the theorem requires a measurable output and an integrable gradient norm.

For an interacting family take \(f(x)=\sum_j c_j(1-\cos\langle a_j,x\rangle)\) with \(c_j>0\) and dense nonorthogonal directions. One can use \(L=\sum_j c_j\|a_j\|^2,\ \Delta=2\sum_j c_j\). Add a centered random vector of second moment at most \(\sigma^2\), rotated by a measurable orthogonal matrix depending on \(x\). A faulty service can replace any \(k\) responses, including by values of unbounded norm. Bounded total *number* of failures allows brief service outages that violate a per-batch fraction bound.

## Algorithm and analysis

The [method](../Algorithms/CorruptionClippedSearch.lean) uses
\[
 R=2^{18}\varepsilon(\sqrt S+v),\quad
 m=\left\lceil 2^{32}\left(1+v+\frac{k(\sqrt S+v)}{S}\right)\right\rceil,\quad
 N=1+\lceil256S\rceil,\qquad \eta=\frac{\varepsilon}{8L}.
\]
At each point, clip each of \(m\) replies separately to the radius-\(R\) Euclidean ball, average the clipped vectors and move distance \(\eta\) along the negative normalized average. A zero average gives no move. The algorithm returns a uniformly selected member of \(x_0,\ldots,x_{N-1}\). It never queries a true norm. The [execution proof](../Proofs/CorruptionClippedExecution.lean) reconstructs the points from the replies. The private index has no effect on the queries. [Tuning](../Proofs/CorruptionClippedTuning.lean) covers all \(Nm\) calls. The template uses the entire displayed budget, including excess calls that cannot change the selected point.

The challenge is that the gradient at a corrupted step can be large, even with finite initial gap. Write \(G_t=\|\nabla f(x_t)\|\), \(c_t\) for the number of changes in batch \(t\), and \(d_t\) for its normalized estimate. The [direction inequality](../Proofs/CorruptionClippedDirection.lean) gives
\[
 \tfrac78 G_t\le \langle\nabla f(x_t),d_t\rangle+\varepsilon/32+D_t+
 4(R+G_t)c_t/m.
\]
Here \(D_t\) uses only the underlying clean batch. For clean centered noises \(z_i\) it equals
\[
 \frac{64}{\varepsilon}\|\bar z\|^2+
 \frac{256}{R}\left(1+\frac{G_t}{R}\right)\frac1m\sum_i\|z_i\|^2.
\]
For \(G_t\le R/2\), a clipped sample loses at most \(2\|z_i\|^2/R\). At larger gradients, comparison with the clipped true gradient and rescaling keep the loss proportional to \(G_t\). Each replacement moves the clipped mean by at most \(2R/m\). [Freshness and second moments](../Proofs/CorruptionClippedMoments.lean) give \(\mathbb E D_t\le(\varepsilon+\mathbb E G_t)/16\) without conditioning on the locations of the replacements.

For \(A=\sum_{t<N}G_t\), smoothness and the bounded moves give \(G_t^2\le 2L\Delta+2L\eta A+N L^2\eta^2\). The [path estimate](../Proofs/CorruptionClippedPath.lean) bounds \(G_t\) by \(2R+\varepsilon A/R\). Thus all corruptions together cost at most \(4k(3R+\varepsilon A/R)/m\), which is at most \(N\varepsilon/32+A/8\) under the tuning. This absorbs even a targeted burst at the largest gradient. Combining with descent and taking expectations proves the [output bound](../Proofs/CorruptionClippedUpper.lean). The radius pays simultaneously for finite-variance clipping bias and the largest gradient reachable along a damaging trajectory.

## Relation to prior results

* [Arjevani et al., v2, Theorem 3, (23)](https://arxiv.org/pdf/1912.02365v2) give the clean randomized \(\Omega(Tv)\) obstruction. The smooth deterministic term comes from [Carmon et al., Theorem 2](https://arxiv.org/pdf/1710.11606v3). Random-iterate SGD achieves \(O(T(1+v))\) in the clean regime, also following from the [ABC theorem](AbcNoiseSgdUpperBound.lean) with \(A=B=0,C=\sigma^2\). A single unbounded replacement can invalidate the conditional moment step in ordinary SGD.
* [Zhang and Cutkosky, ICML 2025, §2, (1)](https://proceedings.mlr.press/v267/zhang25o.html) study corrupted gradients for online convex regret. Their bounded true gradients and convex regret comparison do not supply stationarity here. [Merad and Gaïffas, v2, Assumptions 3–5 and Theorem 2](https://arxiv.org/pdf/2309.17316v2) analyze quantile clipping and convergence to an invariant law with mixture contamination and additional regularity. A scheduled burst violates a uniform per-draw mixture constraint. Conversely independent mixture draws need not obey the hard cap.
* [The deterministic joint-oracle result](CorruptedFirstOrderDescent.md) uses trustworthy clean loss information and obtains order \(T+k\). Current [PR 352](https://github.com/k3nfalt/longtails/pull/352) and related [347](https://github.com/k3nfalt/longtails/pull/347) and [348](https://github.com/k3nfalt/longtails/pull/348) cover the gradient-only \(v=0\) order \(T+k\sqrt T\) with repeatable accurate clean gradients and stronger pathwise or confidence guarantees. The present claim concerns expected norm under nonrepeatable clean noise. [PR 351](https://github.com/k3nfalt/longtails/pull/351) treats strong growth and confidence without arbitrary replacements.
* Even granting a solver for deterministic bounded errors with \(k\) bad batches at cost \(T+k\sqrt T\), treating each touched batch as destroyed and using \(1+v\) samples per batch costs \((1+v)(T+k\sqrt T)\) before confidence amplification. When \(v=\sqrt T,\ k\gg T\), this loses order \(\sqrt T\). This calculation applies to that reduction only. A multiscale robust mean procedure might also exploit the actual number of corruptions within each batch. It would still need a trajectory argument for completely destroyed batches.

The gain is a minimax characterization and an adaptation gap, with no claim of a better clean rate. The proof gives large universal constants. It leaves arbitrary-confidence selection, optimal dimension thresholds, and low-dimensional minimax rates open. The method requires public caps, trusted optimizer memory and independent private randomness. The result concerns oracle calls and imposes no computational or memory bound.
