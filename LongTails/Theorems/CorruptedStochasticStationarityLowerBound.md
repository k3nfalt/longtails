# The price of hiding whether the oracle is noisy or faulty

[Lower theorem](CorruptedStochasticStationarityLowerBound.lean) · [Endpoint setup](../Setups/EndpointStochasticStationarity.lean) · [Hard instances](../Proofs/CorruptionClippedLower.lean) · [Upper theorem and algorithm](CorruptedStochasticStationarityUpperBound.md)

Consider two possible explanations for unreliable gradient data. One is unbiased sampling noise without any faults. The other is a deterministic gradient service with a limited number of arbitrarily bad replies. An optimizer may know upper limits for both sources of error without knowing which service it has. How much does this missing bit cost?

Let \(T=L\Delta/\varepsilon^2\) and \(v=\sigma^2/\varepsilon^2\). The [lower theorem](CorruptedStochasticStationarityLowerBound.lean) proves failure for every call count strictly below
\[
 1+\left\lfloor\frac{T(1+v)+k(\sqrt T+v)}{2^{56}}\right\rfloor .
\]
This includes zero calls. The [upper bound](CorruptedStochasticStationarityUpperBound.lean) matches to universal factors even on the larger class allowing both sources of error together. In particular, excluding simultaneous noise and corruption does not change the minimax order.

## Quantifiers and comparison

The [shared model](../Setups/CorruptedStochasticStationarity.lean) specifies a differentiable, possibly nonconvex objective on \(\mathbb R^d\), an \(L\)-Lipschitz gradient, a lower bound \(a\) and \(f(x_0)-a\le\Delta\). The public input contains \(d,L,\Delta,x_0,\varepsilon,\sigma,k\), with \(L,\varepsilon>0,\ \Delta,\sigma\ge0\) and \(k\) a nonnegative integer. Each unrestricted query receives one vector, without values, batch access or sample reuse. The algorithm must return a measurable point \(X\) with integrable gradient norm and \(\mathbb E\|\nabla f(X)\|\le\varepsilon\) under the product of its seed law and the oracle law.

The endpoint setup keeps this public input, replacing only admissibility by the union of the following cases.

* With zero replacements the jointly measurable clean gradient has the correct mean and centered second moment at most \(\sigma^2\) at every point.
* With zero clean variance at most \(k\) replies can be replaced. The deterministic clean gradients in the hard examples are exact everywhere.

In both cases the latent clean samples are real-valued and IID, with future samples independent of the past oracle seed prefix. The cap holds almost surely on every consistent transcript prefix. The lower proof uses a uniform stream on \([0,1]\). No span, update or output-selection rule is imposed. For each randomized algorithm and each smaller budget there is one fixed objective and oracle causing failure, independent of the realized seed.

The lower setup adds \(T\ge 2^{26}\) and \(d\ge 2^{40}(1+T(1+v))^4\). These suffice for the clean hidden-coordinate chain. For example \(L=\varepsilon=1,\ \Delta=2^{26}\), any \(\sigma,k\) and the ceiling of the dimension bound are valid. The upper result applies in every finite dimension, with \(S=1+T\) in place of \(T\). Both endpoint classes embed by relaxing the zero cap to the supplied cap. Both include interacting nonlinear objectives, for example sums of positive multiples of \(1-\cos\langle a_j,x\rangle\) with dense nonorthogonal directions, Lipschitz constant bounded by \(\sum_j c_j\|a_j\|^2\) and gap by \(2\sum_j c_j\). One can add mean-zero finite-variance sampled vectors or use exact gradients subject to replacements.

If told the case, one can apply the [clipped search](../Algorithms/CorruptionClippedSearch.lean) with \(k=0\) or \(\sigma=0\), for worst-case order \(T(1+v)+k\sqrt T\). Its output is unchanged by surplus calls, as proved in [the execution lemma](../Proofs/CorruptionClippedExecution.lean). The clean and search arguments below already require that order even with disclosure. The ratio for hidden versus disclosed case is therefore of order
\[
  1+\frac{kv}{T(1+v)+k\sqrt T}.
\]
For \(v=T,\ k=\lceil T^{3/2}\rceil\), it grows as \(\sqrt T\). More generally it diverges when both \(v/\sqrt T\) and \(k/T\) diverge. If either stays bounded, the extra term cannot change the order. This comparison is a consequence of the two proofs. The formal lower theorem itself concerns the hidden case.

## Why the three obstructions survive arbitrary queries

**Statistical ambiguity.** In the [two-world construction](../Proofs/CorruptionAdaptation.lean), put \(t=\langle e,x-x_0\rangle\) for a fixed unit vector. The noisy world has objective \(Lt^2/2+8\varepsilon t\). It returns \(Lt e\) plus \(8\varepsilon e/p\) with probability \(p=64\varepsilon^2/(\sigma^2+64\varepsilon^2)\), and \(Lt e\) otherwise. This is unbiased with variance \(\sigma^2\), and the initial gap is \(32\varepsilon^2/L\). In the other world the objective is \(Lt^2/2\). Its clean answer is \(Lt e\). It forges the same rare increments until it has used \(k\) replacements. The [budget enforcer](../Proofs/CorruptionCoupling.lean) counts past mismatches against the deterministic clean field in the observed history. It needs neither future samples nor access to the algorithm seed.

Run both worlds with the same algorithm seed and stream. For \(n\le kv/256\) calls the expected number of rare increments is \(np\le k/4\). If at most \(k\) occur, the executions coincide, including the returned point. At any common point the two true gradient norms sum to at least \(8\varepsilon\). Thus the two expected norms cannot both be at most \(\varepsilon\). This proves the mixed term even though the noisy oracle has no corruptions and the corrupted oracle has zero clean variance. The rare-event mechanism is related to robust mean estimation, while the indistinguishability here holds for the entire adaptive transcript.

**Geometric search.** The [periodic construction](../Proofs/CorruptionPulse.lean) reuses the [smooth pulse family](../Proofs/StationarityPulseOracle.lean). Set \(M=\lfloor\sqrt T/16\rfloor,\ P=\Delta/(16\varepsilon),\ H=8M\varepsilon\). There are \(M\) phases, with a common gradient outside disjoint active intervals in the periodic coordinate \(\langle e,x\rangle/P\). Its norm is at least \(H/(4M)=2\varepsilon\). The gradient Lipschitz bound is \(2MH/P\le L\) and the gap is bounded by \(2PH/M\le\Delta\). Give the common reply until the mismatch budget is exhausted. Along the common path each query visits at most one phase, and the returned point can belong to at most one more. If \(8n\le M(k+1)\), summing across phases gives mean gradient norm at least \(5\varepsilon/4\), pointwise in both seeds. Integrating then selecting a phase rules out success. This recovers the gradient-only obstruction in [PR 352](https://github.com/k3nfalt/longtails/pull/352), also studied in [347](https://github.com/k3nfalt/longtails/pull/347) and [348](https://github.com/k3nfalt/longtails/pull/348). Its geometry goes back to [Chewi, Bubeck and Salim, §2.1](https://proceedings.mlr.press/v201/chewi23a.html). The [previous confidence result](SharpConfidenceStationarityLowerBound.md) hides pulses by random masking. Here the cap is pathwise.

**Clean optimization.** The [assembly](../Proofs/CorruptionClippedLower.lean) embeds the [ABC hard chain](../Proofs/AbcLowerBound.lean) with \(A=B=0,C=\sigma^2\). This gives the entire \(T(1+v)\) obstruction, including \(\sigma=0\). The chain is high-dimensional and nonlinear. The one-coordinate examples account only for the two additional costs. The final budget follows from a three-way split, so no single instance must force all terms at once.

## Novelty and limitations

[Arjevani et al., Theorem 3, (23)](https://arxiv.org/pdf/1912.02365v2) establish the classical clean stochastic term for randomized algorithms. [Carmon et al., Theorem 2](https://arxiv.org/pdf/1710.11606v3) give the deterministic smooth lower bound. Neither statement compares a clean stochastic service against a noiseless one with forged replies. The [deterministic joint oracle](CorruptedFirstOrderLowerBound.md) provides additional loss information and has a different fault cost.

The statistical scale is familiar. [Gao et al., Theorem 13 and Appendix B.1](https://arxiv.org/pdf/2412.11003v3) use rare observations in offline contaminated convex optimization. Substituting a fraction \(k/n\) into a mean error of order \(\sigma\sqrt{k/n}\) predicts the \(kv\) scale. [Carmon and Hinder, Theorem 3](https://arxiv.org/pdf/2402.10898v3) show a polynomial price for unknown parameters in clean convex optimization. [Liu and Gao, §4.3, Lemma 4.1](https://arxiv.org/pdf/1712.07801v3) contrast contaminated and uncontaminated models in density estimation. These are precedents for the proof idea. The new claim is the sharp joint characterization for smooth nonconvex stationarity with sequential gradient queries and the equality in order between the endpoint union and the simultaneous model. The [upper analysis](CorruptedStochasticStationarityUpperBound.md) explains why a batch reduction that declares every touched batch lost can overpay by a polynomial factor.

The comparison is for expected norm, with a fixed call budget. It gives no tunable confidence or second-moment guarantee. The constants and sufficient dimension are large and no sharp low-dimensional characterization is claimed. In particular the lower bound excludes the large-tolerance regime where returning the starting point may suffice.
