# A search cost for high-confidence nonconvex stationarity

[Lower theorem](SharpConfidenceStationarityLowerBound.lean) · [Setup](../Setups/HighDimensionalHighProbabilityStationarity.lean) · [Hard oracle](../Proofs/StationarityPulseOracle.lean) · [Paired upper bound](SharpConfidenceStationarityUpperBound.md)

## The lower bound

Let \(V=L\Delta\), \(T=V/\varepsilon^2\), \(v=\sigma^2/\varepsilon^2\) and \(\ell_0=\log(1/(4\delta))\). For every allowed randomized algorithm and every integer call budget from zero through
\[
 \left\lfloor\max\left\{
 \frac{T(1+v)+v\ell_0}{2^{54}},
 \frac{\sqrt T\,\ell_0}{128\log(1+T/v)}
 \right\}\right\rfloor,
\]
an admissible instance defeats the guarantee of a measurable output \(X\) with \(\Pr(\|\nabla f(X)\|\le\varepsilon)\ge1-\delta\). The search term is zero at \(v=0\) by continuity, also the value with Lean's division by zero. The maximum preserves the [prior lower bound](HighProbabilityStationarityLowerBound.lean) exactly. The additional term rules out a bound of order \((1+v)T+v\log(1/\delta)\) even at \(v=1\).

We reuse the [high-dimensional specification](../Setups/HighDimensionalHighProbabilityStationarity.lean). On \(\mathbb R^d\), the objective has \(L\)-Lipschitz gradient, finite infimum and initial gap at most \(\Delta\). Each query receives a jointly measurable stochastic gradient with fresh IID randomness, unbiased at each point and with central second moment at most \(\sigma^2\). There is no restriction on query locations or linear spans. The real-valued sample space in this specification is included in the [upper setup](../Setups/HighProbabilityStationarity.lean). Neither exact values nor two evaluations of a shared sample are available. The parameters satisfy
\[
 L,\varepsilon>0,\quad \sigma\ge0,\quad 0<\delta\le1/4,\quad
 T\ge2^{54},\qquad d\ge2^{40}(1+T(1+v))^4 .
\]
For example, choose \(L=\varepsilon=\sigma=1\), any \(\Delta\ge2^{54}\), \(\delta=e^{-\Delta}\), and round the displayed dimension up. The dimension and accuracy restrictions come from retaining the masked chain for the full problem class. The new search obstruction itself uses a single projection. No restriction to ridge functions or quadratics is placed on the class. It also contains, for example, sums of coupled cosine losses with dense nonorthogonal directions described in the [upper note](SharpConfidenceStationarityUpperBound.md).

## Why a confidence test at one point misses the cost

[Chewi, Bubeck and Salim, ALT 2023](https://proceedings.mlr.press/v201/chewi23a.html), [v2 §2.1, Theorem 2](https://arxiv.org/pdf/2209.07513v2), already use periodic functions with disjoint exceptional intervals to prove a randomized exact-gradient search lower bound in one dimension. We use this geometry. The new issue is how often visits must be repeated under the variance constraint. A noiseless search can inspect every interval once. A noisy reply can conceal evidence of a visit, even when \(\sigma\) is much smaller than the height of the excursion.

The [construction](../Proofs/StationarityCornerLower.lean) sets
\[
 M=\lfloor\sqrt T/16\rfloor,\quad P=\Delta/(16\varepsilon),\quad H=8M\varepsilon.
\]
For a unit vector \(e\), write \(t=\langle e,x\rangle/P\),
\(u(z)=\max\{0,1-2M|\operatorname{fract}(z)-1/2|\}\)
and \(a=\int_0^1u(z)\,dz\). For phase \(i=0,\ldots,M-1\) the objective is
\[
 PH\left[a(t-i/M)-\int_0^{t-i/M}u(z)\,dz\right].
\]
The [pulse lemmas](../Proofs/StationarityPulse.lean) bound \(a\) between \(1/(4M)\) and \(1/M\), show that the bracket has magnitude at most \(1/M\) on the entire line, and bound the derivative's Lipschitz constant after scaling by \(2MH/P\le L\). Thus \(2PH/M\le\Delta\) controls the initial gap for any starting point. Outside the active interval the gradient equals \(Ha e\), of norm at least \(2\varepsilon\). At each point at most one phase is active, including across the period boundary.

Draw a uniform sample on \([0,1]\). With probability \(p=V/(V+\sigma^2)\) return \(H(a-u(t-i/M)/p)e\), otherwise return the common vector \(Ha e\). The pulse coefficient has the required mean, and its variance after scaling is at most \(H^2(1/p-1)\le\sigma^2\). The oracle is fresh at every call and depends only on the point and that sample. Large gradients are allowed. A uniform bound of order \(\sigma\) on the noise magnitude would exclude this masking mechanism in the low-noise regime.

Fix an algorithm seed and follow a reference transcript of common replies. This transcript need not be a valid problem. If it visits phase \(i\) exactly \(k_i\) times, the physical run on that phase follows the transcript whenever those visits are all masked, an event of probability \((1-p)^{k_i}\). The output then fails unless it is in that phase's interval. At most one phase can contain the reference output and \(\sum_i k_i\le N\) for \(N\) calls. For \(\sigma>0,\delta<1/4\), write \(b=\log(1/(1-p))=\log(1+T/v)\). For each phase the conditional failure probability is at least
\[
 4\delta\left(1-\mathbf1_{\{\text{reference output in phase }i\}}-
                  k_i b/\ell_0\right).
\]
Indeed at \(k_i b\le\ell_0\) masking alone has probability at least \(4\delta\), and beyond that the right side is nonpositive. When \(4Nb\le M\ell_0\), the sum is at least \(2M\delta\). The [search proof](../Proofs/StationaritySearch.lean) integrates the measurable failure indicators over the algorithm's seed. It never needs measurability of the reference query path. One phase therefore defeats the guarantee independently of the realized seed. The [assembly](../Proofs/StationarityCornerLower.lean) uses \(M\ge\sqrt T/32\) and falls back to the existing lower bound when the search term vanishes.

## Comparison and significance

[Arjevani et al., v2 Theorem 3](https://arxiv.org/pdf/1912.02365v2) establish the stochastic order \(Tv\) for expected norm accuracy. An expectation guarantee at scale \(\varepsilon\) does not supply arbitrary confidence at that scale. The [existing repository proof](../Proofs/HighProbabilityLowerAssembly.lean) combines a high-dimensional masked chain with a two-point test at the exact high-probability criterion. That test forces a statistical cost \(v\ell_0\). Substituting the spike height for its signal would make a single test easier. The new term comes from distributing evidence across many disjoint possible locations while keeping the objective globally bounded below. The search argument uses familiar testing ideas. Its significance depends on the complementary upper bound achieving the same noise-sensitive logarithm.

[Hübler, Fatkhullin and He, AISTATS 2025, §3.2](https://arxiv.org/pdf/2410.13849v3) discuss the confidence-dependence question. [Fradin et al., AISTATS 2026, Theorems 3.1 and 6.1](https://arxiv.org/pdf/2512.18713v2) also study heavy tails, with a different oracle and weak average smoothness in their variance-reduced setting. We make no lower-bound claim for methods granted those extra evaluations.

At \(v=1\), \(\delta=e^{-T}\), the old lower was order \(T\) and the earlier [upper](HighProbabilityStationarityUpperBound.md) was order \(T^{3/2}\). The pair gives order \(T^{3/2}/\log T\), a growing factor over the old lower and a logarithmic improvement in the upper. More broadly the new term dominates when \(\sqrt T/\log(1+T/v)\gg v\) and \(\ell_0\gg(1+v)\sqrt T\log(1+T/v)\). For a matching total upper in this regime we also need \((1+v)\log^3(2+\log(16/\delta))\lesssim\sqrt T/\log(1+T/v)\). The remaining selection overhead, extremely small noise and the complexity in low dimension are unresolved. The hard family and the algorithm address the same unrestricted problem on their common parameter range.

The reason this could merit an oral presentation is that a familiar statistical calculation misses a necessary optimization cost. Locating a stationary point with high confidence can require polynomially more queries than both finding one with constant probability and validating one known candidate. The matching algorithm shows that the resulting search penalty describes the problem itself in the stated regime.
