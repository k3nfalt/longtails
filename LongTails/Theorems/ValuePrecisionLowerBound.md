# How many faulty replies can a coarse loss measurement conceal?

[Lower theorem](ValuePrecisionLowerBound.lean) · [Upper theorem and algorithm analysis](ValuePrecisionUpperBound.md) · [Setup](../Setups/ValuePrecisionStationarity.lean) · [Hard instances](../Proofs/ValuePrecisionHardness.lean) · [Transcript proof](../Proofs/ValuePrecisionSearch.lean) · [Algorithm](../Algorithms/PrecisionDescent.lean)

## Statement

Let \(T=L\Delta/\varepsilon^2\), \(D=\min(\eta,\Delta)\), \(s=\sqrt{LD}/\varepsilon\) and \(M=\lfloor s/16\rfloor\). For every allowed randomized algorithm and every integer number of calls strictly below
\[
  1+\left\lfloor\max\left\{ k+T/2^{25},
                       ks/128\right\}\right\rfloor,
\]
there is a fixed admissible objective and oracle for which the probability of returning a point \(X\) with \(\|\nabla f(X)\|>\varepsilon\) exceeds the prescribed tolerance. The proof obtains outer probability greater than \(1/4\). Neither the objective nor oracle depends on the realized algorithm seed. The oracle may react to the queries it receives.

Both halves use the same unrestricted class on \(\mathbb R^d\). The function has \(L\)-Lipschitz gradient, is bounded below and has initial gap at most \(\Delta\). Each joint evaluation returns a loss within \(\eta\) of the true value and a repeatable vector within \(\varepsilon/8\) of the true gradient, except for at most \(k\) arbitrary replacements on each reachable history. Clean scalar errors can vary. The constructions already work with exact clean gradients. All queries and the final point can be anywhere. The public input comprises \(x_0,d,L,\Delta,\varepsilon,\eta,k\) and a failure tolerance from zero through \(1/4\). The regime is \(L,\varepsilon>0,\ \eta\ge0,\ T\ge2^{26}\) and \(d\ge2^{32}(1+\lfloor T/2^{25}\rfloor)^4\). For example take \(L=\varepsilon=1,\ \Delta=2^{26},\ d=81\cdot2^{32}\). The large sufficient dimension comes from the clean lower bound and is independent of \(k\) and \(\eta\).

The class includes general nonlinear objectives, for instance coupled sums of cosines with nonorthogonal directions and a quadratic penalty as in the [upper note](ValuePrecisionUpperBound.md). The two distinct constructions witness worst cases for this full class. If the search term exceeds the delay term then \(s>128\), so \(M\ge s/32\) and \(ks/128\le Mk/4\). The outer floor is the only rounding needed in the public threshold. Together with the deterministic upper bound \(\lceil16384(1+T+k(1+s))\rceil\), this proves a constant-factor characterization including zero faults and exact values.

## Two sources of difficulty

**Clean optimization and delay.** [Carmon et al., v3, Theorem 2](https://arxiv.org/pdf/1710.11606v3) establish the randomized clean obstruction at order \(T\) for derivative order one. We use the repository's [hidden-coordinate chain](../Proofs/CorruptedFirstOrderChain.lean), [hiding analysis](../Proofs/CorruptedFirstOrderHiding.lean) and [delayed simulation](../Proofs/CorruptedFirstOrderDelay.lean). The oracle returns zero pairs on the first \(\min(k,N)\) calls, then exact values and gradients. Only the remaining calls can reveal the chain. We check the exact replies against the new precision parameter, including \(\eta=0\). This part recovers the [previous baseline](CorruptedFirstOrderLowerBound.md).

**Precision-dependent search.** For \(M\ge4\) choose a unit vector \(e\), \(P=D/(16\varepsilon)\) and \(H=8M\varepsilon\). Write \(u(t)=\max(0,1-2M|\operatorname{fract}(t)-1/2|)\) and \(a=\int_0^1u(t)\,dt\). For phase \(i=0,\ldots,M-1\), put
\[
 t=\langle e,x\rangle/P-i/M,\qquad
 f_i(x)=PH\left(at-\int_0^t u(z)\,dz\right).
\]
The [periodic estimates](../Proofs/StationarityPulse.lean) and [gradient calculation](../Proofs/StationarityPulseOracle.lean) give \(|f_i|\le PH/M=D/2\) and smoothness at most \(2MH/P\le L\). Thus every phase satisfies the gap bound and every scalar reply can be zero without spending a single fault. The gradient is \(H(a-u(t))e\), equal to \(v=Ha e\) outside the exceptional interval. Since \(a\ge1/(4M)\), this common vector has norm at least \(2\varepsilon\). Each point is exceptional for at most one phase.

For each phase the oracle sends \((0,v)\) until it has spent \(k\) actual faults, then sends \((0,\nabla f_i(x))\). Fix a seed and run the algorithm against the common transcript. The sum over phases of the numbers of needed replacements is at most \(N\), even for arbitrary adaptive queries. At most \(N/(k+1)\) phases need more than \(k\) replacements. For every other phase induction reproduces the entire common transcript. The final output can cover at most one additional phase. When \(4N\le Mk\), at least half of the phases therefore fail for this seed. Finite averaging gives one fixed hard phase against the seed law. This also handles zero calls. The proof uses measurable supersets of the failure sets, so the lower bound does not impose extra regularity on the algorithms.

## What changes from earlier results

[Chewi, Bubeck and Salim, ALT 2023, v2, §2.1 Theorem 2](https://arxiv.org/pdf/2209.07513v2) use disjoint periodic intervals for exact gradient search in one dimension. The [earlier confidence construction](SharpConfidenceStationarityLowerBound.md) hides visits with IID random masks under a variance constraint and no scalar observations. Its probability calculation does not budget a hard number of adaptive faults. Here the amplitude must be small enough to conceal the entire loss function and large enough to support many disjoint gradient excursions. Balancing these requirements makes the search cost saturate at \(\eta=\Delta\). A single delayed chain misses the factor \(s\), while search alone misses the clean \(T\) term.

The matching algorithm uses normalized moves, median value checks at depth-dependent thresholds, rollbacks and cancellation of contradictory votes. The [upper analysis](ValuePrecisionUpperBound.md) proves a decrease on blocks resilient to multiple faults, relates that decrease to the same precision scale and accounts for every query through execution. The resulting separation is visible when fault costs dominate, for example \(k=T,\ \eta=\Delta/\sqrt{T}\). Exact values cost order \(T\), that intermediate precision costs order \(T^{5/4}\), and omitting values costs order \(T^{3/2}\). These are oracle costs under a bounded number of arbitrary transient failures, with no claim for stochastic minibatches, low-dimensional minimax rates, or efficient storage.

The [case for oral consideration](ValuePrecisionUpperBound.md#why-the-separation-matters) rests on the change in what loss values buy once gradients can fail. The converse rules out eliminating that cost through randomization, unrestricted nonlocal queries or more sophisticated output selection.
