This result is a lower bound for finding stationary points of smooth nonconvex functions when every oracle call returns only \(B\) bits of the local first-order information. The [main theorem](BitBudgetedSmoothNonconvexLowerBound.lean) proves that every randomized algorithm needs

\[
\Omega\!\left(\Big(1+\frac dB\Big)\frac{L\Delta}{\varepsilon^{2}}\right)
\]

queries to reach \(\mathbb E\|\nabla f(\hat x)\|\le\varepsilon\), in the high-dimensional regime \(d\gtrsim (L\Delta/\varepsilon^{2})\log d\) and for exact (noiseless) gradients. Each query names a point \(x\) and an arbitrary map \(e\) from \((f(x),\nabla f(x))\) to \(B\) bits, chosen adaptively by the algorithm. The companion [upper bound](BitBudgetedSmoothNonconvexUpperBound.md) shows that a quantized gradient descent uses at most \(\lceil 5d/B\rceil\lceil 6L\Delta/\varepsilon^{2}\rceil\) queries for all parameters. In the regime of the lower bound the two results give

\[
\Theta\!\left(\Big(1+\frac dB\Big)\frac{L\Delta}{\varepsilon^{2}}\right)\ \text{queries},
\qquad\text{that is}\qquad
\Theta\!\left(\frac{(B+d)\,L\Delta}{\varepsilon^{2}}\right)\ \text{bits},
\]

with universal constants and no logarithmic factor. The \(d\) bits that describe a gradient direction have to be paid again at every one of the \(L\Delta/\varepsilon^{2}\) steps. No encoder can spread this cost over the steps, even an encoder that sees the full gradient and is chosen after all earlier replies.

The oracle model is not new. It is the "general binary oracle using first-order information" of Basu, Jiang, Kerger, Molinaro ([Information complexity of mixed-integer convex optimization](https://arxiv.org/abs/2308.11153), Definitions 4 and 5), grouped into \(B\)-bit replies. What is new is the problem class (smooth nonconvex stationarity) and the tight bound. The proof architecture follows Xia and Yuan ([On Global Joint Lower Bounds in Zeroth-Order Nonconvex Optimization](https://arxiv.org/abs/2610.19652), v2, Section 5.2); the differences are listed below. The constants of the two bounds are far apart (\(2^{72}\) against \(30\)).

## Setup

The base setup is [BitBudgetedSmoothNonconvex](../Setups/BitBudgetedSmoothNonconvex.lean). The parameters are the dimension \(d\), the number of bits \(B\), the smoothness constant \(L\), the gap \(\Delta\), the accuracy \(\varepsilon\) and the starting point \(x^0\); all are public. An instance is a function \(f:\mathbb R^d\to\mathbb R\) such that

- \(f\) is differentiable and \(\|\nabla f(x)-\nabla f(y)\|\le L\|x-y\|\) for all \(x,y\);
- \(f(x^0)-f(x)\le\Delta\) for all \(x\).

A query is a pair \((x,e)\) of a point \(x\in\mathbb R^d\) and an encoder \(e:\mathbb R\times\mathbb R^d\to\{0,\dots,2^{B}-1\}\). The reply is \(e(f(x),\nabla f(x))\). The encoder is any function: no measurability, continuity or structure is required, and it may depend on all earlier replies and on the algorithm's random seed. The cost is the number of queries. Success means that the output map is measurable and \(\mathbb E\|\nabla f(\hat x)\|\le\varepsilon\), where the expectation is over the algorithm's seed. There is no restriction on the algorithm (`allowedAlgorithm` is not used). The base setup requires \(d\ge1\), \(B\ge1\), \(L>0\), \(\Delta>0\), \(\varepsilon>0\).

The function class is the standard \((L,\Delta)\) class of Carmon, Duchi, Hinder, Sidford ([Lower bounds for finding stationary points I](https://arxiv.org/abs/1710.11606)), where the complexity with full replies is \(\Theta(L\Delta/\varepsilon^{2})\). The only change is the reply: \(B\) bits instead of the pair \((f(x),\nabla f(x))\).

**Provenance of the oracle.** Basu, Jiang, Kerger, Molinaro define oracles "using first-order information": the algorithm picks a point and a permissible query \(h\), and receives \(h\) applied to the function value or to a subgradient. Their general binary oracle allows every binary \(h\). The oracle here with \(B=1\) is this oracle, with the small difference that the encoder sees the value and the gradient jointly; \(B\) adaptive binary queries at one point can simulate one \(B\)-bit query, so general \(B\) is the same model up to grouping. Related access models for stochastic gradients are the \(r\)-bit quantizers of a gradient oracle in Mayekar and Tyagi ([RATQ](https://arxiv.org/abs/1908.08200)), the adaptively chosen processing of gradients in Acharya, Canonne, Mayekar, Tyagi ([Information-constrained optimization: can adaptive processing of gradients help?](https://arxiv.org/abs/2104.00979), NeurIPS 2021), and the \(B\)-bit descriptions in Kim ([arXiv:2606.00703](https://arxiv.org/abs/2606.00703)). Here the gradient is exact. This models a worker that holds the exact local gradient and has a \(B\)-bit uplink per round, or a low-precision readout of an exact gradient. The query point is sent for free (no downlink cost).

**High-dimensional regime.** The lower bound is stated on [HighDimensionalBitBudgetedSmoothNonconvex](../Setups/HighDimensionalBitBudgetedSmoothNonconvex.lean), which has the same instances, oracle and success criterion and adds two validity conditions:

- \(2^{72}\varepsilon^{2}\le L\Delta\);
- \(1024\,T\,(\lfloor\log_2 d\rfloor+2)\le d\), where \(T=\lfloor L\Delta/(2^{65}\varepsilon^{2})\rfloor\).

The first condition makes the budget at least \(1\). The second is the dimension requirement: \(d\ge C\,(L\Delta/\varepsilon^{2})\log d\). It is needed by this construction, which uses \(T\) disjoint blocks of \(512(\lfloor\log_2 d\rfloor+2)\) coordinates and a workspace of at least \(d/2\) coordinates. The note does not claim that it is necessary, and nothing is claimed in lower dimension. The regime is nonempty: \(d=2^{22}\), \(B=1\), \(L=1\), \(\Delta=2^{72}\), \(\varepsilon=1\) is valid (`regime_nonempty` in [BitBudgetLowerBound](../Proofs/BitBudgetLowerBound.lean)), and so is every larger \(d\) of the form \(2^{k}\) with the same other parameters, and every \(B\ge1\).

## Statement

The public budget is

\[
\left\lfloor\Big(1+\frac dB\Big)\frac{L\Delta}{2^{72}\,\varepsilon^{2}}\right\rfloor .
\]

For every valid parameter choice, every algorithm (with any seed space and law) and every budget \(b\) up to this value, including \(0\), there is an admissible \(f\) with its exact \(B\)-bit oracle such that the output of the actual `execute` run does not satisfy \(\mathbb E\|\nabla f(\hat x)\|\le\varepsilon\). The instance depends on the algorithm and on \(b\), but not on the realized seed. The proof shows that \(\|\nabla f(\hat x)\|\ge4\varepsilon\) with probability more than \(1/4\).

For \(B=1\) the bound is \(\Omega(d\,L\Delta/\varepsilon^{2})\) binary queries. For \(B\ge d\) it is the classical \(\Omega(L\Delta/\varepsilon^{2})\).

## Hard instance

The construction is in [BitBudgetInstance](../Proofs/BitBudgetInstance.lean). Coordinates are split into \(T\) blocks \(S_0,\dots,S_{T-1}\) of size at least \(D=512(\lfloor\log_2 d\rfloor+2)\) and a workspace \(X\) with \(m\ge d/2\) coordinates. The hidden data are unit vectors \(u_j\) supported on \(S_j\) and \(v_j\) supported on \(X\), all with random signs: \(u_j=\pm1/\sqrt{|S_j|}\) and \(v_j=\pm1/\sqrt m\) coordinatewise. Write \(p_S\) for the restriction of \(p\) to \(S\), and

\[
q_j(p)=\frac{\langle u_j,p\rangle}{\sqrt{1+\|p_{S_j}\|^{2}}},\qquad
W_j(p)=\|p_X-2v_j\|^{2},\qquad
h_j(p)=4\big(\sqrt{1+W_j(p)}-1\big).
\]

With a \(C^2\) step \(\psi\) (\(0\) below \(1/2\), \(1\) above \(1\)) put \(\varphi_j=\psi(2q_j)\), \(\chi_j=1-\psi(W_j/2)\), \(m_j=8h_j-3\chi_jq_j\), and define backwards \(M_T=8\cdot4(\sqrt{1+\|p_X\|^2}-1)\), \(M_j=m_j+\varphi_j\,(M_{j+1}-m_j)\). The unscaled function is

\[
F(p)=\sum_{j<T}\Big[\tfrac12\|p_{S_j}\|^{2}-2^{18}\,\rho\big(q_j(p)-\tfrac18\big)\Big]+M_0(p),
\qquad \rho(t)=\tfrac16\max(t,0)^3 ,
\]

and the instance is \(f(x)=a\,F((x-x^0)/s)\) with \(s=36\cdot2^{39}\varepsilon/L\), \(a=432\cdot2^{39}\varepsilon^{2}/L\).

The roles are the following.

- **Stage \(j\) is active** while \(q_j<1/2\). The term \(m_j\) is a well in the workspace centred at \(2v_j\). Inside the well (\(W_j\le1\)) the term \(-3q_j\) pulls along \(u_j\). To make progress in stage \(j\) an algorithm has to (i) bring the workspace part of \(x\) close to \(2v_j\), and then (ii) align the block part with \(u_j\).
- **Gate.** The direction \(u_j\) enters \(F\) only through three terms: \(\chi_jq_j\), \(\rho(q_j-1/8)\) and \(\varphi_j=\psi(2q_j)\). The first vanishes at \(p\) together with its first and second derivatives when \(W_j\ge2\) (outside the well), and so do the other two when \(q_j\le1/8\). In that case the function and its gradient at \(p\) do not depend on \(u_j\) at all (`FJ_congr_u`).
- **Masking.** The centre \(v_j\) enters only through stage \(j\), that is through \(M_j\), which is multiplied by \(\varphi_{j-1}\) in \(M_{j-1}\) (by \(\prod_{i<j}\varphi_i\) in \(M_0\)). If \(q_{j-1}\le1/4\), then \(\varphi_{j-1}\) vanishes at \(p\) together with its first and second derivatives, and the function and its gradient at \(p\) do not depend on \(v_j\) (`FJ_congr_v`).
- **Certificate block.** The term \(\tfrac12\|p_{S_j}\|^2-2^{18}\rho(q_j-\tfrac18)\) together with the normalisation of \(q_j\) forces a large gradient whenever some stage is still active.

Three facts about \(F\) are proved for every choice of signs.

1. *Smoothness* ([BitBudgetInstance](../Proofs/BitBudgetInstance.lean), `FJ_s_bound`). Every second directional derivative is at most \(2^{39}\|\delta\|^{2}\) in absolute value. The proof is an explicit second-order jet calculus ([BitBudgetJets](../Proofs/BitBudgetJets.lean)) with a telescoping bound for the nested mixture \(M_0\) that does not grow with \(T\) (`mix_bound`). A three-point argument turns the two-sided quadratic bound into a \(3\cdot2^{39}\)-Lipschitz gradient ([BitBudgetHard](../Proofs/BitBudgetHard.lean), `JetFn.lipschitz`).
2. *Large gradient* ([BitBudgetStationarity](../Proofs/BitBudgetStationarity.lean), `large_gradient`). If \(q_j(p)<1/2\) for some \(j<T\), then \(\|\nabla F(p)\|\ge1/3\). After scaling, \(\|\nabla f(x)\|\ge4\varepsilon\).
3. *Gap* (`Fv_zero_le`, `Fv_ge`). \(F(0)-F(p)\le134+2^{16}T\), so \(f(x^0)-\inf f\le\Delta\) by the choice of \(T\).

So an output with expected gradient norm at most \(\varepsilon\) must, with probability at least \(3/4\), have \(q_{T-1}\ge1/2\).

## Counting argument

The counting part is in [BitBudgetCounting](../Proofs/BitBudgetCounting.lean) and is stated for an abstract oracle with the two isolation properties above. Fix the algorithm's seed. Call a point a *certificate* for stage \(j\) if \(q_j>1/8\) there, and a *gate hit* for stage \(j\) if \(W_j<2\) there. The run on a sign pattern is *bad* if one of two events happens for some \(j<T\):

- some query point or the output is a certificate for stage \(j\), and no strictly earlier query was a certificate or a gate hit for stage \(j\);
- some query is a gate hit for stage \(j\), and no query more than \(n\) steps earlier was a certificate for stage \(j-1\). For \(j=0\) the previous stage counts as certified at every step, so this event is a gate hit for stage \(0\) among the first \(n+1\) queries.

Here \(n=\lfloor d/(32B)\rfloor\). If the run is not bad, the first certificate for stage \(j\) appears no earlier than step \((j+1)(n+2)\) (`good_late`): a gate hit is needed first, and a gate hit needs a certificate for the previous stage at least \(n+1\) steps before. With \(N<T(n+2)\) queries the output is not a certificate for stage \(T-1\), so its gradient is large.

Both bad events are rare over the random signs.

- *First event.* Before the first certificate or gate hit for stage \(j\), every reply equals the reply of the instance with \(u_j\) replaced by \(0\) (isolation). So the first certifying point is one of the at most \(N+1\) points of a run that does not depend on \(u_j\). For a fixed point, a random sign vector \(u_j\) satisfies \(q_j>1/8\) with probability at most \(e^{-|S_j|/128}\) (Chernoff bound, `cert_count`).
- *Second event.* Let the gate hit be at step \(t\). Up to step \(t-n\) the replies equal those of the instance with \(v_j\) replaced by \(0\). The \(n\) replies after that are unknown, but there are only \(2^{Bn}\) possible reply sequences. So the hitting point is one of at most \((N+1)(n+1)2^{Bn}\) points that do not depend on \(v_j\) (`bad2_mem`). For a fixed point, a random sign vector \(v_j\) satisfies \(W_j<2\) with probability at most \(e^{-m/8}\) (`gate_count`). Since \(Bn\le m/16\), the \(2^{Bn}\) factor is absorbed.

The step from "the run does not depend on \(u_j\)" to a bound on the number of bad sign patterns is a fibre-counting lemma (`fiber_count`) that needs no probability space. The total fraction of bad sign patterns is at most \(1/2\) (`numeric_half`), for every seed. Averaging over the seed gives one sign pattern on which the output has gradient norm at least \(4\varepsilon\) with probability more than \(1/4\) ([BitBudgetLowerBound](../Proofs/BitBudgetLowerBound.lean), `exists_failure`).

This is where the \(d/B\) factor comes from: \(n\approx m/(16B)\) replies carry fewer than \(m/16\) bits, which is not enough to locate a random centre among \(2^{m}\) sign patterns, so each stage costs at least \(n+2\) queries.

The argument uses only two properties of the reply: it is a function of the local information at the query point, and it takes at most \(2^{B}\) values. It does not use the form of the encoder.

## What is new and what is known

**Known.**

- With unrestricted replies the complexity is \(\Theta(L\Delta/\varepsilon^{2})\) (Carmon, Duchi, Hinder, Sidford; gradient descent). The bound here reduces to this for \(B\ge d\).
- For convex optimization with the general binary oracle, Basu, Jiang, Kerger, Molinaro prove \(\tilde\Omega(\max\{d^{8/7},d\log\})\) binary queries (their Theorem 9) against an \(O(d^{2}\log^{2})\) upper bound, and conjecture \(\Omega(d^{2}\log)\) (their Conjecture 2). Basu, Kerger, Molinaro ([Tight Lower Bounds for Binary First-Order Oracles for Convex Optimization](https://arxiv.org/abs/2511.02082), v2, Theorems 3 and 4) treat the (mixed-integer) convex feasibility problem with a separation oracle and two restricted families of binary queries: with \(n\) integer variables they prove \(\Omega(2^{n}d^{2}\log(R/\rho))\) for queries that read bits of coordinates and \(\Omega(2^{n}d^{2}(1+\log(R/\rho)/\log d))\) for inner-product threshold queries. The conjecture for arbitrary binary queries is open. Neither paper treats smooth nonconvex stationarity.
- The product \(d\times L\Delta/\varepsilon^{2}\) is known for *worst-case compressors*. Huang, Chen, Yin, Yuan ([NeurIPS 2022](https://arxiv.org/abs/2206.03665), Theorem 1) prove \(\mathbb E\|\nabla f\|^{2}=\Omega\big((\Delta L\sigma^{2}/(nT))^{1/2}+(1+\omega)\Delta L/T\big)\) after \(T\ge(1+\omega)^{2}\) rounds for centralized, synchronous, zero-respecting algorithms with \(n\ge2\) workers that must work with a worst-case \(\omega\)-unbiased compressor; the second term is \((1+\omega)L\Delta/\varepsilon^{2}\) rounds in the accuracy scale used here. He, Huang, Yuan ([NeurIPS 2023](https://arxiv.org/abs/2305.16297)) prove lower bounds of the same kind for smooth convex and strongly convex problems with independent unbiased compressors; they do not treat the nonconvex case. Tyurin ([arXiv:2506.23836](https://arxiv.org/abs/2506.23836), v2) proves a term of order \(d\,L\Delta/\varepsilon\) (in his time model) for zero-respecting methods with random sparsifiers, states that the bound uses a worst-case compressor, and remarks that biased compressors may avoid it.
- Kim ([arXiv:2606.00703](https://arxiv.org/abs/2606.00703)) proves \(\Omega((\sigma^{2}d/\varepsilon^{2})\max\{1,d/B\})\) for strongly convex quadratics with Gaussian noise and a \(B\)-bit description of the stochastic gradient. That bound is statistical and vanishes at \(\sigma=0\).
- Xia and Yuan prove \(\Omega(d\min\{\Delta H,L_0^{2}\}/\varepsilon^{2})\) exact function *values* for nonconvex optimization (their Theorem 2.3). The oracle is not comparable: one value is a real number, and a \(B\)-bit encoder here sees the whole gradient.

**New.** The tight complexity \(\Theta((1+d/B)L\Delta/\varepsilon^{2})\) of smooth nonconvex stationarity under the general \(B\)-bit first-order oracle, for all randomized algorithms and all encoders, without logarithmic factors. For \(B=1\) this is the smooth nonconvex analogue of Conjecture 2 of Basu, Jiang, Kerger, Molinaro: "queries needed with full information" times "bits per gradient". Relative to the worst-case-compressor results, the algorithm here designs the encoder, the encoder may be any (biased, adaptive, history-dependent) map, and cost is counted in bits, not coordinates. The setting is a single node that uploads gradient information; it does not address Tyurin's question about server-to-worker compression.

**Relation to Xia and Yuan.** The following are taken from their Section 5.2: the well \(4(\sqrt{1+\|\cdot-c\|^{2}}-1)\) with a centre that moves to a fresh hidden direction at each stage, the gate that hides the next chain direction until the workspace query reaches the current centre, and the accounting of a fixed cost per stage. Their per-stage cost comes from a list bound for one adaptive *linear measurement* per reply. That reduction does not apply here: one gradient reveals the whole hidden direction, so the per-stage cost has to come from the \(B\)-bit bottleneck. The new parts are the reply-sequence counting bound (`bad2_mem`, `fiber_count`), the certificate blocks with the normalised coordinate \(q_j\) that keep the gradient large and the curvature bounded independently of \(T\), an uncapped linear dependence on \(\Delta\) (their bound is capped by a global Lipschitz constant), and the matching upper bound. Neither result implies the other.

**Why Carmon's chain alone is not enough (heuristic).** In the classical chain the next direction has to be found with correlation of order \(1/\sqrt T\) only, so a stage costs about \(d/T\) bits and the total over \(T\) stages is \(d\) bits. A block-chain argument of this kind therefore gives at most \(\Omega(L\Delta/\varepsilon^{2}+d/B)\), a sum. This paragraph is an explanation of the design, not a proved statement. The product needs a stage that costs \(\Omega(d)\) bits by itself, which is the role of the workspace well with a random centre.

## Limitations

- **Dimension.** The bound is proved only for \(d\ge 1024\,T(\lfloor\log_2 d\rfloor+2)\). In low dimension the complexity may be smaller; see Zhou, Sugiyama, Suzuki ([arXiv:2610.02791](https://arxiv.org/abs/2610.02791)) for low-dimensional methods with full replies.
- **Noiseless, single node.** The gradient is exact and there is one oracle. Stochastic gradients, several workers, and downlink cost are not covered.
- **Constants.** The lower constant is \(2^{-72}\) and the upper constant is \(30\). The construction was not optimised for constants.
- **Accuracy criterion.** The lower bound is for \(\mathbb E\|\nabla f(\hat x)\|\le\varepsilon\); the upper bound gives \(\|\nabla f(\hat x)\|\le\varepsilon\) deterministically, which is stronger.
- **Encoder input.** The encoder sees \((f(x),\nabla f(x))\). The counting argument would allow any local information at \(x\) for which the two isolation properties hold; this is not formalized.
- **Literature.** Forward citations of the three closest papers (2308.11153, 2511.02082, 2610.19652) could not be enumerated completely. No smooth nonconvex result under a general bit-limited first-order oracle was found in the search (arXiv, ICML, ICLR, NeurIPS 2025 and 2026).

## Scope requirements

- *Almost tight upper and lower bounds in terms of `Template` and `TemplateLowerBound`.* The lower bound is `NonConvergence` on the high-dimensional spec; the [upper bound](BitBudgetedSmoothNonconvexUpperBound.lean) is `Convergence` on the base spec. Both use the same instances, oracle and cost. On the high-dimensional spec the ratio of the two budgets is at most \(31\cdot2^{73}\). Outside the high-dimensional regime only the upper bound is proved.
- *Practical and new setup.* Bit-limited access to exact gradients; an established oracle model applied to a problem class where it had not been studied.
- *Level of the result.* What the pair provides: a complete characterization, without logarithmic factors, of the query complexity of smooth nonconvex stationarity under the general \(B\)-bit first-order oracle in the high-dimensional regime; the first lower bound for this class that holds for all encoders and all randomized algorithms; and the smooth nonconvex analogue of a conjecture that is open for the same oracle in convex optimization. What is not claimed: the convex conjecture itself, any statement in low dimension, noisy gradients, several workers, downlink cost, or close constants. The proof architecture is taken from Xia and Yuan, and the upper bound is elementary. No claim about an award level is made; the note only states the facts above.
- *Overlap.* The repository has no oracle-count result with bit-limited replies and no lower bound with bit-limited replies. It has distributed elapsed-time *upper* bounds with actual bit messages and a per-bit cost: `FiniteBitLeon`, `DashaFreeBroadcastDeterministic`, `DashaFreeBroadcastDeterministicSimplified`, `DistributedCurvatureNormalized` and `DistributedCurvatureNormalizedSimple`. Those use the distributed template, several workers and elapsed time; none of them is a lower bound, and the DASHA note states that it claims no optimality over all encodings. The present pair uses the oracle-count templates, one node, and gives a lower bound over all encoders.

## Files

- Setups: [BitBudgetedSmoothNonconvex](../Setups/BitBudgetedSmoothNonconvex.lean), [HighDimensionalBitBudgetedSmoothNonconvex](../Setups/HighDimensionalBitBudgetedSmoothNonconvex.lean).
- Proofs: [BitBudgetJets](../Proofs/BitBudgetJets.lean), [BitBudgetProfiles](../Proofs/BitBudgetProfiles.lean), [BitBudgetLeaves](../Proofs/BitBudgetLeaves.lean), [BitBudgetInstance](../Proofs/BitBudgetInstance.lean), [BitBudgetStationarity](../Proofs/BitBudgetStationarity.lean), [BitBudgetHard](../Proofs/BitBudgetHard.lean), [BitBudgetCounting](../Proofs/BitBudgetCounting.lean), [BitBudgetLowerBound](../Proofs/BitBudgetLowerBound.lean).
- Theorem: [BitBudgetedSmoothNonconvexLowerBound](BitBudgetedSmoothNonconvexLowerBound.lean).
