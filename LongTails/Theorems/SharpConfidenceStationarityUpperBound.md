# The price of high confidence in smooth nonconvex optimization

[Upper theorem](SharpConfidenceStationarityUpperBound.lean) · [Setup](../Setups/HighProbabilityStationarity.lean) · [Algorithm](../Algorithms/ConfidenceStationarity.lean) · [Paired lower bound](SharpConfidenceStationarityLowerBound.md)

## Result

How much does a small failure probability cost when the gradient noise is already modest? Write
\[
 T=L\Delta/\varepsilon^2,\quad v=\sigma^2/\varepsilon^2,\quad
 \ell=\log(16/\delta),\quad G=\sqrt{L\Delta}+\varepsilon.
\]
For example, set \(v=1\) and \(\delta=e^{-T}\). In sufficiently high dimension the minimax complexity is
\(\Theta(T^{3/2}/\log T)\) as \(T\to\infty\). The usual optimization cost and a single statistical test would each suggest only order \(T\). The [lower construction](SharpConfidenceStationarityLowerBound.md) explains why the algorithm must also pay for searching with unreliable replies.

The [Lean result](SharpConfidenceStationarityUpperBound.lean) guarantees one measurable output \(X\) with
\(\Pr(\|\nabla f(X)\|\le\varepsilon)\ge1-\delta\) within
\[
 \left\lceil 2^{73}\left[
 (1+v)\big(T+\ell\log^3(2+\ell)\big)
 +\frac{G\ell}{\varepsilon\log(1+G/\sigma)}
 \right]\right\rceil
\]
single stochastic gradient calls. At \(\sigma=0\) the last term is defined as zero, its limit and the value under Lean's total division convention. The selection cost remains.

The [existing setup](../Setups/HighProbabilityStationarity.lean) allows any complete second-countable real inner product space with its Borel structure, including all finite dimensions. The differentiable objective has an \(L\)-Lipschitz gradient, finite infimum and \(f(x_0)-\inf f\le\Delta\). The public parameters satisfy \(L,\varepsilon>0\), \(\Delta,\sigma\ge0\), \(0<\delta\le1/4\). A call returns jointly measurable \(g(x,\xi)\) with mean \(\nabla f(x)\) and central second moment at most \(\sigma^2\) at every point, with the corresponding integrability. Samples are IID with arbitrary marginal law. The probability includes the independent algorithm seed. The solver uses the parameters and starting point. It has no values, true gradient norms, sample reuse or shared-seed differences. This is an unrestricted oracle complexity question.

For example, take \(f(x)=\sum_j a_j(1-\cos\langle b_j,x\rangle)\) with positive weights and nonorthogonal dense vectors. The infimum is zero, \(L=\sum_j a_j\|b_j\|^2\) and \(\Delta=2\sum_j a_j\) suffice. Add \(U(x)Z\) to the gradient with measurable orthogonal \(U(x)\), centered \(Z\) and \(E\|Z\|^2\le\sigma^2\). This includes interacting nonconvex objectives and discontinuous point-dependent noise.

## Where the gain comes from

We reuse the [graded pilot, centered clipping, normalized steps and selection procedure](../Algorithms/HighProbabilityStationarity.lean) of the [earlier repository guarantee](HighProbabilityStationarityUpperBound.md). Its final confidence cost was \(\sqrt T\ell\) in addition to the same optimization and selection orders. Its limitations section anticipated a possible logarithmic saving through scale weights. We establish the dependence on noise and confidence, including the matching search obstruction. The algorithm changes the pilot allocation. The proof keeps the existing error-count thresholds.

Let \(S=\sigma+\varepsilon\), \(B=2^{20}S^2/\varepsilon\), \(D=\log(1+G/\sigma)\). Use \(K=1+\lceil2^{20}(T+\ell+1)\rceil\) steps of length \(128(\Delta+\varepsilon^2/L)/(K\varepsilon)\). The new pilot uses
\[
 m=\left\lceil2^{32}\left( S^2/\varepsilon^2+
 \frac{G(\ell+4)}{D K\varepsilon}\right)\right\rceil
\]
samples per step with the same zero-noise convention. At the smallest qualifying level \(j\) it takes the first sample with a strict majority of samples within distance \(2^j B/3\). It searches from level zero through \(\lceil\log_2\lceil G/\varepsilon\rceil\rceil+4\), falling back to zero. Another \(c=\lceil2^{40}S^2/\varepsilon^2\rceil\) samples give the average clipped displacement from this center, added back to it. Normalize the estimate, staying put at zero.

A constant failure bound for the pilot loses the logarithm. At scale \(j\) the tolerated count is proportional to
\[
 \frac{K\varepsilon}{B}(4^{-j}+2^{-J}),\qquad
 J=\lceil\log_2\lceil3G/B\rceil\rceil .
\]
The damage weighted by \(2^j B\) sums to order \(K\varepsilon\). Large errors are expensive but rare. The proof introduces an integer shift \(h=\lfloor\log(B/(2^{20}\sigma))\rfloor\) for positive noise, and \(h=\lceil G/\varepsilon\rceil\) otherwise. Using the variance proxy \(B/2^{20+h}\ge\sigma\) in the pilot tail gives probability at most \(2^{-2n_j}\) at error threshold \(2^j B/2\), where \(n_j=\lfloor m(j+h+15)/2\rfloor\). The centered estimate still uses the original variance bound.

The [mass estimate](../Proofs/StationarityTailGain.lean) transfers \(D\le J+h+24\) to the sample count. The [scale inequality](../Proofs/StationarityScale.lean)
\[
 (J+h+j+24)2^{-J}\le4(j+h+14)(4^{-j}+2^{-J})
\]
keeps this gain even for errors at small scales. Specifically the count times \(n_j\) is at least \(4(\ell+j+1)\), while \(K2^{-n_j}\) is at most a quarter of the count. The adapted exponential tail therefore sums to at most \(e^{-\ell}\). The [trajectory proof](../Proofs/StationarityCornerUpper.lean) applies the existing stopped descent estimate, controlling the gradient scale along the path without a global gradient bound. Except with probability at most \(2e^{-\ell}\), at most \(3/64\) of pre-step iterates have gradient norm above \(\varepsilon/2\).

The independent seed draws \(2^\Lambda\) indices uniformly with replacement, \(\Lambda=\lceil\log_2\lceil64\ell\rceil\rceil\). Set \(\alpha=\varepsilon/[64(\Lambda+1)]\), \(r=\lceil2^{22}S^2(\Lambda+1)^2/\varepsilon^2\rceil\). Round \(i=0,\ldots,\Lambda\) tests \(2^{\Lambda-i}\) slots with a robust aggregate of \(8\cdot2^i\) blocks of size \(r\) each and threshold \(\varepsilon/2+(2i+1)\alpha\). Passing entries advance in order. The output is the first final passer or \(x_0\) if empty. Empty slots still incur calls. The [budget proof](../Proofs/StationarityBudget.lean) covers \(K(m+c)+8r2^\Lambda(\Lambda+1)\) queries of the executed plan.

## Comparison and limits

[Hübler, Fatkhullin and He, AISTATS 2025](https://proceedings.mlr.press/v258/hubler25a.html), [Theorem 4 and §3.2, v3](https://arxiv.org/pdf/2410.13849v3), bound a weighted average of gradient norms with a confidence penalty. They discuss the open confidence dependence. The average does not identify a successful point. Uniform subsampling alone can have constant failure even when the average is small. Repeating constant-success runs costs order \((1+v)T\ell\) before validation. Requiring all \(T\) batch estimates to be accurate by median-of-means and a union bound costs order \((1+v)T\log(T/\delta)\) for \(T\ge1\). Both miss the exhibited rate. [Fradin et al., AISTATS 2026](https://proceedings.mlr.press/v300/fradin26a.html), [v2 §6, Theorem 6.1](https://arxiv.org/pdf/2512.18713v2), use additional weak average smoothness and paired evaluations for variance reduction. Neither is available here.

For \(v=1\) and polynomially growing \(\ell\gg\sqrt T\log T\), the total upper improves by order \(\log T\) over the earlier repository bound. More generally for \(0<v\le T\), \(\delta\le1/8\) and large \(T\), the two search terms agree up to constants. At \(1/8<\delta\le1/4\) the optimization term already gives matching total order. The paired results are sharp when
\((1+v)\log^3(2+\ell)\lesssim\sqrt T/\log(1+T/v)\)
in the common dimensional and accuracy regime. For \(v\ge1\) the overall gap is at most order \(\log^3(2+\ell)\), since for \(v>T\) the upper search term is absorbed by the statistical cost. The logarithmic selection overhead is unresolved. For extremely small noise the gap can be larger, and exact gradients admit a deterministic bound independent of confidence. Constants are loose. The contribution is a matching characterization of a previously unresolved confidence regime, with no claim of optimality over all parameters or of a new normalized update.

The case for oral-level significance rests on a separation for the standard variance model. Even when a single gradient estimate to the target accuracy costs only a constant number of samples at fixed confidence, prescribing a very small failure probability changes the optimal power of the optimization scale. The upper bound identifies how to attain that power and the accompanying logarithm with a fixed call budget and an observable output.
