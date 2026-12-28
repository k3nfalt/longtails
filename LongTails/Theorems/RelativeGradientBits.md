# How much does a local gradient save on an uplink?

[Upper theorem](RelativeGradientBits.lean) · [Two-client setup](../Setups/RelativeGradientBits.lean) · [Algorithm](../Algorithms/RelativeGradientBits.lean) · [Descent and execution](../Proofs/RelativeBitsDescent.lean) · [Matching lower bound](RelativeGradientBitsLowerBound.md)

A server has a local loss and can ask for a short message about a remote loss at the same point. Can an adaptive code exploit the local information to beat both local descent and coding the aggregate gradient? For smooth nonconvex stationarity the minimax answer, up to constants in the high-dimensional regime below, is no. Write
\[
T=L\Delta/\varepsilon^2,\qquad r=\min\{1/\rho,1+d/B\}.
\]
The cost is **Θ(rT) paired calls**. At small bandwidth one bit per call suffices to exploit local accuracy. Once the bit budget reaches order \(\rho d\), coding the aggregate starts to compete. At order \(d\) bits, exact first-order complexity is recovered up to constants.

## Information and assumptions

Let \(H,K:\mathbb R^d\to\mathbb R\) be differentiable, bounded below, each with \(L\)-Lipschitz gradient. Minimize \(f=(H+K)/2\), with \(f(x_0)-\inf f\le\Delta\). The setup represents the second client by \(K=2f-H\) and spells out the implied smoothness of the mean. The public parameters are \(x_0,d,B,L,\Delta,\varepsilon,\rho\) with positive integer \(d,B\), positive \(L,\Delta,\varepsilon\) and \(0<\rho\le1\). At every point require
\[
\|\nabla H-\nabla f\|^2\le(1-\rho)\|\nabla f\|^2
\quad\Longleftrightarrow\quad
\tfrac12(\|\nabla H\|^2+\|\nabla K\|^2)\le(2-\rho)\|\nabla f\|^2 .
\]
The equivalence follows by expanding the two squares around their mean. This is [Karimireddy et al., ICML 2020, A1](https://proceedings.mlr.press/v119/karimireddy20a/karimireddy20a.pdf) for two clients, zero additive term and squared dissimilarity constant \(2-\rho\). See also [Vaswani et al., AISTATS 2019, §2](https://proceedings.mlr.press/v89/vaswani19a/vaswani19a.pdf) on strong growth. This regime ensures every local stationary point is stationary for the mean. It excludes opposing client gradients at a stationary point of the mean. At dissimilarity constant 2, a completely flat local loss is allowed. No convexity, gradient bound, Hessian similarity, stochastic sampling or distance to a minimizer is required.

For example, two parties may reweight a shared collection of nonlinear features. Take an invertible dense matrix \(A\), with nonorthogonal rows, and client losses
\[
\sum_i (1\pm t_i)(1-\cos((Ax)_i)),\qquad
\|t\|_\infty\le\sqrt{1-\rho}/\kappa_2(A).
\]
The deviation gradient is \(A^\top\operatorname{diag}(t)\sin(Ax)\), while the mean gradient is \(A^\top\sin(Ax)\). The largest and smallest singular values give the claimed bound. One may use \(L=2\|A\|_2^2\) and \(\Delta=2d\), or the actual starting gap. The coordinates interact in arbitrary dimension.

Each call submits a point and an arbitrary encoder. The reply consists of the full local gradient and value and one of \(2^B\) messages. The encoder sees the local pair and the exact mean value and gradient. This is equivalent to seeing the two client pairs since either remote pair or mean pair can be reconstructed from the other given the local pair. The query, encoder description, and passing the local pair to the encoder are free. The new access model captures an uplink bottleneck with an available local predictor. Only the current pairs are inputs to the encoder, though its choice can use all previous replies. There is no independent remote memory of unreported data. Every call charges both evaluations, including repeated queries. This is an oracle count, with no elapsed-time or total duplex bit claim.

## Algorithm and guarantee

The algorithm takes the cheaper of the following exact budgets, with ties going to the first.
\[
\min\left\{\left\lceil\frac{3L\Delta}{\rho\varepsilon^2}\right\rceil,
\left\lceil\frac{5d}{B}\right\rceil
\left\lceil\frac{6L\Delta}{\varepsilon^2}\right\rceil\right\}.
\]
It returns its final stored point. In the first branch the remote response tests whether the **true** gradient norm is at most \(\varepsilon\). A passing point stays fixed thereafter. Otherwise the algorithm subtracts \(\nabla H/L\). The smooth upper model decreases by at least
\((\|\nabla f\|^2-\|\nabla H-\nabla f\|^2)/(2L)\), hence by more than \(\rho\varepsilon^2/(2L)\) on a failed test. All tests are included in the budget.

The second branch reuses [quantized GD](../Algorithms/QuantizedGd.lean) and its [packing and progress proof](../Proofs/BitBudgetQuantizedGd.lean). It queries successive blocks of a code for the normalized mean gradient and the stopping flag at the same point. The code rounds each coordinate after scaling the unit vector by \(2\sqrt d\), retaining signs. After decoding, a failing point moves by minus the signed integer vector times \(6\varepsilon/(25L\sqrt d)\). The independent ceilings retain the cost of entire codewords even when \(B>d\).

Both executions yield \(\|\nabla f(X)\|\le\varepsilon\) deterministically. The common formal success criterion requires measurability, integrability and \(\int\|\nabla f(X)\|\,dP\le\varepsilon\) under the product of the algorithm and oracle laws. For \(T\ge1\) the upper budget is at most \(35rT\), since \(\lceil 5d/B\rceil\le5(1+d/B)\) and \(\lceil6T\rceil\le7T\). The [lower theorem](RelativeGradientBitsLowerBound.lean) covers every smaller integer budget than \(\lfloor rT/2^{128}\rfloor+1\) when
\[
T\ge2^{120},\qquad
2048\lfloor rT/2^{120}\rfloor(\lfloor\log_2 d\rfloor+2)\le\lfloor d/2\rfloor .
\]
The constants are very loose. The upper guarantee holds in every positive dimension. The lower regime permits a growing crossover, for instance \(d=j^4,T=j,B=j^2\) and \(\rho=j^{-1},j^{-2},j^{-3}\) for sufficiently large integers \(j\). The respective orders are \(j^2,j^3,j^3\). Fixed \(B\) and growing \(T\) on the bit-dominated side eventually violate this dimension condition.

## What the comparison establishes

[Ortega et al., CAFe-S, arXiv:2512.22623v2, Algorithm 3 and Theorem 3](https://arxiv.org/pdf/2512.22623v2) send a server predictor and compress the difference. Take their one remote objective to be the mean \(f\), computable by the encoder, and the predictor loss to be \(H\). Their Assumptions 1–3 then hold with local squared factor 1 and server discrepancy \(G^2=1-\rho\). Equation (10) gives average expected squared norm at most \(2L\Delta/[k(1-\omega(1-\rho))]\) for step \(1/L\). A uniform iterate and Jensen give expected norm accuracy. A contraction with \(1-\omega\) of order \(\min\{B/d,1\}\) would yield the same order as our bound. This predicts the dependence. A contraction parameter by itself does not specify a fixed message length. With fixed side information and a finite codebook, even a randomized one, a residual of length \(t\) can improve on reproduction by zero only if there is a nonzero codeword of length below \(2t\). For a codebook law independent of that residual, this probability vanishes as \(t\downarrow0\). This observation concerns all-scale contraction, not the impossibility of coding at a target tolerance.

The relative branch adapts [Ajalloeian and Stich, v2, Assumption 4 and Theorem 4](https://arxiv.org/pdf/2008.00051v2) with zero variance and zero additive bias, using one bit for deterministic selection. The other branch uses the repository's [bit-only upper bound](BitBudgetedSmoothNonconvexUpperBound.md). The underlying descent rates are known. The main new claim is the [converse](RelativeGradientBitsLowerBound.md) for their simultaneous use with a genuine smooth local loss, even for unrestricted adaptive codes. It rules out an asymptotic gain from jointly processing the sources over the better separate strategy in the stated regime. It gives no such conclusion for a specific compressor, a fixed client pair, or extra uncharged local queries.
