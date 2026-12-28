# Why relative noise still makes stationarity a search problem

[Lower theorem](StrongGrowthConfidenceLowerBound.lean) · [Setup](../Setups/HighDimensionalStrongGrowthConfidence.lean) · [Hard objective](../Proofs/StrongGrowthPulse.lean) · [Oracle](../Proofs/StrongGrowthMask.lean) · [Matching upper theorem](StrongGrowthConfidenceUpperBound.lean) · [Algorithm](../Algorithms/StrongGrowthConfidence.lean)

## Claim and scope

Let \(T=L\Delta/\varepsilon^2,\ D=\log(1+1/B),\ h=\log(1/(4\delta))\). For **every** randomized adaptive method and every nonnegative integer call count strictly below
\[
 1+\left\lfloor\max\left\{\frac{(1+B)T}{2^{53}},
          \frac{\sqrt T\,h}{2^{14}D}\right\}\right\rfloor
\]
there exists an admissible instance on which it fails to return a measurable point \(X\) with \(\Pr(\|\nabla f(X)\|\le\varepsilon)\ge1-\delta\). The instance may depend on the method and count. It is fixed before the seed is realized. At \(B=0\) take the second term as zero, also Lean's value.

The [shared specification](../Setups/StrongGrowthConfidence.lean) gives the method \(d,L,B,\Delta,\varepsilon,\delta,x_0\). The objective has \(L\)-Lipschitz gradient on Euclidean space, finite infimum and gap at \(x_0\) at most \(\Delta\). The only feedback at a query \(x\) is an integrable unbiased gradient sample with integrable squared error of mean at most \(B\|\nabla f(x)\|^2\). The map is jointly measurable in point and sample, samples are IID, and the method has its own independent seed. Queries and the returned point can be arbitrary. In particular there is no span restriction. The relative moment model is the strong growth condition of [Vaswani, Bach and Schmidt, Theorem 3](https://proceedings.mlr.press/v89/vaswani19a.html) with constant \(1+B\), allowing general stochastic vectors. Its use for random coordinate transmission, nonlinear examples with interacting coordinates, and comparison with expectation and restart guarantees are detailed in the [upper note](StrongGrowthConfidenceUpperBound.md).

Both results assume \(L,\varepsilon>0,\ B\ge0,\ 0<\delta\le1/16\). The lower wrapper strengthens only the parameter range to
\[
 T\ge 2^{26},\qquad d\ge2^{40}(1+(1+B)T)^4 .
\]
For example take \(L=\varepsilon=B=1,\Delta=2^{26}\), any permitted confidence and round that dimension up. The upper theorem permits \(T\ge1\) and all finite dimensions. On the common range the minimax complexity is
\[
 \Theta\left((1+B)T+\sqrt T\,\log(1/\delta)/D\right).
\]
Indeed \(h\ge\frac12\log(1/\delta)\), the upper logarithm is at most twice \(\log(1/\delta)\), and the maximum and sum differ by at most two. At fixed \(B>0\) the confidence term dominates for \(\log(1/\delta)\gg\sqrt T\). There is no residual logarithmic gap even for confidence beyond exponential in \(T\). The numerical constants and sufficient dimension are loose.

## Two obstructions

The [first term](../Proofs/StrongGrowthChain.lean) specializes the existing [randomized chain failure proof](../Proofs/HighProbabilityChainFailure.lean) at zero gap and additive noise **coefficients**, retaining the relative coefficient \(B\). This part uses the large dimension and already defeats success \(3/4\), including zero calls. [Arjevani et al., v2, Theorem 3](https://arxiv.org/pdf/1912.02365v2) develop stochastic zero-chain lower bounds with a uniform variance budget and expected norm criterion. [Theorem 4.1 of arXiv:2608.09004v1](https://arxiv.org/pdf/2608.09004v1) treats uniformly bounded errors. Neither absolute noise constraint enforces zero variance at stationary points or supplies the confidence dependence proved here.

The second term uses only one projection. [Chewi, Bubeck and Salim, ALT 2023, §2.1 and Theorem 2](https://proceedings.mlr.press/v201/chewi23a.html) use a periodic exceptional interval for exact first-order search. The repository's [absolute variance bound](SharpConfidenceStationarityLowerBound.md) already conceals such intervals by a fixed-probability mask. Its search denominator is \(\log(1+L\Delta/\sigma^2)\). Substituting \(\sigma^2=BL\Delta\) looks tempting. However its fixed mask can return a nonzero background at a root, which violates strong growth for every finite \(B\). Changing to an independent erasure of the whole gradient also fails to give the desired argument. When the gradient is revealed, its value distinguishes an active interval, and a zero reply at a known root cannot be charged the same way as a masked background. The new lower bound handles the singular information at roots and the large-\(B\) regime simultaneously.

## A family of overlapping phases

For \(B>0\) use \(M=\lfloor\sqrt T/16\rfloor,\ K=\lceil h\rceil,\ P=\Delta/(16\varepsilon),\ H=8M\varepsilon\). Let
\[
 u(z)=(1-2M|\operatorname{fract}(z)-1/2|)_+,\quad
 a=\int_0^1 u(z)\,dz,\quad z_i=\langle e,x\rangle/P-i/(MK)
\]
for a unit vector \(e\) and \(0\le i<MK\). Set \(f_i(x)=PH(az_i-\int_0^{z_i}u(z)\,dz)\). The [periodic primitive bounds](../Proofs/StationarityPulse.lean) give \(1/(4M)\le a\le1/M\), gap at most \(2PH/M\le\Delta\), and gradient \(H(a-u(z_i))e\) with Lipschitz constant at most \(2MH/P\le L\). Outside the pulse the norm is at least \(2\varepsilon\).

Write \(s=u(z_i),\ r=a-s,\ b=\min(B,1),\ t=(1+b)/(1+B),\ p=1/(1+br^2)\). Let \(C_q\) equal \(1/q\) with probability \(q\) and zero otherwise. Return
\[
 H C_t(a-s C_p)e
\]
with independent coins and fresh randomness. The mean is \(Hre\) and the second moment is \(H^2 r^2(1+b s^2)/t\le(1+B)H^2r^2\). At roots the inner coin is deterministic and the reply vanishes. For \(B>1\) the outer coin makes even the background random. For \(0<B\le1\) the gate is always open. It keeps the cost proportional to \(D\) when \(B\) is large.

## Bounding information near a stationary point

Fix a seed and the sequence of outer coins. Follow the [reference transcript](../Proofs/StrongGrowthTranscript.lean) of replies \(HaC_t e\), using each query the method would make on those replies. When the gate is open and \(s>0\), the conditional probability of hiding a visit is \(1-p\), whose negative logarithm \(\log(1+1/(br^2))\) is infinite at a root. A disjoint list of \(M\) known phase locations would let the algorithm probe the roots directly. Simply counting visits would be invalid.

The [grid argument](../Proofs/StrongGrowthGrid.lean) uses \(K\) times as many phases. At a fixed active query label each phase by its side of the triangular peak, the sign of \(r\), and \(j=\lfloor K|r|\rfloor\). On either slope distinct phases have heights separated by at least \(2/K\). Thus at most four active phases have any given \(j\). Charge each
\[
 D_b+2+2\log(K/(j+1))+K\mathbf1_{\{j=0\}},\qquad D_b=\log(1+1/b).
\]
For \(j>0\) this covers the negative log probability of hiding. For \(j=0\) the charge already reaches \(h\), enough to discard that phase from the survival argument. The telescoping bound \(\sum_{j=0}^{K-1}\log(K/(j+1))\le K\) limits total charge to \(44KD_b\) for each open gate. Closed gates and inactive phases cost zero. Since \(tD_b\le2D\), this also obtains the right dependence at high noise. Omitting the outer gate would leave a contribution from near-root phases too large for this estimate.

If accumulated charge \(c_i<h\), the inner coins keep the true run on the reference path with probability at least \(e^{-c_i}\ge4\delta\). If the reference output lies outside pulse \(i\), it then fails on that instance. The output can cover at most \(44K\) phases by the same grid estimate. The [conditional bound](../Proofs/StrongGrowthSearch.lean) therefore sums at least
\[
 4\delta\left(MK-44K-44KD_b\,N_{\rm open}/h\right)
\]
failure probability over the family. Here \(N_{\rm open}\) counts open gates among \(N\) calls. The bound is valid even when its right side is negative. [Integration](../Proofs/StrongGrowthFailure.lean) uses \(\mathbb E N_{\rm open}=Nt\) and yields mean failure at least \(2\delta\) when \(352ND\le Mh\). It integrates actual output events after fixing the common path pointwise. If an output is nonmeasurable the required guarantee already fails. Otherwise averaging over the seed and then selecting one phase gives a single hard instance. The [final proof](../Proofs/StrongGrowthLower.lean) checks the integer threshold and combines the two obstructions.

The contribution of the pair is the confidence law for arbitrary smooth objectives under relative second moments. The one-dimensional obstruction supplies the extra confidence cost, while the chain supplies the high-dimensional optimization cost. The proof does not establish dimension-optimal thresholds, a lower bound for stronger samplewise smoothness, or the same complexity with value feedback.

The case for oral-level significance rests on identifying the full minimax transition for this canonical relative noise class. The construction shows how stationary points with noiseless replies can still be expensive to locate, and the matching algorithm resolves the confidence dependence all the way to the exact-gradient limit.
