# A smooth local loss cannot multiply the gains from an uplink

[Lower theorem](RelativeGradientBitsLowerBound.lean) · [Parameter range](../Setups/HighDimensionalRelativeGradientBits.lean) · [Two-client setup](../Setups/RelativeGradientBits.lean) · [Hard instances](../Proofs/RelativeBitsCoupling.lean) · [Upper theorem](RelativeGradientBits.lean) · [Algorithm](../Algorithms/RelativeGradientBits.lean)

## The result

Suppose a server gets an exact local value and gradient with every short message from a remote client. Can it combine these sources to do asymptotically better than choosing the better one in advance? The lower bound rules out such a gain in worst-case paired calls, including for randomized algorithms with arbitrary adaptive encoders. It applies even when both clients are smooth and bounded below and the local gradient predicts the mean gradient with strictly less than unit relative error.

Let \(f=(H+K)/2\) on \(\mathbb R^d\). Both losses have \(L\)-Lipschitz gradients, \(f(x_0)-\inf f\le\Delta\), and at every point
\[
\tfrac12(\|\nabla H\|^2+\|\nabla K\|^2)\le(2-\rho)\|\nabla f\|^2,
\qquad 0<\rho\le1.
\]
This is the zero-additive case of [SCAFFOLD, A1](https://proceedings.mlr.press/v119/karimireddy20a/karimireddy20a.pdf). By symmetry about the mean it is exactly the squared relative error bound \((1-\rho)\|\nabla f\|^2\) on either client. It models shared stationary points with controlled disagreement. A flat local client would make side information useless and is excluded for nonconstant means. For a nonlinear example in every dimension use losses \(\sum_i(1\pm t_i)(1-\cos((Ax)_i))\) with dense invertible \(A\) and \(\max_i|t_i|\le\sqrt{1-\rho}/\kappa_2(A)\). Apply singular value bounds to \(A^\top\operatorname{diag}(t)\sin(Ax)\) and \(A^\top\sin(Ax)\). Nonorthogonal rows give interacting directions. One can take \(L=2\|A\|_2^2,\Delta=2d\).

The algorithm knows \(x_0,d,B,L,\Delta,\varepsilon,\rho\), with positive integers \(d,B\) and positive \(L,\Delta,\varepsilon\). It asks at any point for \((\nabla H,H)\) and a \(B\)-bit function of this pair and \((f,\nabla f)\), equivalently of the two client pairs. It may choose the function anew after every reply. Sending the query and local information is free, modeling an asymmetric uplink. Each call charges both evaluations. There are no independent free local probes or private encoder state carrying earlier unreported observations. Success requires measurable output, integrable gradient norm and \(\mathbb E\|\nabla f(X)\|\le\varepsilon\) under the product of algorithm and oracle laws. Replies are deterministic.

Write
\[
T=L\Delta/\varepsilon^2,\quad r=\min\{1/\rho,1+d/B\},\quad S=\lfloor rT/2^{120}\rfloor .
\]
For **every** randomized algorithm and **every** integer budget below
\[
\lfloor rT/2^{128}\rfloor+1
\]
there is an admissible instance independent of its realized seed on which it fails, provided
\[
T\ge2^{120},\qquad 2048 S(\lfloor\log_2 d\rfloor+2)\le\lfloor d/2\rfloor .
\]
The [upper bound](RelativeGradientBits.md) takes the cheaper of \(\lceil3T/\rho\rceil\) local descent calls with a true stopping bit and \(\lceil5d/B\rceil\lceil6T\rceil\) calls coding mean directions. It returns the final stored point with deterministic norm accuracy. Thus on the common range complexity is **Θ(rT)** with universal, very loose constants. These are oracle calls, with no time guarantee. For \(d=j^4,T=j,B=j^2\) and large integers \(j\), the orders at \(\rho=j^{-1},j^{-2},j^{-3}\) are \(j^2,j^3,j^3\). The proof needs space for the longer chain. It leaves smaller dimensions open, including fixed bandwidth on the bit-dominated side as \(T\) grows. Neither the dimension condition nor the numerical thresholds are claimed necessary.

## Why a new lower bound is needed

[Ortega et al., arXiv:2512.22623v2, Algorithm 3, Theorem 3 and (10)](https://arxiv.org/pdf/2512.22623v2) motivate using a server gradient to compress a residual. In the one-worker specialization with worker objective \(f\) and predictor \(H\), the squared discrepancy constant is \(1-\rho\). Their average squared norm bound at step \(1/L\) is \(2L\Delta/[k(1-\omega(1-\rho))]\). A compressor with contraction gain \(1-\omega\) of order \(\min(1,B/d)\) would predict this crossover. The theorem assumes contraction and supplies no converse for arbitrary codes. [Mayekar, Jha and Tyagi, Theorem III.1](https://ece.iisc.ac.in/~htyagi/papers/pm-sj-ht-isit22.pdf) exploit side information in distributed stochastic convex optimization. Here the side information is an exact first-order observation of one fixed loss throughout the run.

[Carmon et al., v3, Theorem 2](https://arxiv.org/pdf/1710.11606v3) give the full-information order \(T\) for first-order smoothness. Taking identical clients loses the growing factor \(r\). [Basu et al., v1, Definitions 4–5](https://arxiv.org/pdf/2308.11153v1) allow binary processing of first-order information in mixed-integer convex optimization. [Xia and Yuan, v2, Theorem 2.3 and §5.2](https://arxiv.org/pdf/2610.19652v2) study exact function values with a Lipschitz bound. The repository's [bit-only converse](BitBudgetedSmoothNonconvexLowerBound.md) adapts that geometry to arbitrary messages. Its reply counting breaks here since even a single local real can distinguish all sign arrays. A coarse directional code for a relative-error vector also misses the problem. A continuous gradient with finite image on connected space is constant, and a pointwise direction code supplies neither a smooth potential nor its exact value. The new step is to realize the side channel as a globally valid smooth client while preserving information bounds on both sources.

[He et al., Theorem 2](https://arxiv.org/pdf/2305.07612) obtain a deterministic communication term of order \(T/\delta\) after normalizing their squared norm target to \(\varepsilon^2\). Their lower bound chooses hard contractive compressors. Substituting \(\delta=B/d\) would neither establish a bound against the algorithm's choice of encoder nor account for the exact local loss.

The repository's [relative-bias lower bound](BiasedNoiseLowerBound.md) already hides a scalar slope using slack from another chain, yielding order \(T/\rho\) for noiseless gradient-only bias. Here the sign of the decoy derivative at its starting coordinate reveals the hidden sign in one bit. Its switching vector field also need not be the gradient of any smooth loss. Replacing the scalar by an entire bit-only chain creates a further obstruction. Its unbounded terms cannot simply be multiplied by a smooth switch, since differentiation would expose unbounded values in the first block. The construction below keeps those terms visible, proves the resulting leakage harmless, and hides fresh workspace information at each stage.

## Construction and proof

1. [Split the space](../Proofs/RelativeBitsGeometry.lean) into halves of dimensions \(\lfloor d/2\rfloor\) and \(m=\lceil d/2\rceil\). Use two independent copies \(F(x),G(y)\) of the [bit-only hard family](../Proofs/BitBudgetInstance.lean), translated to the given start. Each chain hides random sign vectors in separate certificate blocks and in a shared workspace. A certificate means a stage score above \(1/8\). Until the final score reaches \(1/2\), gradient norm is at least \(a/(3s)\). [Choose](../Proofs/RelativeBitsTuning.lean) lengths \(S,\lfloor T/2^{120}\rfloor\) and respective scales \(e_X=2^{18}\varepsilon/\sqrt r,e_Y=\varepsilon\), with \(s=2^{52}e/L,\ a=24es\). Each loss uses at most half the gap and has smoothness at most \(L/8\). The mean is \(F+G\).

2. [Decompose](../Proofs/RelativeBitsMask.lean) \(G=C+M\). Keep all unbounded certificate terms and a common workspace profile in \(C\). This removes workspace signs from \(C\), including from its gradient. The remaining mixture difference has \(|M|\le67a_Y\) and \(\|\nabla M\|\le10^4 a_Y/s_Y\). For \(\rho\le1/2\) set
\[
H=F+\rho(G-bM),\qquad K=2f-H .
\]
The [smooth cutoff](../Proofs/RelativeBitsGate.lean) \(b(x)\) equals one through final first-chain score \(1/4\) and zero from \(1/2\) onward, with zero derivative on both plateaus. The bound on the **value** of \(M\) controls the terms from differentiating the cutoff even for unbounded probes. Using \(\rho s_Y^2\le s_X^2\), [the second derivative estimates](../Proofs/RelativeBitsClient.lean) give smoothness \(L/2\) for \(H\), hence at most \(L\) for \(K\). Boundedness below follows from the bounded correction and positive coefficients of both losses. For \(\rho>1/2\) use \(H=K=f\).

3. [Verify dissimilarity](../Proofs/RelativeBitsDissimilarity.lean) everywhere. Write \(v=\nabla F,w=\nabla G,h=\rho M\nabla b,z=b\nabla M\). The squared local error minus its allowance is
\[
\|h\|^2+\rho\|z\|^2-(1-\rho)\|v\|^2-\rho(1-\rho)\|w-z\|^2 .
\]
While the cutoff can contribute, the first two terms total at most \(2\rho(10^4 a_Y/s_Y)^2\), covered by the first chain's gradient since \(\rho r\le1\). Once its final score reaches \(1/2\), both correction terms vanish. Simply hiding the second chain permanently would fail near stationarity of the first.

4. [Simulate](../Proofs/RelativeBitsChannels.lean) the entire run with \(H=F+\rho C\) in the cutoff case. Fix the algorithm seed. Conditional on the second chain, the first must pass its stages even with full first-order answers. Conditional on the first, exact observations of \(C\) can reveal certificate information. [Count separately](../Proofs/RelativeBitsCounting.lean) by erasing a certificate sign vector before it becomes visible, and by erasing a workspace sign vector while fixing everything else. In the latter count the exact local pair can be recomputed along every message path. Only \(2^{Bn}\) continuations need be counted in a window of \(n=\lfloor m/(32B)\rfloor\) calls. Use zero window for full visibility, including both chains when \(\rho>1/2\). The budget is below both \(2S\) and \((n+2)\lfloor T/2^{120}\rfloor\) with the appropriate second window. The two exceptional fractions are each at most \(1/4\), including the output as a probe.

5. Outside their union the first chain never triggers the switch, so [all actual replies coincide](../Proofs/RelativeBitsCoupling.lean) with the simulation. The second still has gradient norm at least \(4\varepsilon\) at output. [Finite averaging](../Proofs/RelativeBitsFailure.lean) over signs gives one fixed instance with mass greater than \(1/4\) at that threshold, contradicting expected accuracy for any measurable, integrable successful run. This step allows arbitrary randomized algorithms without choosing the losses after seeing their seed.
