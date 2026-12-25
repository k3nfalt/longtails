# A sharp threshold for relative subgradient errors

How much of a subgradient can be lost before even unlimited local computation fails to give a dimension-independent linear rate? For the class below, the critical relative error is exactly the ratio of sharpness to Lipschitz constant. The [lower theorem](RelativeSharpLowerBound.lean) gives the quantitative obstruction as this ratio is approached from below. The [upper theorem](RelativeSharp.lean) and [algorithm](../Algorithms/RelativeSharp.lean) attain the same order.

## Statement

Let \(m=\mu/L\) and \(\beta=m-\alpha\). The [common model](../Setups/RelativeSharp.lean) has a convex, globally \(L\)-Lipschitz objective on \(\mathbb R^d\) with nonempty solution set \(X_*\),
\[
 f(x)-f_*\ge\mu\,\mathrm{dist}(x,X_*),\qquad
 \mathrm{dist}(x_0,X_*)\le D.
\]
A call at any point returns only \(G(x)\), a fixed map with
\(\|G(x)-g\|\le\alpha\|g\|\) for some \(g\in\partial f(x)\) at that point. All parameters and the initial point are public. There is no access to function values or fresh independent estimates. Success requires integrability and \(\mathbb E\,\mathrm{dist}(X,X_*)\le\varepsilon\) for the actual output. The expectation is over the algorithm and oracle seed laws. The hard oracles are deterministic.

For \(0\le\alpha<m\le1/64\) and \(0<\varepsilon\le D/16\), put
\[
 n=1+\left\lfloor\frac{\log(D/\varepsilon)}{1024\beta^2}\right\rfloor,\qquad
 d\ge n\left\lceil4096(n+1)^2\left(\frac{D}{\varepsilon\beta^3}\right)^2\right\rceil .
\]
The [lower setup](../Setups/RelativeSharpHighDimensional.lean) adds just these parameter restrictions. For every randomized algorithm and every integer budget \(0\le k<n\), some fixed admissible instance defeats success. The instance can depend on the algorithm and budget, independently of the realized seed. There is no span, query-radius or output restriction. The [last-iterate upper bound](RelativeSharp.md) costs at most \(\lceil8\beta^{-2}\log(D/\varepsilon)\rceil\) calls on this regime, in every dimension. Thus the common minimax rate is
\[
 \Theta\!\left(\frac{\log(D/\varepsilon)}{(\mu/L-\alpha)^2}\right).
\]
For example, take \(L=128,\mu=D=1,\varepsilon=1/16\) and \(\alpha=(1-\tau)/128\) for any \(0<\tau\le1\), with the displayed dimension. This is a nonempty family with unbounded complexity as \(\tau\downarrow0\).

Two consequences clarify the result.

* At any fixed \(0<m\le1/64\), the cost relative to clean feedback grows by \((1-\alpha/m)^{-2}\). For a larger error allowance \(\alpha\ge m\), any proposed dimension-uniform finite budget fails by choosing a smaller allowance arbitrarily close to \(m\) from below and a sufficiently large dimension. An algorithm tuned for the larger allowance is among the unrestricted algorithms in the lower theorem. This is a consequence by inclusion, beyond the Lean parameter range. It makes no assertion of impossibility in a fixed dimension.
* An absolute error allowance \(R=\alpha L\) includes all these oracles by Lipschitzness. The same lower obstruction therefore applies to that broader class. The [upper proof](../Proofs/RelativeSharpDescent.lean) uses only this absolute bound after bounding the subgradient norm. The two Lean statements use the relative model.

## Why a sharp objective can have nearly uninformative subgradients

The construction couples a high-dimensional direction that the oracle can hide to a sequence of much smaller visible displacements. Work in coordinates centered at \(x_0\) and normalize the objective by \(L\). For \(k\) calls, take orthogonal unit directions \(u_0,\ldots,u_k\), \(q=16\beta\), and
\[
 r_i=D(1-q^2)^{i/2},\quad p_i=-\sum_{j<i}q r_j u_j,\quad t=p_k-r_k u_k .
\]
The [tail identity](../Proofs/RelativeSharpChain.lean) gives \(\|t-p_i\|=r_i\). Write \(z=x-t\), \(z_i=\langle u_i,z\rangle\), \(a=\alpha(1-8\beta)\) and \(b=\sqrt{(1-4\beta)^2-a^2}\). Take the maximum of \(m\|z\|\), \(\|x\|-2D\), and the following pieces for \(i<k\)
\[
 a\|z-z_i u_i\|+b z_i+
 4\beta\left(\sqrt{\|x-p_i\|^2+r_i^2}-2r_i\right).
\]
The [maximum](../Proofs/RelativeSharpInstance.lean) is zero at \(t\), globally sharp, and has a unique minimizer. The first two summands of each indexed piece have orthogonal subgradients with combined norm \(1-4\beta\) when the perpendicular vector is nonzero. The final summand has gradient norm at most \(4\beta\). The oracle drops the first summand's subgradient, of norm \(a\), while the full subgradient has norm at least \(1-8\beta\). At a zero perpendicular vector it chooses zero for that summand and drops nothing. On either radial piece it answers exactly. These [precision estimates](../Proofs/RelativeSharpFacet.lean) are global, including at ties where one maximizing piece is selected. They simultaneously give Lipschitzness and the pointwise relative guarantee.

The dropped vector still contributes almost \(\alpha\|z\|\) to the objective at an unexplored coordinate. This pays for most of the sharpness near the threshold. The visible part accounts for the remaining margin. Adding a full radial norm to a clean chain without removing its axial component would lose the orthogonality needed to keep the sharpness and relative-error constants aligned.

For queries with small projections on all as-yet-unexposed directions, the [margin estimates](../Proofs/RelativeSharpMargins.lean) show that the first unseen indexed piece beats the radial growth term and all later pieces inside the radius-\(8D\) ball. The virtual squared radius \(r_i^2\) cancels the squared prefix increment in passing from one square root to the next. The remaining variation is controlled by the small projection, whereas \(r_i-r_{i+1}\ge128\beta^2 r_i\). Outside the ball the outer cone beats all unseen pieces and the radial growth term under the corresponding relative projection bound. Previously seen pieces may win anywhere. The [exposure proof](../Proofs/RelativeSharpExposure.lean) therefore limits each reply to the cone or a formula using at most the first new direction.

There is still a leak. Which piece wins can depend on the whole hidden target. A simulated algorithm that guesses one maximizer using a truncated target need not reproduce the actual transcript. The [tree argument](../Proofs/RelativeSharpTree.lean) considers every word of length \(k+1\) over \(k+1\) possible visible replies, including the cone. For each word the simulated query at time \(j\) depends only on directions with indices below \(j\). Choose independent sign vectors on disjoint coordinate blocks, normalized to unit length, with a permutation of blocks. Apply the [sign concentration estimate](../Proofs/EscapeChainFamily.lean) to each query divided by \(D+\|x\|\), the output and every hidden direction. The [union bound](../Proofs/RelativeSharpHiding.lean) at threshold \(\varepsilon\beta^3/(16D)\) absorbs even the exponential number of words with polynomial block width. The actual sequence is one of those words. At least half of the tables force distance at least \(4\varepsilon\) for each fixed seed, including at zero calls. Integrating the finite sum of losses selects a seed-independent table. See the [simulation](../Proofs/RelativeSharpSimulation.lean), [calibration](../Proofs/RelativeSharpBudget.lean), [admissibility](../Proofs/RelativeSharpHardness.lean) and [execution](../Proofs/RelativeSharpLower.lean).

## Closest comparisons and scope

[Nedić and Bertsekas, (3.1), Lemma 3.1 and Assumptions 3.1–3.2](https://web.mit.edu/dimitrib/www/sgd_noise_an6.pdf) supply the low-noise distance inequality. Setting the approximate-subgradient slack to zero and the error bound to \(\alpha L\) gives the upper recursion. The converse addresses whether this sufficient margin is necessary even for algorithms outside the subgradient method. The relative error convention follows [Vasin et al., v3, Assumption 2](https://arxiv.org/pdf/2503.06628v3) with a subgradient selection in place of a smooth gradient. The [upper note](RelativeSharp.md) gives applications to deterministic compression and nonlinear grouped regression with coupled coordinates. A worst-case relative oracle can be more adversarial than a specific implementation of rounding.

[Wang, v1, Theorems 1–2 and §3](https://arxiv.org/pdf/2512.13863v1) gives the radius recurrence and an exact-oracle lower bound for span methods under general error bounds. We use the linear profile and global sharpness. The [existing randomized clean bound](SharpLipschitzConvexLowerBound.md) concerns objective accuracy and exact values and subgradients. Neither clean rate diverges with relative error. Substituting \(\mu-\alpha L\) into a clean hard instance would only guarantee the smaller sharpness. The perpendicular term and the analysis of the active-piece index are needed to preserve the original sharpness. Batching a fixed reply returns no new information. A known regularizer can be added locally to the replies, so the arbitrary-algorithm lower bound covers such transformations.

[Gösgens and Van Parys, v1, Theorems 1–2](https://arxiv.org/pdf/2510.03072v1) study nonsmooth objectives and a cumulative error budget. Saturating that budget on a few calls need not respect a pointwise relative bound, and their class does not enforce the sharpness used here. [Vasin and Gasnikov, v1, Theorem 4.1](https://arxiv.org/pdf/2611.38643v1) construct smooth strongly convex quadratic examples for first-order span methods. A differentiable function at an isolated unconstrained minimum cannot have positive linear growth there. These lower bounds do not establish the relative precision threshold in this model.

The dimension bound is sufficient and large. Optimal dimension dependence, access to exact values, and matching lower bounds for larger sharpness ratios remain outside the claim.
