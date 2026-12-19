# How many passes does local Newton refinement require?

For a strongly convex finite sum, a single pass recovers a quadratic objective exactly. With Lipschitz variation of the Hessians, even a **one-dimensional** problem can require order \(n\log\log n\) component queries at polynomial relative accuracy. This holds for randomized algorithms that see the complete second derivative of each queried component. The key is to hide the next minimizer displacement in a fresh component at each scale, while controlling queries that jump directly to a much smaller scale.

[Lean lower bound](StrongFiniteSumHessianLowerBound.lean) · [Setup](../Setups/StrongFiniteSumHessian.lean) · [Hard family](../Proofs/NestedComponentTree.lean) · [Adaptive search proof](../Proofs/NestedComponentSearch.lean) · [Execution](../Proofs/NestedComponentExecution.lean)

## Model and result

Let \(F=n^{-1}\sum_{i=1}^n f_i\) on \(\mathbb R^d\), where \(f_i\) are twice continuously differentiable. Assume \(F-\mu\|\cdot\|^2/2\) is convex, a minimizer \(x_*\) satisfies \(\|x_*\|\le R\), and for every \(x,y\),
\[
 \frac1n\sum_i \|\nabla^2 f_i(x)-\nabla^2 f_i(y)\|_{\rm op}^2
 \le H^2\|x-y\|^2 .
\]
The public parameters \(n,d,H,\mu,R,\varepsilon\) are positive, with \(n,d\) integers. There is no bound on the Hessian norm, initial objective gap, or query radius. One call at any chosen \((i,x)\) returns the value, gradient and full Hessian of \(f_i\) at \(x\). The output may be any point. Success requires a measurable output and an integrable gap with expectation at most \(\varepsilon\) under the execution law.

Write
\[
 B=\frac{\mu\sqrt n}{H},\qquad r=\min\{R,B\},\qquad
 K=\left(\frac{HR^3}{\sqrt n(\varepsilon+\mu R^2)}\right)^{2/7},\qquad
 D=(d/n^3)^{1/10},
\]
\[
 L=\log\left(1+\frac{\log(1+\mu r^2/\varepsilon)}{1+\log(B/r)}\right).
\]
Every algorithm at every integer cap strictly below
\[
  1+\left\lfloor \frac{n}{2^{24}}\big(1+\min\{K,D\}+L\big)\right\rfloor
\]
fails on some fixed instance with an exact oracle. The instance can depend on the policy and cap and is independent of the realized seed. Thus the lower bound is of order \(n(1+\min\{K,D\}+L)\). The small universal constant is conservative. The global term reaches \(nK\) when \(d\ge n^3 K^{10}\). The dimension exponent is a sufficient hiding estimate. Its optimality is open.

This is one second-order optimization problem with one lower-bound theorem. The [convex finite-sum model](../Setups/ConvexFiniteSumMeanSquareHessian.lean) supplies the oracle, objective, regularity and accuracy definitions. Strong convexity of the average captures the local acceleration question for regularized empirical risk. For instance take logistic losses on nonorthogonal rows \(a_i\) plus \(\mu\|x\|^2/2\). The bound holds with \(H=(n^{-1}\sum_i\|a_i\|^6)^{1/2}\), by the scalar third derivative bound of one. One may use \(R=\|\nabla F(0)\|/\mu\) or any larger positive radius. Adding arbitrary quadratic forms whose matrices sum to zero allows indefinite components. The construction itself uses nonlinear radial cutoffs multiplying linear forms, coupling coordinates in higher dimensions.

## Where the lower bound comes from

**Initial and global costs.** Apply the [existing adaptive convex lower-bound construction](ConvexFiniteSumMeanSquareHessianLowerBound.md) at tolerance \(\varepsilon+\mu R^2\). [Regularization](../Proofs/StrongComponentReduction.lean) adds the same known quadratic \(\mu\|x\|^2/2\) to each component, so every query is simulated with one call. Comparison with the old minimizer keeps the new minimizer in the radius and increases the old gap relative to the new one by at most \(\mu R^2/2\). This also transfers integrability. A quadratic hidden in one component gives the initial scan cost. The [dimension calculation](../Proofs/StrongComponentBudget.lean) uses a chain of length proportional to the smaller of \(K,D\). These reductions are supporting arguments.

**Local cost.** Start with every component equal to \(\mu\|x\|^2\). Maintain a center \(c\) and radius \(s\), starting at \(0,r\). Within distance \(3s\), all component Hessians are \(2\mu I\) and the average gradient is \(2\mu(x-c)\). Set
\[
 t=s^2/(2^{48}B),\qquad z=c\pm 8t e
\]
for a fixed unit vector \(e\). Pick an independent uniform component and a fair sign. Add to this component alone
\[
  2n\mu\langle c-z,x-c\rangle\,\chi(\|x-c\|^2/s^2),
\]
where the \(C^3\) cutoff is one through argument one and zero from four onwards. Recurse at \(z,t\). The next support lies strictly in the current affine region. There the gradient shift is exactly \(2\mu(c-z)\) after averaging. Outside the current support the complete jet is unchanged.

The [bump estimates](../Proofs/NestedComponentBump.lean) and [inductive invariant](../Proofs/NestedComponentGeometry.lean) bound the component Hessian deviation by \(n\mu\) and its directional derivative by \(\sqrt n H/2\) on unit directions. At any point at most one component Hessian deviates from the baseline. This ensures average curvature at least \(\mu I\). For a pair of endpoints only two components can contribute a Hessian difference, and the segment estimate for each gives the required mean-square bound, even when the segment crosses many annuli. The final center is the exact minimizer, as shown by the [objective and gap bounds](../Proofs/NestedComponentInstance.lean).

**Queries can skip levels.** Conditional uniformity after failed guesses would be unjustified. Instead count complete strings of owners and signs, fixing an arbitrary algorithm seed. At depth \(k\) there are \((2n)^k\) strings. A fixed output is in the terminal ball on at most \(n^k\) strings since the two child regions are disjoint. Let \(M_k=(3n/2)^k(1+4/n)^T\) bound the successful strings with \(T\) further queries. For one additional query, charge the response of the current unperturbed family on *all* strings, costing at most \(M_k\). For strings whose response differs, the count is at most \(4M_k/n\). Indeed, charge the response after just the first displacement on the two signs of the queried owner, costing \(2M_{k-1}\). For each of the \(n\) owners, at most one child can alter that response further. Induction on depth charges at most \(n(4/n)M_{k-1}\) more. The sum is \(4M_k/n\). This simultaneous induction handles arbitrary adaptive guesses and arbitrary final outputs.

The resulting fraction is at most \((3/4)^k(1+4/n)^T\), at most half for \(k\ge5,\ 32T\le nk\). Missing the terminal ball costs at least \(\mu s_k^2/2\). Finite averaging over the input strings gives one input with excessive expected gap. The [scale calculation](../Proofs/NestedComponentTuning.lean) uses \(\log(2^{48}B/s_k)=2^k\log(2^{48}B/r)\), yielding the term \(L\) when it exceeds a universal constant. The scan covers bounded depths.

## Comparison and scope of novelty

* [Arjevani, Shamir and Shiff, Theorem 1](https://arxiv.org/pdf/1705.07260v2) give the deterministic full-jet lower bound for one strongly convex objective, including a gradient-Lipschitz cap and a doubly logarithmic local term. [Kornowski and Shamir, Theorems 1 and 3, footnote 2](https://arxiv.org/pdf/2010.06642v2) treat deterministic higher-order algorithms with an initial distance bound. They anticipate a randomized extension. Their low-dimensional bound grows with dimension. [Bai and Bullins, ICLR 2025, Theorem 2 and conclusion](https://arxiv.org/pdf/2409.10773v3) explain why their asymmetric \(q<p+\nu\) construction only handles deterministic or zero-respecting methods. Here \(p=q=2,\nu=1\). For \(n=1\), the local bound handles randomization even in one dimension. The result does not cover arbitrary higher orders or impose a separate gradient-Lipschitz cap.
* [Tsedenov and Kovalev, A1, Theorem 2, Corollary 1](https://arxiv.org/pdf/2610.10495v1) use the same mean-square condition with a convex average. Their lower bound assumes IID uniform indices and a second-order span rule. The upper bound costs \(O(n\log(n+1)+n^{6/7}(HR^3/\varepsilon)^{2/7})\) in expectation for expected gap. The repository already removes the index and span restrictions on the convex lower side. Our stronger average-curvature assumption changes the question. Convex hard instances alone need not belong to this smaller class. [Zhang et al., Assumption 3.1 and Theorems 4.1 and 5.1](https://arxiv.org/pdf/2610.42040v1) obtain the \(n^{5/7}\) accuracy coefficient under individual smoothness and convexity. Their self-bounding step uses those stronger assumptions. Both October 2026 comparisons are to preprints.
* [Kovalev, Mishchenko and Richtárik, Theorems 1 and 2](https://arxiv.org/pdf/1912.01597v1) analyze local stochastic Newton and cubic Newton under individual Hessian regularity. Their recurrences are algorithmic upper bounds. A full Newton step here costs \(n\), since the mean-square condition implies an \(H\)-Lipschitz average Hessian. With distance \(s\) to the minimizer, Taylor's formula and inverse curvature give next distance at most \(Hs^2/(2\mu)\). This supplies the usual \(n\log\log(1/\varepsilon)\) high-precision dependence for fixed parameters once in the Newton region. It does not explain the larger scale \(B\).

The new claim is the **dimension-independent local cost with transition radius \(\mu\sqrt n/H\)** under arbitrary component selection and unrestricted randomization. In a balanced direct sum of \(n\) independent blocks the component curvature must be at least \(n\mu\), each block has radius \(R/\sqrt n\), and its Hessian Lipschitz constant is at most \(H\sqrt n\). The normalized starting radius is then \(HR/(n\mu)\), losing \(\sqrt n\). Coloring a cubic chain by component can instead produce the desired curvature scale, but a dense query can expose its tiny nonzero tail through exact Hessians. Hiding chain directions also requires room for distinct directions. The binary construction needs neither orthogonality nor an accuracy-dependent hiding dimension.

For example, fix \(a>1\), let \(n\) grow, take \(R=B/\log n\) and \(\varepsilon=\mu R^2 n^{-a}\). Here \(K<1\) and \(L=\Theta(\log\log n)\). The independent-block local calculation gives only order \(n\) since its logarithmic denominator is order \(\log n\). The theorem gives \(\Omega(n\log\log n)\) for every dimension. There is no claim of a sharp global dimension tradeoff or matching complexity throughout the full parameter range.

Two global upper comparisons quantify what is left open. Put \(X=HR^3/\varepsilon\). The [fixed-cap conversion of Corollary 1](ConvexFiniteSumMeanSquareHessianLowerBound.md#relation-to-prior-bounds) gives \(O(n\log^2(2n)+n^{6/7}X^{2/7})\) here too. It starts with a cubic fallback, then runs independent capped trials from zero at geometrically decreasing tolerances. A timeout keeps the previous output. This matches the order of the lower bound when \(\varepsilon\ge\mu R^2\), \(D\ge K\) and \(K\ge\log^2(2n)\). At \(\varepsilon\ll\mu R^2\) that conversion still pays a power of inverse accuracy.

Alternatively, a full scan simulates one exact second-order query. Restart the deterministic convex guarantee of [Dorn, Theorem 1.1, unrestricted curvature](https://arxiv.org/pdf/2612.25554v1) at distance bounds \(s=R,R/2,\ldots\) targeting gap \(\mu s^2/8\) each time. Strong convexity halves the distance bound. Until \(s\le\mu/(2H)\) this costs \(O(n[1+(HR/\mu)^{2/7}])\) by geometric summation. Newton refinement then adds \(O(n[1+\log(1+\log(1+\mu^3/(H^2\varepsilon)))])\) using the step and gap bounds below. For \(R\ge B,\ \varepsilon\le\mu R^2,\ D\ge K\), the global power term in this comparison is larger than \(nK\) by order \(n^{1/7}\). Neither comparison proves an optimal rate in every regime.

## Why this regime is sharp

The following comparison is a mathematical upper-bound calculation for the preceding regime. The Lean result is the lower bound alone. This calculation keeps the fixed cap and expected gap, including the cost of handling unlikely failures.

Given an anchor \(c\) within \(s\) of \(x_*\), spend \(n\) calls to store all jets there. Write \(A=\nabla^2 F(c)\), \(P=Hs\). On the closed ball of radius \(s\) about \(c\), curvature lies between \(A-PI\) and \(A+PI\), and is at least \(\alpha A+(\mu/2)I\) by convex combination, for \(\alpha=\mu/[2(P+\mu)]\). At \(x_t\) use an independent uniform index \(i\) to form
\[
 g_t=\nabla F(c)+A(x_t-c)+\nabla f_i(x_t)-\nabla f_i(c)-\nabla^2f_i(c)(x_t-c).
\]
This is unbiased and its variance is at most \(P^2s^2\) by integrating the Hessian differences and applying the mean-square assumption. Start at \(x_0=c\). Set \(w_t=t+16(1+P/\mu)\), \(\lambda_t=\mu w_t/8\), and minimize the model
\(\langle g_t,x-x_t\rangle+\|x-x_t\|_{A+\lambda_t I}^2/2\)
over the ball to obtain \(x_{t+1}\). This uses only the stored jets, one new query and free computation. Here \(\|v\|_M^2=v^\top Mv\).

For \(e_t=x_t-x_*\) and \(\Delta_t=F(x_t)-F(x_*)\), model optimality and the two curvature bounds give
\[
 \mathbb E_t\left[\Delta_{t+1}+\tfrac12\|e_{t+1}\|^2_{A+\lambda_t I}\right]
 \le \tfrac12\|e_t\|^2_{(1-\alpha)A+(\lambda_t-\mu/2)I}
       +\frac{P^2s^2}{2(\lambda_t-P)} .
\]
Indeed the noise paired with \(e_t\) has zero conditional mean, and Young's inequality absorbs its pairing with \(x_{t+1}-x_t\) into the leftover step penalty \((\lambda_t-P)/2\). At \(t=0\) use the lower bound \(A-PI\) instead, giving initial energy at most \((\lambda_0+P)s^2/2\). Multiply by \(w_t\) and sum. For \(t\ge1\), \(w_t(1-\alpha)\le w_{t-1}\) and \(w_t(\lambda_t-\mu/2)\le w_{t-1}\lambda_{t-1}\). Also \(w_t/(\lambda_t-P)\le16/\mu\). Thus for the weighted average of the next \(m\) points,
\[
 \mathbb E\|\bar x-x_*\|^2
 \le C s^2\left[\frac{(1+P/\mu)^2}{m^2}+\frac{P^2}{\mu^2m}\right]
\]
by convexity and strong convexity, for a numerical \(C\).

Use \(J=\lceil C_a\log n\rceil\) independent replicas of \(m=\lfloor n/J\rfloor\) steps sharing the anchor scan. While \(s\ge\mu/(2H)\) this bounds the mean squared error by \(C'Js^4/B^2\). With probability at least \(7/8\) each replica lies within \(\sqrt{8C'J}s^2/B\). Except with probability at most \(n^{-a-3}\) a strict majority do, by Hoeffding's inequality for sufficiently large \(C_a\). Select the replica with smallest radius containing a strict majority of replicas. Its distance is at most three times the stated radius by intersection with the good majority. This choice costs no calls.

The deterministic radius update \(s'=C''\sqrt J s^2/B\) squares \(C''\sqrt J s/B\), initially \(O(1/\sqrt{\log n})\). It reaches \(\mu/(2H)\) in \(O_a(\log\log n)\) stages. Then \(O_a(\log\log n)\) full Newton steps suffice for gap at most \(\varepsilon/2\), since the gradient after a step is at most \(H\|\mathrm{step}\|^2/2\), \(\|\mathrm{step}\|\le2s\), and the gap is at most the squared gradient norm divided by \(2\mu\). Use the predetermined stage counts even on failure. Finally compare the returned value against a cubic fallback computed from the first scan, spending two full scans. Minimizing the initial quadratic Taylor model plus \(H\|x\|^3/6\) gives fallback gap at most \(HR^3/3\) by Taylor comparison at \(x_*\). This is at most \(\sqrt n\,\mu R^2\), so a union bound makes the contribution of failures at most \(\varepsilon/2\) for large \(n\). The output has finite support. This gives \(O_a(n\log\log n)\) calls in the displayed regime.
