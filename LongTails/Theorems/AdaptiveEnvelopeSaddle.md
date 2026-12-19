# The cost of finding a second-order stationary point without a scale estimate

[Upper theorem](AdaptiveEnvelopeSaddle.lean) · [Lower theorem](AdaptiveEnvelopeSaddleLowerBound.lean) · [Shared setup](../Setups/EnvelopeSaddle.lean) · [Algorithm](../Algorithms/AdaptiveSaddle.lean)

How many extra oracle calls are needed when **both** the initial gap and the law controlling Hessian variation are unknown? For a gap range spanning a factor \(R\), the worst-case cost of adaptation is additive and double logarithmic in \(R\). The same algorithm works without knowing the range. The [lower bound](AdaptiveEnvelopeSaddleLowerBound.md) shows why an estimate in terms of just the tuned polynomial complexity cannot hold, even with randomization, exact function values and full Hessians.

## Measuring uncertainty

One call anywhere in \(\mathbb R^d\) returns \((f,\nabla f,\nabla^2 f)\). The only public inputs are dimension \(d\) and two independent positive tolerances \(\varepsilon,\delta\). Return one point \(X\) satisfying
\[
 \|\nabla f(X)\|\le\varepsilon,\qquad \nabla^2 f(X)\succeq-\delta I.
\]
The joint event must be measurable with probability at least \(1-\eta\), for \(0<\eta\le1/2\), under the product of algorithm and oracle seed laws. Our algorithm succeeds for every seed. The model allows unrestricted queries, randomization and output selection.

Consider all \(C^3\) functions with witnesses \(\Delta,c>0\) such that for every \(x\)
\[
 f(0)-f(x)\le\Delta,\qquad
 \|D^3f(x)\|_{\rm op}\le L(\|\nabla f(x)\|),\qquad L(s)=c\,\ell(s).
\]
Here the norm is the induced operator norm of the derivative of the Hessian. The shape \(\ell\) is nonnegative and nondecreasing on \([0,\infty)\), positive off zero there, with \(\ell(s)/s\) nonincreasing for \(s>0\). It can include a constant, a pure relative law or any nonnegative concave envelope positive for positive arguments. This excludes superlinear growth. No bound on the Hessian or initial gradient is imposed.

For each witness define
\[
 D=\varepsilon^2/\delta,\qquad
 u L(u)=\delta^2,\quad u>0,\qquad
 t=\min\{\varepsilon,u\},\qquad
 T=\Delta\sqrt{L(t)/t^3}.
\]
The [scale proof](../Proofs/EnvelopeScale.lean) shows that \(sL(s)\) is \(2L(b)\)-Lipschitz on \([0,b]\) and strictly increases from zero to infinity. Thus the implicit inverse exists and is unique, even without assuming continuity at zero. The fallback in the Lean definition is unreachable.

The common class is indexed by two integers \(B\ge2^{34}, K\ge0\). It contains every such function admitting witnesses with
\[
 D2^{-K}\le\Delta\le D2^K,\qquad T\le B.
\]
These are bounds on problem data. Membership requires no algorithmic behavior. The gap bound can be slack. In particular there is no lower bound on the actual suboptimality. This way of holding the tuned complexity bounded lets us vary the uncertainty independently. For instance multiplying the gap by \(a\) and dividing a uniform Hessian Lipschitz constant by \(a^2\) leaves the gradient contribution unchanged. Taking separate worst-case gap and smoothness bounds would lose this information. The reference \(D\) has objective units and is where the trial's two tolerances balance. Neither witness, the shape, the class indices nor the risk are supplied to the method.

## Matched budgets

Write \(J=\lceil\log_2(K+1)\rceil\). For \(d\ge1\) with **either** \(d\ge4B^4\) **or** \(B\le J\), the two Lean theorems give
\[
 1+\left\lfloor\max\{B/2^{330},J/16\}\right\rfloor
 \ \le\ \text{minimax calls}\ \le\ 3(2^{15}B+3J).
\]
The match is up to universal constants. The numerical constants are large. The dimension condition comes from hiding directions for the polynomial lower bound. The scale lower bound works in every positive dimension. The cutoff on \(B\) pays for a fixed smooth family in that argument. The [upper execution proof](../Proofs/EnvelopeExecution.lean) uses only \(B\ge1\) and works in all dimensions. Applying it with the smallest allowable integer bounds for any witness gives an individual call estimate of order
\[
 1+T+\log(1+|\log(\Delta/D)|).
\]
The public budgets compare whole classes. An individual function need not be hard. The additive term is visible for \(J\gg B\), which requires a very wide range \(R=2^{2K}\). For \(J=O(B)\), adaptation costs at most a constant factor over the polynomial rate.

For \(L(s)=L_0+L_1s\), \(L_0,L_1\ge0\) and \(L_0+L_1>0\), the benchmark is
\[
 T=\Theta\!\left(\Delta\left(
 \frac{\sqrt{L_0}}{\varepsilon^{3/2}}+\frac{\sqrt{L_1}}{\varepsilon}
 +\frac{L_0^2}{\delta^3}+\frac{L_1}{\delta}\right)\right).
\]
Indeed \(\sqrt{L(s)/s^3}\) decreases, and its value at \(u\) is \(\delta/u^2\), with \(1/u=(L_0+\sqrt{L_0^2+4L_1\delta^2})/(2\delta^2)\). For \(L(s)=Cs^\alpha\), \(C>0,\ 0\le\alpha\le1\), the two scales give
\[
 T=\Delta\max\left\{\frac{\sqrt C}{\varepsilon^{(3-\alpha)/2}},
 \frac{C^{2/(1+\alpha)}}{\delta^{(3-\alpha)/(1+\alpha)}}\right\}.
\]

## A trial with two possible certificates

At a point \(x\) and candidate decrease scale \(h>0\), put
\[
 s=\min\{\varepsilon,\sqrt{\delta h}\},\qquad M=s^3/h^2.
\]

1. Query \(x\). Run the [stopped quadratic-model flow](PointwiseHessianModelFlow.md) on its reply with tolerance \(s\) and surrogate coefficients \(M,M/s\), producing \(y\). If the gradient at \(x\) already has norm at most \(s\), take \(y=x\).
2. Query \(y\). Store it permanently if it passes both requested tests. Otherwise take \(z=y\) if \(\|\nabla f(y)\|>s\). In the remaining case choose a unit Hessian eigenvector \(v\) of eigenvalue \(-\kappa<-\delta\), orient it with \(\langle\nabla f(y),v\rangle\le0\), and set \(z=y+hv/(32s)\).
3. Query \(z\) and test \(f(z)+h/4096\le f(x)\). All calls count, including repetitions and the padding queries at zero after certification.

The key threshold is \(h_*=\sqrt{t^3/L(t)}\). Whenever \(0<h\le h_*\), the definition of \(s\) gives \(s\le t\) and \(M\ge L(t)\). Monotonicity below \(s\) and the ratio bound above \(s\) give \(L(r)\le M+(M/s)r\) for every gradient norm \(r\). The [flow estimate](../Proofs/EnvelopeDescent.lean) then guarantees nonincrease and either a gradient at most \(s\) or the required drop. Only the current trial needs this surrogate to be correct.

The [escape estimate](../Proofs/EnvelopeEscape.lean) must allow arbitrarily large \(\kappa\). Write \(r=h/(32s)\), \(G=\|\nabla f(z)\|\) and \(A=M+(M/s)(s+G)\). The [local Taylor bounds](../Proofs/GradientDependentLocal.lean) give
\[
 G\le s+r\kappa+2Ar^2,\qquad f(z)-f(y)\le-\kappa r^2/2+2Ar^3 .
\]
The eigenvector makes the linearized gradient term exactly \(r\kappa\) in norm. Since \(Mr^2/s=1/1024\) and \(s^2\le\delta h<\kappa h\), eliminating \(G\) pays for the remainder and leaves \(h/4096\) decrease. A fixed Taylor remainder based solely on the incoming gradient would be unjustified.

The [scale search](../Proofs/EnvelopeSearch.lean) uses only the yes/no outcome when the trial has not certified a point. **At the origin**, acceptance implies \(h\le4096\Delta\) by the gap bound. **At any point**, rejection implies \(h>h_*=\Delta/T\ge\Delta/B\) by the trial guarantee. Both implications survive even if acceptance alternates many times between these thresholds.

Starting with \(k=0\), test \(D2^{2^k}\) at the origin. After rejection also test \(D2^{-2^k}\) there. Advance \(k\) until the upper test rejects and the lower test accepts. Bisect the integer exponents, retaining an accepted lower endpoint and a rejected upper endpoint, until adjacent. Search trials discard the proposed moves. Since \(2^{J+B+13}\ge K+B+13\), at most \(3(J+B+13)+3\) trials suffice, including bisection. The accepted scale now lies in \((\Delta/(2B),4096\Delta]\).

Start work at zero with this scale. After acceptance move to \(z\) and keep \(h\). After rejection stay put and halve \(h\). The lower floor \(\Delta/(2B)\) persists. The positive potential
\[
 f(x)-f(0)+\Delta+h/4096
\]
starts at most \(2\Delta\) and drops by at least \(\Delta/(8192B)\) per uncertified work trial. This pays for every failed validation. The formal proof combines the search count and work potential and proves certification for the actual fixed-budget execution. The method can recognize success without knowing the budget. This is an exact-real oracle result. Matrix exponentiation, integration, first-zero selection and spectral computations have no arithmetic or precision guarantees here.

## Consequence for independent uncertainty ranges

Here is a mathematical consequence of the supporting estimates. The two public Lean results state the call budgets above. The following ratio calculation is given in prose.

Fix \(\ell,\varepsilon,\delta,\eta\) and integers \(K,H\ge0\). Center smoothness at \(c_0=\delta^2/(\varepsilon\ell(\varepsilon))\). Allow the gap and smoothness bounds to vary independently over
\[
 \Delta\in[D,D2^K],\qquad c\in[c_0 2^{-2H},c_0 2^H].
\]
Take \(d\ge4\cdot 2^{4(K+2H)}\). For each fixed pair let the cost of a policy be the least horizon from which it succeeds at every budget on every function obeying those bounds, or infinity if none exists. Divide by the minimum such cost of a policy tuned for that pair. A tuned policy can always freeze its output at a chosen horizon. The minimum, over single policies, of the worst ratio on this rectangle is
\[
 \Theta\big(1+\log(1+\min\{K,H\})\big).
\]
This is double logarithmic in the smaller uncertainty factor. It concerns these specific ranges at the given tolerances.

To check the denominator, \(t\ge\varepsilon 2^{-H}\) since at this argument \(sL(s)\le\delta^2\). Hence \(T\le\Delta\delta/t^2\le2^{K+2H}\). Also \(\varepsilon/t\le\max(1,\sqrt T)\) since either \(t=\varepsilon\) or \(T=\Delta\delta/t^2\). Thus \(T^2(T+\varepsilon/t)^2\le d\). The [fixed-witness hardness lemma](../Proofs/SaddleHardness.lean) applies separately at each pair, even for \(T<1\). A tuned policy can repeat the trial at \(h=h_*\), moving on each validated decrease. There are at most \(4096T\) uncertified trials. The denominator is therefore \(\Theta(1+T)\).

For the numerator, evaluating the rate at \(\varepsilon\) gives \(T\ge(\Delta/D)2^{-H}\). Thus
\[
 \log_2(\Delta/D)\le\min(K,H)+\log_2\max(1,T).
\]
Use the individual upper estimate and absorb the iterated logarithm of \(T\) into \(1+T\). Certification is permanent. Conversely let \(m=\min(K,H)\ge128\). The [hidden-distance family](AdaptiveEnvelopeSaddleLowerBound.md) for \(i<\lfloor m/4\rfloor\) has \(\Delta_i/D=2^{36+2i}\), \(c_i/c_0=2^{-4-4i}\) and \(T_i=2^{34}\). Every pair lies in the rectangle. The same decision-tree count forces failure on at least one of these classes at budget \(\lfloor\lceil\log_2(m+1)\rceil/16\rfloor\), while each tuned denominator is bounded by a universal constant. For \(m<128\) the trivial ratio lower bound one suffices. Even knowledge of the rectangle would not avoid this cost.

## Comparison with prior guarantees

[Fang, Marumo and Takeda, v1](https://arxiv.org/abs/2607.10741v1), Assumption 1, Corollary 1 and Eq. (41), analyze parameter-free cubic regularization with the same joint queries and independent accuracy tests for affine growth with \(L_0>0\). They obtain the four polynomial terms above plus initialization costs of order
\[
 k_0+\left[\log\frac{L_0+L_1^{3/2}\Delta_f}{\sigma_{\rm init}}\right]_+,\qquad
 k_0=\max\left\{1,\left\lceil\log_2
 \frac{\max\{\sigma_{\rm init},4L_1\|\nabla f(0)\|\}}{L_0+L_1^{3/2}\Delta_f}
 \right\rceil\right\},
\]
where \(\Delta_f\) is their actual gap. They need no gap input and allow inexact subproblem solutions. At fixed \(T,K\) the displayed estimate can still diverge with the initial gradient. The new guarantee removes that dependence and quantifies how much initialization cost is unavoidable for arbitrary methods. This comparison concerns proved estimates. It gives no lower bound specific to their implementation.

A direct substitution already gives the polynomial part. For every \(r\ge0\), \(L(r)\le L(t)(1+r/t)\). Applying Corollary 1 with these two coefficients bounds each polynomial term by \(T\), since \(t\le\varepsilon\) and \(tL(t)\le\delta^2\). The logarithms survive. [Concurrent repository PR #342](https://github.com/k3nfalt/longtails/pull/342), [setup at the reviewed revision](https://github.com/k3nfalt/longtails/blob/c9ca286b1a7e216d685cd88a279febd3549c2b7b/LongTails/Setups/PointwiseSaddle.lean), obtains the tuned affine order with public gap and coefficients. Its criterion uses two expected errors and its deterministic upper construction gives pointwise control. We give it credit for the affine polynomial rate and account for its lower construction in the [companion note](AdaptiveEnvelopeSaddleLowerBound.md).

Even a grid reduction using a known cap \(B\) can try \(O(K+1)\) possible dyadic gaps. For the first guess \(D'\in[\Delta,2\Delta]\), taking \(h=D'/(2B)\) guarantees \(h\le h_*\). Repeating the trial at that scale gives certification in \(O(B)\) calls, including checks, hence \(O((K+1)B)\) for a full scan. Halving from the top of the band instead gives \(O(K+B)\) by the same work argument once \(h\le4096\Delta\). The additive \(O(J)\) search needs a valid test of the scale in a **single** trial. Binary search on the success of entire runs would pay for each run and a failure alone would not say which direction to search.

Double-exponential bracketing and log-scale bisection have precedents, including [Carmon et al., Algorithm 2 and Theorem 2](https://arxiv.org/abs/2205.15371v2) for a convex Monteiro–Svaiter oracle counting linear solves. Here the trial simultaneously handles unknown gradient-dependent variation, unbounded curvature and two independent stationarity tests. The two implications above and the subsequent work potential make the cost additive. The lower theorem shows the resulting order is necessary even if computation between calls is free.

[Hamad and Hinder, NeurIPS 2022](https://proceedings.neurips.cc/paper_files/paper/2022/hash/2c19666cbb2c14d45d39e2dcf6ab0b99-Abstract-Conference.html), [Theorem 1 and discussion](https://arxiv.org/abs/2408.01874v1), prove first-order stationarity under uniform Hessian Lipschitzness with an additive logarithm depending on their initial radius. They ask about second-order stationarity. Fang et al. already give an adaptive answer up to initialization terms. [Jiang et al., Definitions 2.1–2.4, Theorems 4.1 and 5.1](https://arxiv.org/abs/2612.08428v1) study first-order stationarity for deterministic trust-region subclasses with known rectangular uncertainty ranges. Their multiplicative penalties concern restricted policies and a different comparison across classes. Our public budgets measure calls on a sublevel set of tuned complexity. The rectangular consequence above uses joint stationarity and unrestricted randomized competitors. Their trust-region penalties need not apply here.

The shape condition is a new choice for the third derivative. It covers all affine laws in the baseline and nonnegative concave growth, including fractional powers, with the stated positivity. It excludes superlinear growth, where the affine control used along the trial can fail. [Li et al., Definition 1](https://arxiv.org/abs/2306.01264v2) use gradient-dependent envelopes for the Hessian. [Cao et al., NeurIPS 2025](https://proceedings.neurips.cc/paper_files/paper/2025/hash/18d3a2f3068d6c669dcae19ceca1bc24-Abstract-Conference.html), [v3, Assumptions 1.1–1.2 and Theorem 3.4](https://arxiv.org/abs/2503.04712v3), control both Hessian and its variation by function values. Their perturbed gradient method gives a high-probability list containing an \((\varepsilon,\sqrt\varepsilon)\) point with first-order access. The oracles and output guarantees differ.

## Examples and limits

Take \(f(x)=\sum_i \phi_i((Ax)_i)\), where \(A\) is dense and invertible, \(\|A\|\le M_A\), \(\sigma_{\min}(A)\ge m_A>0\), and the \(\phi_i\) include both cosine and hyperbolic cosine. The rows can be nonorthogonal. This bounded-below objective has negative curvature at zero and unbounded third derivative. A gap bound is twice the number of cosine terms. Since \(|\phi_i'''|=|\phi_i'|\), the diagonal trilinear form before composition has norm at most \(\|(\phi_i')_i\|_2\), while the gradient after composition has norm at least \(m_A\|(\phi_i')_i\|_2\). Thus pure relative growth holds with \(L_1=M_A^3/m_A\). Appending an independent stiff quadratic \(Q(w-\sqrt{2/Q})^2/2\) leaves that law unchanged, adds one to the gap and gives initial gradient at least \(\sqrt{2Q}\). Along the hyperbolic cosine directions any affine majorant requires a strictly positive relative coefficient bounded away from zero independently of \(Q\). Thus with fixed tolerances, gap and shape, the initialization issue in Eq. (41) cannot in general be removed by switching to a uniform Hessian Lipschitz bound.
