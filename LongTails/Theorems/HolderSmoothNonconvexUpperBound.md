This result is the gradient-descent upper bound for nonconvex functions whose gradient is Hölder continuous, \(\|\nabla f(x)-\nabla f(y)\|\le H\|x-y\|^{\nu}\) with \(0<\nu\le1\). The [main theorem](HolderSmoothNonconvexUpperBound.lean) proves that gradient descent with one fixed step size returns a point with \(\|\nabla f(\hat x)\|\le\varepsilon\) after at most

\[
\left\lfloor\frac{2\,\Delta\,(2H)^{1/\nu}}{\varepsilon^{(1+\nu)/\nu}}\right\rfloor+1
\]

exact value-and-gradient queries. The rate is classical; the theorem is included because it is the upper half of a pair. The companion [lower bound](HolderSmoothNonconvexLowerBound.md) is the new result: it shows that in high dimension every randomized first-order method needs \(\Omega\big(c^{1/\nu}\Delta H^{1/\nu}\varepsilon^{-(1+\nu)/\nu}/\log^{2(1+\nu)/\nu}\big)\) queries, so the exponent \((1+\nu)/\nu\) cannot be improved for any \(\nu\in(0,1]\).

## Setup

The setup is [HolderSmoothNonconvex](../Setups/HolderSmoothNonconvex.lean). The parameters are the dimension \(d\), the Hölder constant \(H>0\), the exponent \(\nu\in(0,1]\), the gap \(\Delta\ge0\), the accuracy \(\varepsilon>0\) and the starting point \(x^0\). An instance is a function \(f:\mathbb R^d\to\mathbb R\) such that

- \(f\) has a gradient at every point;
- \(\|\nabla f(x)-\nabla f(y)\|\le H\|x-y\|^{\nu}\) for all \(x,y\);
- \(f(x^0)-f(x)\le\Delta\) for all \(x\);
- the oracle answers a query \(x\) with the exact pair \((f(x),\nabla f(x))\).

Success means \(\mathbb E\|\nabla f(\hat x)\|\le\varepsilon\); the algorithm here is deterministic, so this is \(\|\nabla f(\hat x)\|\le\varepsilon\). All parameters are public and `allowedAlgorithm` is not used. No dimension restriction is needed. This is the standard class of functions with Hölder continuous gradient, with no added assumption; see the lower-bound note for examples and for the role of the class.

## Algorithm

The algorithm is [HolderGd](../Algorithms/HolderGd.lean). With the fixed step

\[
\eta=\Big(\frac{\varepsilon^{1-\nu}}{2H}\Big)^{1/\nu}
\]

it queries the current point and moves \(x^{+}=x-\eta\nabla f(x)\) if \(\|\nabla f(x)\|>\varepsilon\); once it sees a gradient of norm at most \(\varepsilon\) it stays at that point. The output is the last iterate. The step uses \(H\), \(\nu\) and \(\varepsilon\) and does not use \(\Delta\) or the function values.

## Guarantee and proof

The Hölder condition gives \(f(y)\le f(x)+\langle\nabla f(x),y-x\rangle+H\|y-x\|^{1+\nu}\) (lemma `holder_upper` in [HolderGd](../Proofs/HolderGd.lean), proved along the segment by the mean value theorem; the sharper constant \(H/(1+\nu)\) is not needed). For a step with \(\|\nabla f(x)\|=g>\varepsilon\) this yields

\[
f(x^{+})\le f(x)-\eta g^{2}+H\eta^{1+\nu}g^{1+\nu}=f(x)-\eta g^{2}\big(1-H\eta^{\nu}g^{\nu-1}\big).
\]

The step \(\eta\) is chosen so that \(H\eta^{\nu}\varepsilon^{\nu-1}=\tfrac12\); since \(g^{\nu-1}\le\varepsilon^{\nu-1}\), each moving step decreases \(f\) by at least \(\tfrac12\eta g^{2}\ge\tfrac12\eta\varepsilon^{2}\) (lemma `descent`). The total decrease is at most \(\Delta\), so more than \(2\Delta/(\eta\varepsilon^{2})\) moving steps are impossible (lemma `iterate_accuracy`), and \(2\Delta/(\eta\varepsilon^{2})=2\Delta(2H)^{1/\nu}\varepsilon^{-(1+\nu)/\nu}\) (lemma `budget_form`). The theorem connects this count to the actual `execute` run: every iteration makes exactly one oracle call.

## What is known

The bound \(O(\Delta H^{1/\nu}\varepsilon^{-(1+\nu)/\nu})\) for gradient-type methods under Hölder continuous gradients is known: Yashtini, *On the global convergence rate of the gradient descent method for functions with Hölder continuous gradients* (Optim. Lett. 10, 2016), and Cartis, Gould, Toint, *Worst-case evaluation complexity of regularization methods for smooth unconstrained optimization using Hölder continuous gradients* (Optim. Methods Softw. 32, 2017). At \(\nu=1\) it is the textbook \(O(L\Delta/\varepsilon^{2})\) bound. No novelty is claimed for this theorem beyond its formal statement in the repository's template with an explicit constant.

Compared with those works the variant here is the simplest one: a fixed step tuned to the target accuracy \(\varepsilon\), which requires knowing \(H\) and \(\nu\). Adaptive and universal variants that do not need \(H\) or \(\nu\) exist in the literature and are not formalized here.

## Tightness

Together with the lower bound the complexity of the class in high dimension is \(\widetilde\Theta_\nu(\Delta H^{1/\nu}\varepsilon^{-(1+\nu)/\nu})\): the two budgets differ by the factor \(2^{1+73/\nu}\big(1+\log(1+X)\big)^{2(1+\nu)/\nu}\) with \(X=\Delta H^{1/\nu}\varepsilon^{-(1+\nu)/\nu}\). The upper bound holds in every dimension and for all valid parameters; the lower bound requires \(d\ge2^{70}(T+1)^{8}\) for its budget \(T\) and \(T\ge1\). In fixed dimension the upper bound is not claimed to be optimal.

## Files

- Setup: [HolderSmoothNonconvex](../Setups/HolderSmoothNonconvex.lean).
- Algorithm: [HolderGd](../Algorithms/HolderGd.lean).
- Proofs: [HolderGd](../Proofs/HolderGd.lean).
- Theorem: [HolderSmoothNonconvexUpperBound](HolderSmoothNonconvexUpperBound.lean).
