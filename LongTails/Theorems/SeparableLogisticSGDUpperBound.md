# Constant-step SGD on separable logistic regression: last-iterate upper bound

Lean theorem: [`SeparableLogisticSGDUpperBound.lean`](SeparableLogisticSGDUpperBound.lean) (`result : Convergence spec budget`).
Setup: [`../Setups/SeparableLogisticLossSGD.lean`](../Setups/SeparableLogisticLossSGD.lean).
Algorithm: [`../Algorithms/SeparableLogisticSGD.lean`](../Algorithms/SeparableLogisticSGD.lean).
Supporting proofs: [`SeparableLogisticSGDLastIterate`](../Proofs/SeparableLogisticSGDLastIterate.lean) (one-step inequality, last-iterate recursion), [`SeparableLogisticSGDExpectation`](../Proofs/SeparableLogisticSGDExpectation.lean) (conditioning on the index prefix), [`SeparableLogisticSGDSampling`](../Proofs/SeparableLogisticSGDSampling.lean), [`SeparableLogisticSGDExecution`](../Proofs/SeparableLogisticSGDExecution.lean), [`SeparableLogisticSGDUpperAssembly`](../Proofs/SeparableLogisticSGDUpperAssembly.lean).
Paired lower bound: [`SeparableLogisticSGDLowerBound.lean`](SeparableLogisticSGDLowerBound.lean) and [its note](SeparableLogisticSGDLowerBound.md).

## Setup

Data: $n$ points in $\mathbb R^d$ with signed examples $z_i$, exact radius $R$ and exact margin $\gamma>0$; $\kappa=(R/\gamma)^2$. Objective: the empirical logistic loss $F=\frac1n\sum_i f_i$, $f_i(w)=\log(1+e^{-\langle w,z_i\rangle})$. Each oracle call returns $\nabla f_{i_t}(w)$ for an i.i.d. uniform index $i_t$. The only admissible algorithms are zero-start SGD recursions $w_{t+1}=w_t-\eta\nabla f_{i_t}(w_t)$ with one constant step $\eta>0$ and the last iterate as output. Success means $F(w_T)$ is integrable and $\mathbb E\,F(w_T)\le\varepsilon$. The setup is shared with the lower bound; see [its note](SeparableLogisticSGDLowerBound.md) for the relation to PR #323 and the validity conditions ($n\ge5$, $d\ge3$, $\kappa\ge64$, $0<\varepsilon\le1/16$, $\gamma\le R$). The upper-bound proof itself uses none of the restrictions on $n$ and $d$.

## Algorithm and result

With $\rho=\log(8/\varepsilon)$ and $B=32\kappa\rho^2/\varepsilon$, run

$$T=\bigl\lceil B\,(1+\log B)\bigr\rceil\quad\text{steps with}\quad \eta=\frac{1}{R^2(1+\log T)}$$

and return $w_T$. The step depends on $(R,\gamma,\varepsilon)$ only and is fixed before any data are seen. Then $\mathbb E\,F(w_T)\le\varepsilon$ for every dataset with margin $\gamma$ and radius $R$. The number of single-example gradient calls is

$$T=O\Bigl(\frac{\kappa}{\varepsilon}\,\log^2\frac1\varepsilon\,\log\frac{\kappa}{\varepsilon}\Bigr).$$

## Proof

1. **One step.** Since $\sigma(-m)^2\le\log(1+e^{-m})$, the example gradient satisfies $\|\nabla f_i(w)\|^2\le R^2f_i(w)$. With convexity this gives, for every $v$,
   $$\|w^+-v\|^2\le\|w-v\|^2-2\eta\bigl(f_i(w)-f_i(v)\bigr)+\eta^2R^2f_i(w).$$
2. **Expectation with a past-measurable comparator.** If $v$ is a function of $i_0,\dots,i_{S-1}$ and $t\ge S$, averaging over the fresh index $i_t$ gives, with $a_t=\mathbb E\,F(w_t)$,
   $$\mathbb E\|w_{t+1}-v\|^2\le\mathbb E\|w_t-v\|^2-(2\eta-\eta^2R^2)\,a_t+2\eta\,\mathbb E\,F(v).$$
   The Lean proof derives this from independence of the index stream (`avg_step`, `expected_step`), without assuming a product probability space.
3. **Two telescopes.** With $v=u$ fixed: $(2\eta-\eta^2R^2)\sum_{t\le T}a_t\le\|u\|^2+2\eta(T+1)F(u)$. With $v=w_S$: $(1-\eta R^2/2)\sum_{t=S}^{T}a_t\le(T-S+1)\,a_S$. The second inequality has no additive noise term, because the gradient noise is controlled by the loss itself.
4. **Last iterate.** The suffix inequalities feed the Shamir–Zhang recursion in multiplicative form ([`last_le_average`](../Proofs/SeparableLogisticSGDLastIterate.lean)): with $c=\eta R^2/2$ and $H_T=\sum_{k\le T}1/k\le1+\log T$,
   $$a_T\le e^{cH_T}\cdot\frac1{T+1}\sum_{t\le T}a_t .$$
   The choice $\eta R^2=1/(1+\log T)$ makes $e^{cH_T}\le e^{1/2}\le2$.
5. **Comparator.** Take $u=(2\rho/\gamma)u_0$ with $u_0$ a unit vector of margin at least $\gamma/2$, so $\|u\|^2=4\rho^2/\gamma^2$ and $F(u)\le e^{-\rho}=\varepsilon/8$. Then $a_T\le2\bigl(\|u\|^2/(\eta(T+1))+2F(u)\bigr)\le\varepsilon$ once $T\ge16\kappa\rho^2(1+\log T)/\varepsilon$, which the stated $T$ satisfies.

## Relation to the lower bound

The [paired lower bound](SeparableLogisticSGDLowerBound.md) states that every constant step needs at least $\kappa\min\bigl(n,1/(\varepsilon\log\kappa)\bigr)/400$ calls.

* For $n\ge1/(\varepsilon\log\kappa)$ the two bounds differ by the factor $O\bigl(\log\kappa\,\log^2(1/\varepsilon)\,\log(\kappa/\varepsilon)\bigr)$: the complexity of constant-step SGD is $\widetilde\Theta(\kappa/\varepsilon)$, and it is attained by a small step.
* For $n<1/(\varepsilon\log\kappa)$ the bounds are $\kappa n/400$ and $\widetilde O(\kappa/\varepsilon)$; the gap $1/(n\varepsilon)$ is open. Closing it would need an expectation-level analysis of large steps $\eta\gtrsim1/(n\varepsilon)$, which we do not have.

Neither bound depends on $d$ (the lower bound needs $d\ge3$).

## What is known

The rate is the expected one and the proof combines known ingredients; the theorem is the upper half of the pair and is not claimed as a new technique.

* Average-iterate and path-average bounds of order $\widetilde O(\kappa/\varepsilon)$ for SGD on separable logistic regression: Wu, Bartlett, Telgarsky and Yu, COLT 2024 ([arXiv 2402.15926](https://arxiv.org/abs/2402.15926), Theorem 4); Schliserman and Koren, NeurIPS 2023 ([arXiv 2303.01135](https://arxiv.org/abs/2303.01135), Appendix A); Shamir, JMLR 2021 ([arXiv 2007.00028](https://arxiv.org/abs/2007.00028)); Ji and Telgarsky ([arXiv 1803.07300](https://arxiv.org/abs/1803.07300)).
* Last-iterate technique: Shamir and Zhang, ICML 2013 ([arXiv 1212.1824](https://arxiv.org/abs/1212.1824)). Last-iterate SGD for smooth convex interpolation problems with a minimizer: Attia, Schliserman, Sherman and Koren, NeurIPS 2025 ([arXiv 2507.11274](https://arxiv.org/abs/2507.11274)). The separable logistic loss has no minimizer, so the comparator $u$ above replaces it; we did not verify whether their theorem can be applied with a non-minimizing comparator, and we do not claim an improvement over it.
* Large-step SGD: the high-probability results of Emmanouilidis et al. ([arXiv 2606.30930](https://arxiv.org/abs/2606.30930), [arXiv 2611.32762](https://arxiv.org/abs/2611.32762)) are not expectation bounds and are not comparable.

What the formal statement adds is an explicit constant step, fixed in advance from $(R,\gamma,\varepsilon)$, with an expected last-iterate guarantee for the empirical loss under the exact oracle and algorithm family for which the lower bound is proved.

## Limitations

* The bound is $\widetilde O(\kappa/\varepsilon)$ for all $n$; it does not exploit small $n$.
* Three logarithmic factors: two from the comparator norm $\rho^2$ and one from the last-iterate step size.
* The margin-$\gamma/2$ separator and the constant $32$ are not optimized.
