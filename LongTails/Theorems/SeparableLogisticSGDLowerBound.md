# Constant-step SGD on separable logistic regression: a lower bound for every step size

Lean theorem: [`SeparableLogisticSGDLowerBound.lean`](SeparableLogisticSGDLowerBound.lean) (`result : NonConvergence spec budget`).
Setup: [`../Setups/SeparableLogisticLossSGD.lean`](../Setups/SeparableLogisticLossSGD.lean).
Hard instances: [`SeparableLogisticSGDPingPongInstance`](../Proofs/SeparableLogisticSGDPingPongInstance.lean) (large steps) and [`SeparableLogisticSGDSlowDriftInstance`](../Proofs/SeparableLogisticSGDSlowDriftInstance.lean) (small steps).
Supporting proofs: [`SeparableLogisticSGDPingPong`](../Proofs/SeparableLogisticSGDPingPong.lean) (pathwise invariant), [`SeparableLogisticSGDSlowDrift`](../Proofs/SeparableLogisticSGDSlowDrift.lean), [`SeparableLogisticSGDMarkov`](../Proofs/SeparableLogisticSGDMarkov.lean), [`SeparableLogisticSGDSampling`](../Proofs/SeparableLogisticSGDSampling.lean), [`SeparableLogisticSGDExecution`](../Proofs/SeparableLogisticSGDExecution.lean), [`SeparableLogisticSGDLowerAssembly`](../Proofs/SeparableLogisticSGDLowerAssembly.lean).
Paired upper bound: [`SeparableLogisticSGDUpperBound.lean`](SeparableLogisticSGDUpperBound.lean) and [its note](SeparableLogisticSGDUpperBound.md).

## Setup

The data are $n$ labelled points in $\mathbb R^d$ with signed examples $z_i=y_ix_i$, exact radius $\max_i\|x_i\|=R$ and exact margin $\max_{\|u\|=1}\min_i\langle u,z_i\rangle=\gamma>0$. The objective is the empirical logistic loss

$$F(w)=\frac1n\sum_{i=1}^n f_i(w),\qquad f_i(w)=\log\bigl(1+e^{-\langle w,z_i\rangle}\bigr),\qquad \kappa=(R/\gamma)^2 .$$

The setup follows the full-gradient setup `SeparableLogisticLossGD` of PR #323 (same data, radius, margin and loss, with the ambient dimension $d$ now a parameter). Three things change for SGD.

* **Oracle.** One call at $w$ returns $\nabla f_{i_t}(w)$, where the index stream $i_0,i_1,\dots$ is i.i.d. uniform on $[n]$. This is part of `admissible` (the repository `IID` structure with marginal `PMF.uniformOfFintype (Fin n)`), so neither the algorithm nor the lower-bound construction can choose a different sampler.
* **Algorithm.** `allowedAlgorithm` admits exactly the zero-start recursion $w_{t+1}=w_t-\eta\nabla f_{i_t}(w_t)$ with one constant $\eta>0$ and the last iterate as output. The step may depend on the public parameters $(n,d,R,\gamma,\varepsilon)$ only. No averaging, stopping rule, loss evaluation or step schedule is available.
* **Accuracy.** Success means that $F(w_T)$ is integrable and $\mathbb E\,F(w_T)\le\varepsilon$, where $T$ is the number of single-example gradient calls.

Valid parameters: $n\ge5$, $d\ge3$, $\kappa\ge64$, $0<\varepsilon\le1/16$, $0<\gamma\le R$. The first and third conditions are those of PR #323. The hard instance lives in three coordinates, which is why $d\ge3$ is required; for $d=1$ every separable dataset is solved by a single large step, so some restriction on $d$ is necessary.

## Result

For every valid parameter tuple, **every** step $\eta>0$ and every number of calls

$$T<\frac{\kappa}{400}\,\min\Bigl(n,\ \frac{1}{\varepsilon\log\kappa}\Bigr),$$

there is a dataset with exactly these $(n,d,R,\gamma)$ such that $\mathbb E\,F(w_T)>\varepsilon$. The dataset depends on $\eta$ (and on the public parameters) but not on $T$ and not on the sampled indices. The Lean budget is the ceiling of the right-hand side.

Two consequences.

* If $n\ge1/(\varepsilon\log\kappa)$, no constant step, however large, reaches expected loss $\varepsilon$ in fewer than $\kappa/(400\,\varepsilon\log\kappa)$ calls. The small-step upper bound of the [companion theorem](SeparableLogisticSGDUpperBound.md), $O\bigl(\kappa\varepsilon^{-1}\log^2(1/\varepsilon)\log(\kappa/\varepsilon)\bigr)$, is therefore optimal up to logarithmic factors in this regime, and large steps cannot buy more than logarithms.
* If $n<1/(\varepsilon\log\kappa)$, every constant step needs at least $\kappa n/400$ calls, independently of $\varepsilon$.

## Hard instances and proof

Write $\alpha=R^2-2\gamma^2$ and $\beta=2\gamma^2$. The proof splits on whether $\alpha/\beta\le e^{\alpha\eta/4}$.

**Large steps ($\alpha/\beta\le e^{\alpha\eta/4}$): the ping-pong pair.** Let $s=\sqrt{\alpha}$ and

$$a=\sqrt2\gamma\,e_0+s\,e_1,\qquad b=\sqrt2\gamma\,e_0-s\,e_1,\qquad c=\sqrt2\gamma\,e_2 .$$

The dataset has $k$ copies of $a$, $k$ copies of $b$ and $n-2k$ copies of $c$, with $k=\lceil 2\varepsilon n/\log2\rceil$. Then $\|a\|=\|b\|=R$, $\langle a,b\rangle=\beta-\alpha<0$, $c\perp a,b$, and $u^\star=(e_0+e_2)/\sqrt2$ attains margin exactly $\gamma$ (the certificate is $\tfrac14a+\tfrac14b+\tfrac12c=\gamma u^\star$). The neutral point $c$ carries the bulk of the data but never moves $\langle w,a\rangle$ or $\langle w,b\rangle$.

Put $X=\tfrac12\langle w,a+b\rangle$, $Y=\tfrac12\langle w,a-b\rangle$, $m=\alpha\eta/2$ and $\theta=2me^{-m/2}$. A step on $a$ with $p=\eta\,\sigma(-\langle w,a\rangle)$ does $X\mathrel{+}=\beta p$, $Y\mathrel{+}=\alpha p$; a step on $b$ does $X\mathrel{+}=\beta p$, $Y\mathrel{-}=\alpha p$. The pathwise invariant ([`pp_invariant`](../Proofs/SeparableLogisticSGDPingPong.lean)) is: after $j\ge1$ steps on the pair,

$$0\le X\le\beta\eta j,\qquad \bigl||Y|-m\bigr|\le(j-1)\theta,$$

as long as $\beta\eta j\le m/4$ and $j\theta\le m/4$. The first pair step moves $Y$ to exactly $\pm m$ because $\sigma(0)=\tfrac12$. Afterwards one of the two points has margin $X-|Y|\le -m/2$, so a step on it is a full step up to the error $\theta$ and flips the sign of $Y$, while a step on the other point changes $Y$ by at most $\theta$. Hence $|Y|$ stays near $m$ while $X$ grows by at most $\beta\eta$ per pair step, and one of $a,b$ remains misclassified. Under the case assumption both side conditions hold for $j\le c_0:=\alpha/(16\gamma^2)=(\kappa-2)/16$.

While one pair point has nonpositive margin, $F(w)\ge k\log2/n\ge2\varepsilon$. The number of pair steps among $T$ calls has mean $2kT/n$, so by Markov's inequality it is at most $c_0$ with probability more than $\tfrac12$ whenever $2kT/n<c_0/2$, and then $\mathbb E\,F(w_T)>\varepsilon$. Since $k<4\varepsilon n+1$, this covers all $T<\kappa\min(n,1/\varepsilon)/400$.

**Small steps (otherwise).** Here $\eta\alpha<4\log(\alpha/\beta)$, so $\eta\gamma^2<128\log\kappa/(31\kappa)\le1$. The dataset is $z_0=\gamma e_0+\sqrt{R^2-\gamma^2}\,e_1$ and $z_i=\gamma e_0$ otherwise. Every example has $\langle z_i,e_0\rangle=\gamma$, so $x_t=\gamma\langle w_t,e_0\rangle$ obeys $x_{t+1}\le x_t+\eta\gamma^2e^{-x_t}$ on every sample path, which gives $e^{x_T}\le1+e\,\eta\gamma^2T$ and $F(w_T)\ge1/\bigl(4(1+e\,\eta\gamma^2T)\bigr)$ deterministically. This exceeds $\varepsilon$ for $T<\kappa/(400\,\varepsilon\log\kappa)$.

Both instances are valid for all $n\ge5$, $d\ge3$, $\kappa\ge64$, and the bound holds strictly below the budget, including $T=0$.

## What is new and what is known

* **Known upper bounds for small steps.** Wu, Bartlett, Telgarsky and Yu, *Large Stepsize Gradient Descent for Logistic Loss*, COLT 2024 ([arXiv 2402.15926](https://arxiv.org/abs/2402.15926), Theorem 4) bound the average loss along the SGD path for any $\eta$; the best choice $\eta R^2=\Theta(\log t)$ gives $\widetilde O(\kappa/\varepsilon)$. Schliserman and Koren, NeurIPS 2023 ([arXiv 2303.01135](https://arxiv.org/abs/2303.01135), Appendix A) and Shamir, JMLR 2021 ([arXiv 2007.00028](https://arxiv.org/abs/2007.00028)) give the same order for averaged or small-step SGD. None of them contains a lower bound.
* **Open question addressed.** Wu et al. ask whether a large stepsize benefits SGD as it does GD. For the expected last-iterate empirical loss with uniform sampling, the answer given here is: not beyond logarithmic factors when $n\ge1/(\varepsilon\log\kappa)$, and never below $\kappa n/400$ calls.
* **Large-step SGD upper bounds.** Emmanouilidis et al. ([arXiv 2606.30930](https://arxiv.org/abs/2606.30930), [arXiv 2611.32762](https://arxiv.org/abs/2611.32762)) prove high-probability large-step guarantees with polynomial dependence on the failure probability and no lower bound. Their accelerated regime requires $\varepsilon\ll1/(n\kappa)$, which is inside the regime $n<1/(\varepsilon\log\kappa)$ where our bound is $\kappa n/400$; there is no contradiction.
* **Lower bounds for general first-order methods.** Zhang, Wu, Lin and Bartlett ([arXiv 2504.04105](https://arxiv.org/abs/2504.04105), Theorem 3.4) show that any online first-order method needs $\min(1/(2\gamma^2),n)$ steps to find a separator, using orthogonal data in dimension at least $n$. Our bound is specific to constant-step SGD, holds already for $d=3$, has the product $\kappa\cdot\min(n,1/\varepsilon)$ instead of a minimum, and concerns the loss level $\varepsilon$ in expectation.
* **GD counterpart.** PR #323 ([`LogisticTargetLossLowerBound`](LogisticTargetLossLowerBound.md)) proves all-step lower bounds for full-gradient descent. In its first row ($n\ge\varepsilon^{-1/2}$) GD needs about $\kappa\min(n,\log(1/\varepsilon)/\varepsilon)$ full gradients. The present theorem counts single-example gradients and shows the same order $\kappa\min(n,1/\varepsilon)$ for SGD, so in this row SGD saves a factor of order $n$ in example gradients but not more.

We found no lower bound for constant-step SGD on separable logistic regression that holds for every step size (literature searched through December 2026: ICML, ICLR and NeurIPS 2025–2026 and arXiv). The technical point is the pathwise invariant for the pair under an arbitrary order of visits: unlike the GD analyses, the argument cannot track a deterministic orbit, and the invariant has to survive every interleaving of $a$-steps, $b$-steps and neutral steps.

## Limitations

* **Gap for small samples.** For $n<1/(\varepsilon\log\kappa)$ the lower bound $\kappa n/400$ is below the companion upper bound $\widetilde O(\kappa/\varepsilon)$ by the polynomial factor $1/(n\varepsilon)$. Whether a large step attains $\widetilde O(\kappa n)$ in expectation is open; our attempts to control the rare large-loss excursions of large-step SGD in expectation did not succeed.
* **Logarithm of $\kappa$.** The pathwise invariant needs $\eta R^2\gtrsim\log\kappa$ (for smaller steps the visit order $b,a,a,a,\dots$ breaks it), and the drift instance loses $\log\kappa$ at the crossover. The bound is therefore $\kappa/(\varepsilon\log\kappa)$ and not $\kappa/\varepsilon$.
* **Dimension.** The construction uses $d\ge3$; the cases $d\in\{1,2\}$ are not covered. No dependence on $d$ beyond this appears in either bound.
* **Method-specific.** The statement is about constant-step, last-iterate SGD with uniform sampling. It says nothing about averaging, step schedules or adaptive steps (for example the adaptive-step SGD of Kale et al., [arXiv 2602.18946](https://arxiv.org/abs/2602.18946)).
* **Constants.** The constant $400$ is not optimized.
