# A public constant step for arbitrarily small logistic loss

[Upper theorem](SeparableLogisticLossGDHighProbability.lean) · [Setup and GD restriction](../Setups/SeparableLogisticLossGDHighProbability.lean) · [Algorithm](../Algorithms/RandomLogisticBall.lean) · [Matching lower bound](SeparableLogisticLossGDHighProbabilityLowerBound.md)

## Result

Let $x_i$ be the signed examples, with each label absorbed into its row. On $\mathbb R^d$ put

$$
F(w)=\frac1n\sum_i\log(1+\exp(-\langle w,x_i\rangle)),\qquad
R=\max_i\|x_i\|,\qquad \gamma=\max_{\|u\|=1}\min_i\langle u,x_i\rangle.
$$

[PR #323 at e38531da](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Setups/SeparableLogisticLossGD.lean) assumes $d\ge n\ge5$. Here assume only $n\ge5$, $d\ge4$, $0<\gamma\le R$, $\kappa=(R/\gamma)^2\ge64$ and $0<\varepsilon<\log 2$. Both geometric parameters are exact. No rank, generic position or distribution hypothesis is imposed. The public parameters also include $0<\delta<1/1024$.

Before observing data, GD may draw **any joint Borel law** of $(\eta,w_0)$ with $\eta>0$. The same step is used throughout. A call at $w$ returns the full gradient and the bit $F(w)\le\varepsilon$. GD freezes on a hit and otherwise takes $w-\eta\nabla F(w)$. After $T$ calls the returned point includes the last update. Success means $\Pr[F(w_T)>\varepsilon]<\delta$, including a hit on the final update without another query. [Execution and measurability](../Proofs/MeanLogisticExecution.lean)

Write $\Delta=\log 2-\varepsilon$ and $M=\min\{n,\log(2/\varepsilon)/\varepsilon\}$. The upper theorem uses

$$T=\lceil 2^{17}\kappa\Delta M\rceil.$$

The [lower theorem](SeparableLogisticLossGDHighProbabilityLowerBound.lean) rules out every smaller budget than $\lceil\kappa\Delta M/2^{100}\rceil$ in precisely this model. The two ceilings give **$\Theta(1+\kappa\Delta M)$** uniformly in all stated parameters. In particular, the positive cost survives as $\Delta$ tends to zero. The minimax statement optimizes over laws. It does not assert convergence at this cost from every initialization.

## The algorithm

Write $\lambda=\log(2/\varepsilon)$ and $g=\gamma/R$. The [algorithm](../Algorithms/RandomLogisticBall.lean) is the one of Theorem 3.1 of the paper.

* If $n>\lambda/\varepsilon$: $w_0=0$, with $\eta=1/(8R^2)$ if $\Delta\le1/32$ and $\eta=2\lambda/R^2$ otherwise.
* Otherwise put
$$
T_*=\lceil3n\kappa\rceil,\qquad \tau=\frac{\delta g}{4\sqrt d\,n\,(T_*+1)^n},\qquad Q=\frac{\log\max\{nT_*/\tau,\,1/\varepsilon\}}{\tau},
$$
draw $w_0$ uniformly from the ball of radius $Q/R$, and take $\eta=nQ/R^2$.

There are no extra queries for the initialization or the tuning. The [expectation theorem](SeparableLogisticLossGDExpectation.lean) uses a different algorithm, the [joint algorithm](../Algorithms/JointLogistic.lean), because the loss at a ball start has no useful bound in expectation.

## Proof

**Zero start.** For $n>\lambda/\varepsilon$ the step is the [existing coarse step](../Algorithms/LogisticTargetLoss.lean), and the [zero-start bound](../Proofs/MeanLogisticUpper.lean) applies within the budget.

**Ball start.** Write $u_0=Rw_0/Q$, uniform in the unit ball. Consider the batch perceptron $v\mapsto v+\sum_{i:\langle v,x_i\rangle\le0}x_i$ from $Ru_0$. Any state after at most $T_*$ updates is $Ru_0+\sum_ic_ix_i$ with counts $c\in\{0,\ldots,T_*\}^n$.

1. [Hitting](../Proofs/RandomLogisticPerceptron.lean): with an exact unit separator $u$, the squared distance to $(nR^2/\gamma)u$ drops by at least $nR^2$ at every update with a nonempty active set. Since $\|Ru_0\|\le R$, the active set is empty after fewer than $T_*$ updates.
2. [Slabs](../Proofs/RandomLogisticSlab.lean): for a fixed vector $a\ne0$ the unit ball meets the slab $|\langle y,a\rangle-c|<w$ in a fraction at most $w\sqrt d/\|a\|$. This uses $\omega_{d-1}/\omega_d\le\sqrt d/2$, from the log-convexity of $\Gamma$. A union bound over the $n(T_*+1)^n$ pairs (row, counts) shows that, with probability at least $1-\delta/2$, every such state has every score at least $2\tau R^2$ in absolute value.
3. [Shadow](../Proofs/RandomLogisticShadow.lean): on this event, GD with $q=Q/R^2$ and the scaled perceptron stay within $\tau R^2$ of each other for $T_*$ steps. Each logistic weight differs from its binary counterpart by at most $e^{-Q\tau}$, and $T_*ne^{-Q\tau}\le\tau$. At the empty active set every score is at least $Q\tau\ge\log(1/\varepsilon)$, so the loss is at most $\varepsilon$.

Since $T_*\le\lceil2^{17}\kappa\Delta M\rceil$ when $n\le\lambda/\varepsilon$, the failure probability is at most $\delta/2<\delta$.

## Comparison and limits

[Tyurin, Theorems 3.2–3.3](https://arxiv.org/pdf/2412.08424v1) gives a zero-start, infinite-step limit under a noncollision assumption and a batch perceptron bound. [Musat and Boumal, Theorem 5.1 and equation (21)](https://arxiv.org/pdf/2610.26748v1) obtain a finite step and an accuracy-independent iteration bound using a data-dependent score gap. Their Theorem 5.2 exhibits nonuniformity for stable-region entry and a one-step target. Their Corollary 4.2 and Appendix A give a public zero-start binary bound of order $\kappa\max(n,H)$. The random ball start controls the gap for arbitrary input rows without inspecting them. It also addresses the failure of taking a limit separately for each dataset and then using that limit uniformly.

[Gong and Li, Theorem 2.2 and Corollary 2.3](https://arxiv.org/pdf/2610.06675v1) give a zero-start polylogarithmic target bound for fixed sample and margin parameters. [Wen, Wen and Teng, Theorem 1 and Corollary 2](https://arxiv.org/pdf/2610.01459v1) characterize zero-start transition times as the step grows for fixed $n$ and sufficiently small margin. A transition threshold tied to the step differs from a target optimized over the step.

The closest all-accuracy comparison is [PR #323's deterministic lower table](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Theorems/LogisticTargetLossRefinedLowerBound.lean). The order is unchanged for $n\ge H$. For fixed $n,\kappa$ and $\varepsilon\downarrow0$, the zero-start deterministic cost diverges while our high-probability cost stays $O(\kappa n)$. When $\kappa\ge H>n$, the table's order $\kappa H$ becomes $\kappa n$, a gain of order $H/n$. This comparison changes both initialization and the success criterion. It does not establish a separation from every randomized step at zero initialization.

[Zhang et al., Theorem 2.1](https://arxiv.org/pdf/2504.04105v2) reach arbitrarily small risk in $O(\kappa)$ steps using loss-adaptive steps and an average. The present bound can cost a factor of order $n$ more. Its significance is a tight characterization for one constant step and the specified oracle. The start can require enormous numbers. The ball start leaves the expected loss uncontrolled. Both theorems count exact-real full-gradient calls and give no guarantee about bit complexity, numerical robustness, generalization or almost-sure accuracy. The low-confidence region is excluded. At $\delta=1$ even zero calls would suffice under the strict failure criterion, since every separable sample has an open set of successful points and a Gaussian assigns it positive probability.
