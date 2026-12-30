# A public constant step for arbitrarily small logistic loss

[Upper theorem](SeparableLogisticLossGDHighProbability.lean) · [Setup and GD restriction](../Setups/SeparableLogisticLossGDHighProbability.lean) · [Shared algorithm](../Algorithms/JointLogistic.lean) · [Matching lower bound](SeparableLogisticLossGDHighProbabilityLowerBound.md)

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

## One run gives two guarantees

The [high-probability setup](../Setups/SeparableLogisticLossGDHighProbability.lean) extends the [expectation setup](../Setups/SeparableLogisticLossGDExpectation.lean) with $\delta$. The [shared algorithm](../Algorithms/JointLogistic.lean) uses this value for tuning. The [joint proof](../Proofs/MeanLogisticUpper.lean) guarantees both $\Pr[F(w_T)>\varepsilon]<\delta$ and $\mathbb E F(w_T)\le\varepsilon$ on that run. The [expectation theorem](SeparableLogisticLossGDExpectation.lean) fixes the tuning constant at $1/2048$ internally. Only the high-probability theorem takes a confidence input.

Let $H=1/\sqrt\varepsilon$. For $n\ge H$, use zero initialization and the [existing coarse step](../Algorithms/LogisticTargetLoss.lean). This is $1/(8R^2)$ when $\Delta\le1/32$, and otherwise $n/R^2$ for $n\le\log(2/\varepsilon)/\varepsilon$ or $2\log(2/\varepsilon)/R^2$ for larger $n$. The [row-span representation](../Proofs/LogisticTargetSpan.lean) transfers the zero-start result to every dimension $d$. We use it only in this branch.

For $n<H$ we have $M=n$ and $\Delta$ bounded away from zero. The [joint algorithm](../Algorithms/JointLogistic.lean) takes a public step $\eta=nq$ and draws $w_0$ uniformly in the ball of radius $qR$. The [mean note](SeparableLogisticLossGDExpectation.md) explains how a second visit near a decision boundary becomes rare enough to pay for large losses.

## A shorter proof for probability alone

Why can a random start help? Large steps make logistic GD behave like a perceptron whenever the scores stay away from zero. The data are hidden, so we cannot inspect the trajectory to find its smallest score gap. Instead we can list all possible update counts in advance and show that few initial points give a small gap for any of them.

The following [finite grid](../Algorithms/RandomLogisticGrid.lean) is an alternative in the branch $n<H$. It only needs a finite random draw. Put

$$
N=1+\left\lceil\frac{n(T+1)^n}{\delta}\right\rceil,\quad
h=\frac R{dN},\quad b=\frac{h\gamma}{8d},\quad
q=\frac{1/\varepsilon+n(T+1)R^2/b}{b}.
$$

Draw $s$ uniformly from $\{0,\ldots,N-1\}^d$, set $w_0=qhs$ and take $\eta=nq$. There are no extra queries for the initialization, tuning or output selection.

1. Consider a batch perceptron starting at $hs$ that adds the sum of all currently negative-score rows. Through time $T$ every possible state has the form $hs+\sum_i c_i x_i$ with $c_i\in\{0,\ldots,T\}$. Each row has some coordinate of magnitude at least $\gamma/(2d)$. For fixed counts and fixed other coordinates, at most one grid value puts the absolute score below $2b$. A [single union bound](../Proofs/RandomLogisticGrid.lean) therefore protects even the adaptively visited states with failure probability at most $n(T+1)^n/N<\delta$.
2. For a unit separator with scores at least $\gamma/2$, squared distance to $4nR^2u/\gamma$ drops by at least $nR^2$ at every nonempty update. Since $\|hs\|\le R$, this gives an [empty active set](../Proofs/RandomLogisticPerceptron.lean) by $32\kappa n$ steps.
3. On the protected event the scaled logistic iterate $w_j/q$ stays within $b/R$ of its perceptron counterpart. Inductively each weight differs from its binary counterpart by at most $1/(qb)$, so the accumulated norm error is at most $TnR/(qb)\le b/R$. At the empty active set the actual scores are at least $qb\ge1/\varepsilon$, sufficient for the target. The [comparison](../Proofs/RandomLogisticShadow.lean) uses the unfrozen trajectory, then the lemma **grid_upper** bounds the failure probability for the frozen run whenever $T\ge32\kappa n$. The [time estimate](../Proofs/MeanLogisticUpper.lean) gives this inequality in the branch $n<H$.

## Comparison and limits

[Tyurin, Theorems 3.2–3.3](https://arxiv.org/pdf/2412.08424v1) gives a zero-start, infinite-step limit under a noncollision assumption and a batch perceptron bound. [Musat and Boumal, Theorem 5.1 and equation (21)](https://arxiv.org/pdf/2610.26748v1) obtain a finite step and an accuracy-independent iteration bound using a data-dependent score gap. Their Theorem 5.2 exhibits nonuniformity for stable-region entry and a one-step target. Their Corollary 4.2 and Appendix A give a public zero-start binary bound of order $\kappa\max(n,H)$. The finite grid controls the gap for arbitrary input rows without inspecting them. It also addresses the failure of taking a limit separately for each dataset and then using that limit uniformly.

[Gong and Li, Theorem 2.2 and Corollary 2.3](https://arxiv.org/pdf/2610.06675v1) give a zero-start polylogarithmic target bound for fixed sample and margin parameters. [Wen, Wen and Teng, Theorem 1 and Corollary 2](https://arxiv.org/pdf/2610.01459v1) characterize zero-start transition times as the step grows for fixed $n$ and sufficiently small margin. A transition threshold tied to the step differs from a target optimized over the step.

The closest all-accuracy comparison is [PR #323's deterministic lower table](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Theorems/LogisticTargetLossRefinedLowerBound.lean). The order is unchanged for $n\ge H$. For fixed $n,\kappa$ and $\varepsilon\downarrow0$, the zero-start deterministic cost diverges while our high-probability cost stays $O(\kappa n)$. When $\kappa\ge H>n$, the table's order $\kappa H$ becomes $\kappa n$, a gain of order $H/n$. This comparison changes both initialization and the success criterion. It does not establish a separation from every randomized step at zero initialization.

[Zhang et al., Theorem 2.1](https://arxiv.org/pdf/2504.04105v2) reach arbitrarily small risk in $O(\kappa)$ steps using loss-adaptive steps and an average. The present bound can cost a factor of order $n$ more. Its significance is a tight characterization for one constant step and the specified oracle. The grid can require enormous numbers and many random bits. The grid estimate alone leaves the expected loss uncontrolled. Both constructions count exact-real full-gradient calls and give no guarantee about bit complexity, numerical robustness, generalization or almost-sure accuracy. The low-confidence region is excluded. At $\delta=1$ even zero calls would suffice under the strict failure criterion, since every separable sample has an open set of successful points and a Gaussian assigns it positive probability.
