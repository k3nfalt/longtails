# Expected logistic loss requires the full constant-step GD budget

[Theorem](SeparableLogisticLossGDExpectationLowerBound.lean) · [Mean setup](../Setups/SeparableLogisticLossGDExpectation.lean) · [Hard family](../Proofs/MeanLogisticFamily.lean) · [Mean upper theorem](SeparableLogisticLossGDExpectation.lean) · [Algorithm](../Algorithms/JointLogistic.lean)

## What the lower bound rules out

Take signed rows $x_i\in\mathbb R^d$ with exact maximum norm $R$ and exact maximum unit-vector margin $\gamma$. The public inputs satisfy $n\ge5$, $d\ge4$, $0<\gamma\le R$, $\kappa=(R/\gamma)^2\ge64$ and $0<\varepsilon<\log 2$. The objective is
$$
F(w)=\frac1n\sum_i\log(1+\exp(-\langle w,x_i\rangle)).
$$

Allow **any joint Borel law** of the step $\eta>0$ and start $w_0$ chosen from public inputs before observing the sample. Each call returns the full gradient and the bit $F(w_t)\le\varepsilon$. Freeze on a hit, take $w_t-\eta\nabla F(w_t)$ on a miss and return the state after $T$ calls. This includes the final update. The [execution](../Proofs/MeanLogisticExecution.lean) uses the product of the algorithm and oracle laws. Exact replies make the oracle seed immaterial.

Let $\Delta=\log 2-\varepsilon$, $M=\min\{n,\log(2/\varepsilon)/\varepsilon\}$. For every valid input, law and integer
$$
T<\left\lceil\kappa\Delta M/2^{100}\right\rceil
$$
there is a fixed sample on which the output loss either lacks a finite mean or has mean strictly above $\varepsilon$. Loss is nonnegative, so the integrability clause excludes infinite risk. No moment condition is placed on either seed component. The sample is independent of the realized seed.

The [expectation setup](../Setups/SeparableLogisticLossGDExpectation.lean) has no confidence parameter. The [upper result](SeparableLogisticLossGDExpectation.md) achieves the mean bound in $\lceil 2^{17}\kappa\Delta M\rceil$ calls, so the minimax cost is $\Theta(1+\kappa\Delta M)$. The lower threshold stays positive as $\varepsilon$ tends to $\log 2$, ruling out zero calls.

## From a probability obstruction to a mean obstruction

The [probability proof](SeparableLogisticLossGDHighProbabilityLowerBound.md) shows that for each seed the random sample fails with probability at least $1/512$. Counting failures alone gives a lower estimate of only $\varepsilon/512$ for the average loss. We need to know **how much** the failing tests lose.

For small $\varepsilon$, we can raise the threshold in the proof to $4096\varepsilon$ while the algorithm still freezes at $\varepsilon$. Near $\log 2$ this idea breaks down because the zero start already achieves the raised threshold. Instead we combine two types of sample. A small step makes too little progress on a balanced pair. A large step incurs a loss proportional to the step on a family with four distinct rows. A weighted sum captures this tradeoff for every realized step and start, before taking expectations.

### Hard instances

Put $g=\gamma/R$, $B=\eta R^2$, $e=\min\{2^{-11},4096\varepsilon\}$ and $L=\log(2/e)$. The [multiplicities](../Proofs/MeanLogisticScales.lean) are determined by
$$
r=\min\{\lfloor n/5\rfloor,\lceil16ne/L\rceil\},\quad
\alpha=r/n,\quad m=\lfloor(n-r)/3\rfloor/n,\quad \beta=1-2m-\alpha.
$$
In a signed coordinate frame the rows divided by $R$, with frequencies $m,m,\alpha,\beta$, are
$$
(2g,a,0,0),\quad (2g,-a,0,0),\quad
(-g,0,\sqrt3g,0),\quad (2g,-sa,0,\sqrt{1-4g^2-s^2a^2}).
$$
Here $s=cm/\beta$, $1/16\le a\le1/8$ and $c\in\{0,1/2\}$. The last row attains the radius. All have projection $g$ on $v=(1/2,0,\sqrt3/2,0)$ and the first three average to $gv$ with weights $1/4,1/4,1/2$. This proves the exact margin and gives nonlinear examples with coupled coordinates in every allowed dimension.

Set $N=\lceil1024/g\rceil$. For each of [128 orientations](../Proofs/MeanLogisticOrientations.lean), and each slope $a=(1/8)/(1+i/(2N))$ with $0\le i<2N$, include two copies with $c=0$ and one with $c=1/2$. Let $S$ be the sum of returned losses over these $768N$ labels for one fixed seed.

For $T>0$ below the threshold, at least $N$ labels have loss at least $h(B)$. In particular, [coverage](../Proofs/MeanLogisticCover.lean) and [counting](../Proofs/MeanLogisticList.lean) give $S\ge N h(B)$, where
$$
h(B)=
\begin{cases}
4096\varepsilon & \varepsilon\le2^{-23},\\
B/2^{43} & \varepsilon>2^{-23},\ B\ge2^{40}L,\\
0 & \text{otherwise}.
\end{cases}
$$

The critical point is that the large-step estimate holds for the **returned loss**. The [barrier](../Proofs/MeanLogisticBarrier.lean) shows that even attaining $\alpha B/2^{32}$ on the unfrozen path would require the normalized transverse coordinate $Y=R w_2/(Bma)$ to come within $1/128$ of zero. Here $w_2$ denotes the second frame coordinate. Slow progress of the rare row, $T\alpha g^2\le2^{-60}$, also forces the normalized axial coordinate to remain small throughout such a prefix. Write $Y_*$ for the initial $Y$ at $a=1/8$ in the selected orientation. If $Y_*\ge1/8$ and $\sqrt3\gamma(w_0)_3/B<-2^{-26}$, the barrier itself rules out such a loss for every slope with $c=0$. In the other cases the [two values of $c$ at a common slope](../Proofs/MeanLogisticStarts.lean) or a [pairing of slopes](../Proofs/MeanLogisticMesh.lean) put at least $N$ labels in an [oscillation](../Proofs/MeanLogisticSwing.lean) that excludes this event at every positive time through $T$. The initial loss on the selected orientation is at least $\log 2$. Since the large-step barrier exceeds $\varepsilon$ and dominates $h(B)$, freezing cannot spoil the estimate. For smaller steps and $\varepsilon\le2^{-23}$, [slow progress](../Proofs/MeanLogisticSmallSteps.lean) already precludes reaching $e$ throughout the prefix. The oracle bit always uses the original $\varepsilon$.

### Covering the entire accuracy range

For $\varepsilon\le2^{-23}$ and $T>0$, the mean over the list is at least $4096\varepsilon/768$. For the remaining range use a balanced sample with equal counts of $(\gamma,\pm\sqrt{R^2-\gamma^2})$ and remaining rows $(\gamma,0)$, together with its negation. Write $P$ for the sum of the two terminal losses. The tangent bound for logistic loss cancels the initial axial terms between opposite frames. Each update can improve the axial score by at most $\eta\gamma^2$, so
$$
P\ge 2\log 2-TBg^2.
$$
This handles $T=0$ at every accuracy. For $T>0$ and $\varepsilon>2^{-23}$, the [compensation inequality](../Proofs/MeanLogisticList.lean) gives
$$
TBg^2\le\Delta/2+\Delta h(B)/2048,\qquad
NP+\Delta S/2048\ge N(2\log 2-\Delta/2).
$$
Indeed $M\le2^{32}$ here, so $Tg^2<\Delta/2^{68}$. For $B<2^{40}L$ we have $L\le12$ and hence $TBg^2\le\Delta/2$. For larger $B$ we have $\alpha\ge2^{-11}$, so the four-row lower estimate $\alpha B/2^{32}$ pays at least $B/2^{43}$ on each of $N$ labels. If every sample had integrable loss with mean at most $\varepsilon$, the expectation on the left of the second inequality would be at most $N(2\varepsilon+3\Delta\varepsilon/8)$, strictly too small. [Integrating only the finite sum of risks](../Proofs/MeanLogisticLower.lean) avoids assuming integrability of $B$ or $w_0$.

## Paper

Appendix F.5 (Theorem F.9) of the paper states this theorem and outlines this proof, step by step.

## Scope

[Zhang et al., arXiv 2504.04105v2, Theorem 3.2](https://arxiv.org/pdf/2504.04105v2) give a fixed-start batch span lower bound of order $\min\{\log n,1/g^2\}$ for finding a separator when $n>16$ and $0<g<1/6$. [Crawshaw and Liu, COLT 2026, Theorem 3.1](https://arxiv.org/pdf/2602.12471v2) give $\Omega(n/g+1/g^2)$ for stable entry in dimension two from zero at sufficiently large steps with a step-dependent threshold. Each concerns a different task. The [PR #323 deterministic zero-start table](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Theorems/LogisticTargetLossRefinedLowerBound.lean) can require much more at $n<1/\sqrt\varepsilon$. The present lower bound allows correlated random steps and starts and matches the joint upper bound throughout that region. It places no restriction on what other optimizers can achieve. In particular [Zhang et al., arXiv 2504.04105v2, Theorem 2.1](https://arxiv.org/pdf/2504.04105v2) obtain $O(\kappa)$ iterations with loss-adaptive steps and averaging.
