# Expected logistic loss for randomized constant-step GD

[Mean theorem](SeparableLogisticLossGDExpectation.lean) · [Mean setup](../Setups/SeparableLogisticLossGDExpectation.lean) · [Algorithm](../Algorithms/JointLogistic.lean) · [Probability theorem](SeparableLogisticLossGDHighProbability.lean) · [Matching mean lower bound](SeparableLogisticLossGDExpectationLowerBound.md)

## Guarantee

Absorb the labels into the training examples $x_i\in\mathbb R^d$. Write

$$
F(w)=\frac{1}{n}\sum_i\log(1+e^{-\langle w,x_i\rangle}),\qquad
R=\max_i\|x_i\|,\qquad
\gamma=\max_{\|u\|=1}\min_i\langle u,x_i\rangle.
$$

Both geometric quantities are exact, $n\ge5$, $d\ge4$, $0<\gamma\le R$, $\kappa=(R/\gamma)^2\ge64$ and $0<\varepsilon<\log 2$. Arbitrary signed rows with those parameters are allowed, including repetitions, dependencies and the interacting four-row family in the [lower bound](SeparableLogisticLossGDExpectationLowerBound.md).

Before seeing the rows, choose a joint Borel law on a positive step $\eta$ and start $w_0$. A call gives the exact full gradient and the bit $F(w_t)\le\varepsilon$. A hit freezes the iterate. On every miss take $w_{t+1}=w_t-\eta\nabla F(w_t)$ with the same step. The [execution proof](../Proofs/MeanLogisticExecution.lean) counts all $T$ calls, even repeats after freezing. Return $w_T$, including the last update without a further check.

Put $\Delta=\log 2-\varepsilon$ and $M=\min\{n,\log(2/\varepsilon)/\varepsilon\}$. The output loss is integrable and satisfies

$$
\mathbb E F(w_T)\le\varepsilon,\qquad
T=\left\lceil 2^{17}\kappa\Delta M\right\rceil.
$$

The expectation setup has exactly five public inputs, $n,d,R,\gamma,\varepsilon$. The [algorithm](../Algorithms/JointLogistic.lean) uses a fixed tuning constant $c=1/2048$ for this theorem.

The [shared proof](../Proofs/MeanLogisticUpper.lean) works for every $0<c<1/1024$. In addition to the mean bound it proves $\Pr(F(w_T)>\varepsilon)<c$ for the same returned iterate. The [high-probability setup](../Setups/SeparableLogisticLossGDHighProbability.lean) adds a public confidence parameter and uses it as $c$. Changing $c$ can change the step and the distribution of the start. The call count stays the same.

The [mean lower theorem](SeparableLogisticLossGDExpectationLowerBound.lean) and [probability lower theorem](SeparableLogisticLossGDHighProbabilityLowerBound.lean) each exclude every $T<\lceil\kappa\Delta M/2^{100}\rceil$ under their respective criteria. Thus either criterion alone and the two together cost $\Theta(1+\kappa\Delta M)$, including when $\Delta$ is very small.

## Why failure probability alone is insufficient

The [ball-start argument](SeparableLogisticLossGDHighProbability.md) gives the same call count for the probability criterion. It approximates a batch perceptron from a uniform start in a ball of radius $Q/R$. It bounds the probability of a small perceptron score by $\delta/2$ through slabs of width $4\tau/g$, so its scale satisfies $Q\ge1/\tau\gtrsim1/\delta$. Bounding the loss by $O(Q)$ on that event gives a contribution of order $Q\delta$ to the mean, which does not tend to zero as $\delta\to0$. This identifies a gap in that estimate. It does not show that the ball algorithm fails. Reducing the target also changes the stopping bit. Clipping, restarting, averaging or selecting another iterate would change the prescribed GD run.

## Algorithm and proof

A large step helps GD move quickly, but it can make a rare failure very expensive. The key observation is that a trajectory ending above the target has to pass near a decision boundary at least twice. The first visit typically makes the next step very sensitive to the starting point. This makes a second visit rare enough to control the expected loss.

For $n\ge1/\sqrt{\varepsilon}$, reuse the [zero-start rule](../Algorithms/LogisticTargetLoss.lean) and [row-span reduction](../Proofs/LogisticTargetSpan.lean). Use $1/(8R^2)$ if $\Delta\le1/32$. Otherwise use $n/R^2$ when $n\le\log(2/\varepsilon)/\varepsilon$ and $2\log(2/\varepsilon)/R^2$ above it. The [deterministic hit](../Proofs/MeanLogisticUpper.lean) suffices for both criteria.

For $n<1/\sqrt{\varepsilon}$ we have $M=n$ and $T\ge32\kappa n$. Take $q=m^8$, draw $w_0$ uniformly by volume in the ball of radius $qR$ centered at zero, and use $\eta=nq$. The algorithm chooses the least natural $m$ passing the finite scalar inequalities in **fits**. These depend only on public parameters and $T$. [Existence](../Proofs/MeanLogisticTuning.lean) follows by taking $m$ large after fixing a finite list of required gains. No tuning calls are made.

**Count visits before bounding their probability.** A visit means some absolute score is at most $H=4/\varepsilon$ at a queried state of the unfrozen trajectory. For a unit separator $u$ with scores at least $\gamma/2$, set $z=4qnR^2u/\gamma$ and $D=nq^2R^2$. For the unfrozen update $G$, the [potential inequality](../Proofs/MeanLogisticPotential.lean) is

$$
\|G(w)-z\|^2+3D\sum_i(1+e^{\langle w,x_i\rangle})^{-1}
\le\|w-z\|^2+D/4.
$$

Off the visit set, loss above $\varepsilon/2$ forces a negative score and hence at least $1/2$ in the sum. Such a score also precludes freezing since $n\varepsilon\le1$. The initial squared distance is at most $25\kappa nD$. Thus [loss above half the target forces a visit, and missing the target forces two](../Proofs/MeanLogisticTrajectory.lean). The distinction handles early freezing at a loss in $(\varepsilon/2,\varepsilon]$.

**Control the preimages of thin sets.** Each visit lies in a union of slabs. The iterates stay within radius $q(1+Tn)R$. Measure volumes in units of the volume of a publicly enlarged ball divided by $q$. A slab costs at most one unit by disjoint translations along $u$. The hard part is that GD can fold space and nearly annihilate a direction. For any positive integer $K$ and gain $J\ge0$ with $m$ sufficiently large, [the pullback estimate](../Proofs/MeanLogisticPullback.lean) bounds the volume of reachable inputs mapping into a set of cost $b$ by

$$
\frac{n^2+2^{n+1}}{K}+
\frac{A(K)b}{1+J(\gamma/2)^2}
$$

in these units. Here $A(K)$ is the algorithm's **factor**, independent of $m,J$. Use $J=0$ for arbitrary inputs and allow $J>0$ when restricting inputs to a visit.

* Mark rows active at absolute score at most $m$. Discard [pairs of active rows](../Proofs/MeanLogisticTransverse.lean) where one has component longer than $m^{-5}$ perpendicular to the other. Packing translates in two directions bounds this cost by $n^2/K$. This avoids requiring an angle gap on the data.
* Write $r=(\min(\gamma/2,1)/(100K))^2$. Discard points where $q\sum_i\|x_i\|^2 e^{-|\langle w,x_i\rangle|}$ is between $1-4r$ and $1+40r$. Within each score sign pattern, split by the sign of the directional derivative of the corresponding exponential sum along $u$. [Exponential curvature separates translates](../Proofs/MeanLogisticResonance.lean) spaced by $1/K$, giving the other $2^{n+1}/K$.
* Partition the remainder by signs, activity and [bins](../Proofs/MeanLogisticBins.lean) of width $r/n$ for the individual proxy terms capped at two. Within a piece, the difference of two outputs equals $(I-\sum_i c_i x_i x_i^\top)h$ for input difference $h$ and nonnegative secant coefficients. The trace of the sum avoids $[1-2r,1+32r]$ up to endpoints, and the trace transverse to one axis is at most $r$. An [energy estimate](../Proofs/MeanLogisticEnergy.lean) bounds the output difference below by $r\|h\|$.
* At a visit, further partition by a witnessing row $i$. Then $c_i\ge q e^{-H}/4\ge J^2$. The [inverse Lipschitz estimate](../Proofs/MeanLogisticExpansion.lean) still holds with constant $(1+2R)/r$ after stretching the input by $I+Jx_ix_i^\top$. Its [volume multiplier](../Proofs/MeanLogisticVolume.lean) is $1+J\|x_i\|^2$. This gives the gain for pulling a second visit back through the first, without an independence assumption.

[Iterating the estimate](../Proofs/MeanLogisticVisits.lean) with $K=1,J=0$ bounds the cost of one visit by a public constant. For two visits we can demand any cost $\tau>0$. Choose $K$ to make each exceptional term at most $\tau/4$, then $J$ to make the one-visit term at most $\tau/4$, and recurse on the remaining two-visit event with tolerance $\tau/(4A(K))$. This order of choices keeps the constants uniform over datasets.

Finally $F(w_T)\le qC$ for $C=2+(1+Tn)R^2$. The schedule gives $\Pr(F(w_T)>\varepsilon/2)\le1/8$ and $qC\Pr(F(w_T)>\varepsilon)\le\varepsilon c/16$. [Integrating these two bounds](../Proofs/MeanLogisticRisk.lean) pays for the entire tail while leaving room for the frozen outputs.

## Paper

Appendix F.5 (Theorem F.9) of the paper states this theorem and outlines this proof, step by step.

## Comparison and limits

[Tyurin, Theorems 3.2–3.3](https://arxiv.org/pdf/2412.08424v1) relates the infinite-step zero-start limit to a batch perceptron under noncollision. [Musat and Boumal, Theorem 5.1 and (21)](https://arxiv.org/pdf/2610.26748v1) use a dataset-dependent gap for a finite step. Their Theorem 5.2 concerns nonuniformity of stable entry and a one-step target. Their Corollary 4.2 and Appendix A give a public zero-start bound of order $\kappa\max(n,1/\sqrt\varepsilon)$. [Gong and Li, Theorem 2.2 and Corollary 2.3](https://arxiv.org/pdf/2610.06675v1) obtain polylogarithmic dependence at fixed sample and margin parameters. [Wen, Wen and Teng, Theorem 1 and Corollary 2](https://arxiv.org/pdf/2610.01459v1) study zero-start transition times at a step-dependent threshold for fixed $n$ and sufficiently small normalized margin. These arXiv comparisons do not supply a uniform mean bound for randomized starts.

The [deterministic zero-start lower table in PR #323](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Theorems/LogisticTargetLossRefinedLowerBound.lean) has the same order for $n\ge1/\sqrt\varepsilon$. At fixed $n,\kappa$ its cost diverges as $\varepsilon\downarrow0$, while this joint guarantee costs $O(\kappa n)$. For $\kappa\ge1/\sqrt\varepsilon>n$ the improvement over deterministic zero start is of order $1/(n\sqrt\varepsilon)$. That comparison changes initialization and the accuracy criterion. It leaves open how much a randomized step alone can achieve at zero.

[Zhang et al., arXiv 2504.04105v2, Theorem 2.1](https://arxiv.org/pdf/2504.04105v2) use loss-adaptive steps and averaging to achieve $O(\kappa)$ iterations. See also the [ICML 2025 paper by Zhang, Wu and Bartlett](https://proceedings.mlr.press/v267/zhang25cf.html) on adaptive steps. Our fine-accuracy cost can be a factor of order $n$ higher. The characterization is specific to frozen constant-step GD. The continuous draw and potentially enormous scales use an exact-real oracle model. The theorem gives no corresponding bit complexity, numerical stability or test-risk guarantee.
