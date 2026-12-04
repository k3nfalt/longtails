# Oracle complexity of constant-step GD on separable logistic loss

The algorithm receives the sample count $n$, maximum row norm $R$, maximum separating margin $\gamma>0$, and accuracy $0<\varepsilon<\log 2$. For signed rows $z_i=y_ix_i\in\mathbb R^n$, the objective is $F(w)=n^{-1}\sum_i\log(1+\exp(-\langle w,z_i\rangle))$. Both $R$ and $\gamma$ are exact. Each full-batch call returns the gradient and the truth value of $F(w)\le\varepsilon$. GD starts at zero, uses one positive step chosen from the four public parameters, and freezes on success. The output is the final iterate. The last update can enter the target without needing a further call. The initial loss is exactly $\log 2$, so zero calls suffice for every target at or above that value. [Setup and allowed update](../Setups/SeparableLogisticLossGD.lean) · [Step selection](../Algorithms/SeparableLogisticUniformRates.lean) · [Upper theorem and budget](SeparableLogisticLossGD.lean)

## Matching rates

Write $c=(R/\gamma)^2$, $H=1/\sqrt{\varepsilon}$, $\Delta=\log 2-\varepsilon$, $c_0=33/4$, and $T$ for the smallest worst-case budget over allowed choices of the constant step. The following rates use universal constants and count full-gradient calls. The lower theorem includes failure at its displayed integer budget. [Paired lower theorem](SeparableLogisticLossGDLowerBound.lean) · [Hard instances and comparison](SeparableLogisticLossGDLowerBound.md)

| Sample count and parameter range | Worst-case calls |
| --- | --- |
| $n=1$ | Exactly one |
| $n=2$, all valid parameters | $\Theta(1+c\Delta[1+\log\min(c,1/\varepsilon)])$ |
| $n=3,\ c\le c_0$ | $\Theta(1)$, including equality |
| $n=3,\ 0<c-c_0\le10^{-6}$ | $\Theta(1+\log(2/\varepsilon)/\log(1/(c-c_0)))$ |
| $n=3,\ c\ge c_0+10^{-6},\ H\ge3$ | $\Theta\!\big(c\min\{H,c[1+\log\max(1,H/c)]\}\big)$ |
| $n=3,\ c\ge c_0+10^{-6},\ H<3$ | $\Theta(1+c\Delta)$ |
| $4\le n\le H,\ c\ge H$ | $\Theta(cH)$ with no upper cutoff on $c$ |

For three observations above the threshold and $H\ge3$, the cost is $c^2[1+\log(H/c)]$ when $c\le H$, and $cH$ when $c\ge H$, up to universal factors. For example $H=c\sqrt{\log c}$ gives $\Theta(c^2\log\log c)$ as $c$ grows. These comparisons allow very small lower-bound constants. The returned loss guarantee is deterministic and applies to the empirical objective. [Three-row upper bound](../Proofs/SeparableLogisticThermalTuning.lean) · [Three-row lower comparison](../Proofs/SeparableLogisticHighWindow.lean)

For every valid $n^2\varepsilon\ge1$, put $\beta=(1-2/c)_+$. The common rate is
$$
\Theta\!\left(1+(c-2)_+\Delta\min\!\left\{n,\frac{\max(1,\beta\log(2/\varepsilon))}{\varepsilon}\right\}\right).
$$
This covers the $H<3$ line above. A sharper statement about a single call applies when $n\varepsilon\le\log 2$. For $n=2$ the exact condition is $c<9$. For $n\ge3$ it is $c<2+2/(n-2)$. The sufficient direction holds at every valid accuracy. The proof bounds the least possible inner product of a row with the initial mean row. A dataset with one exceptional row attains the boundary. [First update](../Proofs/SeparableLogisticFirstScore.lean) · [Converse](../Proofs/SeparableLogisticFirstWitness.lean) · [All sample counts at $n^2\varepsilon\ge1$](../Proofs/SeparableLogisticPracticalUpper.lean)

## How the algorithm attains the three-row bound

In the fifth line of the table the explicit upper budget is
$$
\left\lceil c\min\{2144H,\;2^{62}c[1+\log\max(1,H/c)]\}\right\rceil.
$$
When the first term wins, take $\eta=H/R^2$. At $n\le H$ the cumulative sigmoid weights before entry to stable descent are bounded by separation and a squared-distance estimate. Once the loss is at most $1/(8H)$, a reciprocal-loss estimate pays for reaching $\varepsilon$. This step and the ceiling $\lceil2144cH\rceil$ also give the last line of the table. [Entrance and stable descent](../Proofs/SeparableLogisticStableTail.lean) · [Actual stopped execution](../Proofs/SeparableLogisticUniformHitting.lean)

When the second term wins, $4c\ge32^{64}$, and $H\le(4c)^2$, set $B=H^2/(4c)$ and $\eta=3B/R^2$. The proof follows stretches during which one of the three rows has negligible sigmoid weight. Comparing scores at two contacts of the active pair bounds the displacement of the longer row in terms of the weight spent by the shorter row. At the third row's return, a projection cancels its adverse motion against the pair. The costs of the completed stretches sum against changes in the logarithm of accumulated weight. Direct charges early in the run and stable descent late in the run cost $O(c^2)$. Outside this tuning range the public algorithm compares the square-root step with the finite-sample three-row step. [Two-row stretch](../Proofs/SeparableLogisticThermalPure.lean) · [Cost of a return](../Proofs/SeparableLogisticThermalComplete.lean) · [Summation](../Proofs/SeparableLogisticThermalGlobal.lean) · [All tuning cases](../Algorithms/SeparableLogisticThermalRate.lean)

At $c=33/4$ the upper proof treats the nearly degenerate configuration where two rows can remain active after initialization. A segment-margin inequality controls their negative inner product, and a bound on total sigmoid weight forces two consecutive small updates within $10^8$ calls. Just above the threshold the same geometric estimate bounds the adverse inner product by a quantity of order $c-c_0$, leading to the denominator $\log(1/(c-c_0))$. [Critical geometry](../Proofs/SeparableLogisticCriticalSegment.lean) · [Threshold and equality](../Proofs/SeparableLogisticTripleHitting.lean) · [Approach from above](../Proofs/SeparableLogisticBoundaryUpper.lean)

## Growing samples and the remaining gap

Fix a sufficiently large $n$, set $\varepsilon=n^{-3}$ and hence $H=n^{3/2}$. The present pair gives $\Theta(cn)$ throughout $100/49<c\le(\log n)/16$ and $\Theta(cH)$ throughout $c\ge(1+\log H)^3$. At $c=(\log n)^a$ for fixed $1<a<3$, it gives $\log(cH/T)=\Theta((\log n)^{(3-a)/2})$. In particular, two different constants multiplying $\sqrt{\log n}$ in the exponent at $a=2$ can leave an unbounded ratio between the call counts. For fixed $n\ge4$, matching the higher-precision three-row lower construction at $H=c\sqrt{\log c}$ also remains open. [Upper bound across scales](../Proofs/SeparableLogisticGainCount.lean) · [Transport lower bound](../Proofs/SeparableLogisticFineProfile.lean)

The sample-linear upper counts high-mass updates directly and subdivides the remaining low-mass intervals. Moving down one side of a subdivision reduces the remaining squared separator norm. Counting paths with bounded reductions gives a partial binomial sum. In the intermediate-margin range, a separate analysis compares the mass spent on a sequence of dyadic scales with the separation budget and permits a larger constant step. Each branch of the public budget is tied to the actual iterate count for its chosen step. The earlier PR proved the sample-linear regime through $(\log n)/(64\log\log n)$ and the $cH$ regime through $e^H$ under this specialization. Its upper bound at $c=(\log n)^2$ was $O(cH)$. [Binomial count](../Proofs/SeparableLogisticBinomialRegime.lean) · [Step multiplier](../Algorithms/SeparableLogisticDistributionRate.lean) · [PR #295 at its research commit](https://github.com/k3nfalt/longtails/blob/193c905c57233a70a4e771f045d5b0b63dd87c71/LongTails/Theorems/SeparableLogisticLossGD.md)

## Comparison with primary results

Musat and Boumal give the generic $O(c\max(n,H))$ tuned-step upper bound. Proposition A.1 gives the binary margin and step normalization. Their Theorem 5.1 uses a trajectory-dependent gap for a fixed dataset. The public parameters here determine one choice of step for every dataset with the specified exact radius and margin. The improvements include the joint three-row law, the equality case of its threshold, and the growing-sample intermediate upper estimate. [Musat and Boumal, October 2026 preprint, Theorem 4.1, Corollary 4.2 and §5](https://arxiv.org/html/2610.26748v1)

Gong and Li's Proposition B.13 gives, for three full-rank rows and their auxiliary parameter $h=2$, the normalized upper count $1920c^3(3+2\log(4c))\log\eta$ above their step-size threshold. In the high-precision regime where $\eta=1/\varepsilon$ satisfies that threshold, the present upper count is $O(c^2\log(1/\varepsilon))$, with further improvement near $H=c$. Wen, Wen and Teng give the fixed-sample polylogarithmic dependence, including logarithmic dependence at three observations. Their transition-time lower target depends on $\eta$. Crawshaw and Liu's large-step upper analysis concerns planar data. The supplied setup includes rank-three triples and permits every positive public constant step. All guarantees here use exact real arithmetic and an exact empirical-loss test. [Gong and Li, preprint, Proposition B.13](https://arxiv.org/html/2610.06675v1#A2.SS4) · [Wen, Wen and Teng, preprint, Theorem 1 and Corollaries 2–3](https://arxiv.org/html/2610.01459v1) · [Crawshaw and Liu, COLT 2026, §§2–3](https://proceedings.mlr.press/v336/crawshaw26a.html)
