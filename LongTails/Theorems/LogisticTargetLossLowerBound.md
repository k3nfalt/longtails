# Lower bound for reaching a target logistic loss

Fix $n\ge5$, a dimension $d\ge n$, exact radius $R$, exact positive margin $\gamma$, $\kappa=(R/\gamma)^2\ge64$ and $0<\varepsilon<\log2$. For **every** positive constant step and every integer budget $0\le b\le D$, there is a separable dataset in $\mathbb R^d$ with these public parameters on which every GD iterate through update $b$ has empirical logistic loss greater than $\varepsilon$. The dataset can depend on the step and the budget. GD starts at zero and each full-gradient call reports the threshold bit at its query point. Freezing a successful iterate makes this a first-hit statement even when the unstopped loss oscillates. Thus the minimax first-hit time satisfies $T\ge D+1$. [Theorem](LogisticTargetLossLowerBound.lean) · [Setup](../Setups/SeparableLogisticLossGD.lean) · [Dimension reduction](../Proofs/SeparableLogisticDimension.lean) · [GD execution and first-hit equivalence](../Proofs/LogisticTargetComplexity.lean)

This table gives the original integer budgets. For the sharper bounds in the paper see the [refined lower theorem](LogisticTargetLossRefinedLowerBound.lean), the [refined upper theorem](LogisticTargetLossRefined.lean) and [their comparison](../Proofs/LogisticTargetTable.lean#L21-L29).

Let $H=1/\sqrt\varepsilon$, $L=\log H$, $G=2^{91}L$, $\Delta=\log2-\varepsilon$ and $M=\min(n,\log(2/\varepsilon)/\varepsilon)$. In each row $D$ is the floor of the displayed real number.

| Public parameters | Quantity rounded down |
|---|---|
| $H\le n$ | $\kappa\Delta M/2^{42}$ |
| $G\le n<H$, $\kappa<G$ | $\exp(\kappa/2^{94})/2^{18000}$ |
| $G\le n<H$, $G\le\kappa<\min(L^3,H)$ | $\exp(\kappa^{1/3}/2)/2^{18000}$ |
| $G\le n<H$, $\max(G,L^3)\le\kappa<H$ | $\kappa H/(2^{18000}\exp(3\cdot2^{42}))$ |
| $G\le n<H$, $H\le\kappa$ | $\kappa H/\exp(10^{34})$ |
| $n<H$, $n<G$, $\kappa\le n$ | $\exp(\kappa/2^{94})/2^{18000}$ |
| $n<H$, $n<G$, $n<\kappa<H$ | $\exp(n/2^{94})/2^{18000}$ |
| $n<H$, $n<G$, $H\le\kappa$ | $\kappa H/\exp(10^{34})$ |

Retargeting a hard dataset to an intermediate accuracy keeps its exact radius, exact margin and the candidate step. The available horizon then gives the exponential lower bounds. In the middle row $L>\kappa^{1/3}$ yields the cube-root exponent. At $\kappa=L^3$, the attenuation factor is bounded by a numerical constant, giving the full linear dependence on $\kappa H$ at the endpoint. At low accuracy one also uses $T\ge1$, yielding $(1+\kappa\Delta M)/2^{43}\le T$ up to the initial loss. [Retargeting](../Proofs/LogisticTargetExponential.lean) · [Cubic endpoint](../Proofs/LogisticTargetCubic.lean) · [All comparisons](../Proofs/LogisticTargetTable.lean)

## How the refined lower bound works

Write $h=\eta R^2$. A distinct normalized example with sample fraction $\mu$, score $f$ and normalized row $v$ contributes $h\mu v/(1+e^f)$ to the normalized update. Its inner product with each other row tells us how that score changes. The proof uses four families.

- **A rare example.** Give the two common rows equal counts. Equal transverse lengths cancel, so only two scores evolve. This bounds both the initial loss decrease and the time to a small target for $h\le H$. Halving one transverse length produces an oscillation. A single estimate then shows how a high rare score forces a low common score, both for separation and for target loss. [Balanced rows](../Proofs/SeparableLogisticBalancedRows.lean) · [Shared estimate](../Proofs/TunedSeparatorDynamics.lean) · [Rare fraction](../Proofs/SeparableLogisticMultiplicities.lean) · [Loss bound](../Proofs/SeparableLogisticRareHorizon.lean)
- **A weighted cycle.** Undo one update at a time. The first visit to a neighbor already returns part of the score to the current row. A longer sequence starting there can therefore be repeated. Uniform weights cover rows 2 and 6 and give the exponential order in row 3. Alternating strong and weak edges adds the dependence on $\kappa/n$ in row 7. [Visit order](../Proofs/LogisticWordPath.lean) · [Uniform weights](../Proofs/LogisticWordBudget.lean) · [Alternating weights](../Proofs/LogisticWordPairs.lean)
- **A two-step return.** For $n<H\le\kappa$, three rows produce long runs of small updates. Two updates bring the slow coordinate back down. Each successive crossing narrows the interval of possible values of one parameter. A single value in the last interval works throughout. Orthogonal padding gives the exact sample size and margin. [Three rows](../Proofs/SeparableLogisticThreeRows.lean) · [Crossing](../Proofs/SeparableLogisticPairRuns/Crossing.lean) · [Padding and budget](../Proofs/LogisticTargetLarge.lean)
- **A chain of pairs.** Each level divides the update scale by eight. The total coefficient is of order $\kappa h$ and the last scale is of order $h/H$. Comparing the totals at successive levels and controlling the sum of the $3/2$ powers forces order $\kappa H$ updates in row 4. This argument also gives the stronger explicit $e^{L/2}$ bound in row 3. [Geometry](../Proofs/SeparableLogisticRelayGeometry.lean) · [Cut potential](../Proofs/SeparableLogisticCutBudget.lean) · [Length](../Proofs/SeparableLogisticFractionalDuration.lean) · [Starting from zero](../Proofs/SeparableLogisticCalibratedOrbit.lean)

Wen, Wen and Teng analyze transition time as the step grows for a fixed sample size. Crawshaw and Liu analyze the low-dimensional large-step setting. Musat and Boumal, Appendix E, construct a three-dimensional counterexample to a uniform transition-time bound. The quantifiers here fix a target loss, then cover every positive public step and every budget through the stated floor. The lower bounds are method-specific. The original upper and lower bounds match in order in four rows. The refined bounds also match up to constant factors in $\log T$ in the other four. The common threshold, the endpoint comparisons and their reduction to a single minimax statement are derived here from the source branches. [Wen, Wen and Teng](https://arxiv.org/abs/2610.01459) · [Crawshaw and Liu](https://proceedings.mlr.press/v336/crawshaw26a.html) · [Musat and Boumal](https://arxiv.org/html/2610.26748v1) · [Paired upper bound](LogisticTargetLoss.md)
