# Lower bound for reaching a target logistic loss

Fix $n\ge5$, exact radius $R$, exact positive margin $\gamma$, $\kappa=(R/\gamma)^2\ge64$ and $0<\varepsilon<\log2$. For **every** positive constant step and every integer budget $0\le b\le D$, there is a separable dataset with these public parameters on which every GD iterate through update $b$ has empirical logistic loss greater than $\varepsilon$. The dataset can depend on the step and the budget. GD starts at zero and each full-gradient call reports the threshold bit at its query point. Freezing a successful iterate makes this a first-hit statement even when the unstopped loss oscillates. Thus the minimax first-hit time satisfies $T\ge D+1$. [Theorem](LogisticTargetLossLowerBound.lean) · [Setup](../Setups/SeparableLogisticLossGD.lean) · [GD execution and first-hit equivalence](../Proofs/LogisticTargetComplexity.lean)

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

For $H\le\kappa$ the thermal construction covers $\kappa\le H^3$. For $\kappa>H^3$ and $H>10^{201}$ the proof pads a three-row example to the specified parameters. It selects continuous shooting parameters so that the end of each block is the start of the next. Residuals point inward on the corresponding opposing faces of a finite-dimensional box. Brouwer's theorem applied to the clipped residual map gives one common zero and hence one dataset realizing the whole trajectory. The repository preproves this box result by reducing the cube to a simplex. A finite closed-cover lemma on the simplex follows from Sperner parity and a shrinking-mesh limit. Its formalization is adapted from the pinned Atlas source and imports mathlib. [Simplex cover proof](../Proofs/SimplexCover.lean) · [Atlas source and attribution](https://github.com/facebookresearch/atlas-lean/blob/5cf485caafa7e15346bbd096a9e81dccd67aeee9/MathlibExt/Analysis/Convex/KKM.lean). [Large-$\kappa$ proof](../Proofs/LogisticTargetLarge.lean) · [Block matching](../Proofs/SeparableLogisticFourPoint/FiniteBlockShooting.lean) · [Box lemma](../Proofs/SeparableLogisticFourPoint/FourBox.lean)

Wen, Wen and Teng analyze transition time as the step grows for a fixed sample size. Crawshaw and Liu analyze the low-dimensional large-step setting. Musat and Boumal, Appendix E, construct a three-dimensional counterexample to a uniform transition-time bound. The quantifiers here fix a target loss, then cover every positive public step and every budget through the stated floor. The lower bounds are method-specific. The paired upper bound matches four rows in order, and the other rows retain gaps in their exponents. The common threshold, the endpoint comparisons and their reduction to a single minimax statement are derived here from the source branches. [Wen, Wen and Teng](https://arxiv.org/abs/2610.01459) · [Crawshaw and Liu](https://proceedings.mlr.press/v336/crawshaw26a.html) · [Musat and Boumal](https://arxiv.org/html/2610.26748v1) · [Paired upper bound](LogisticTargetLoss.md)
