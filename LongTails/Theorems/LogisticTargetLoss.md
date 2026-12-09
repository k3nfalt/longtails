# Upper bound for reaching a target logistic loss

For signed examples $z_1,\ldots,z_n$, the objective is the mean of $\log(1+\exp(-\langle w,z_i\rangle))$. Let $R$ be the exact maximum row norm and $\gamma>0$ the exact unit-sphere separating margin. Start full-batch GD at zero. The step is one positive constant chosen from $n,R,\gamma,\varepsilon$ before seeing the rows. Each call returns the full gradient and the bit for loss at most $\varepsilon$. The method freezes at a successful query and returns its current iterate. After $U$ calls the output includes the update from the last call. [Theorem](LogisticTargetLoss.lean) · [Setup](../Setups/LogisticTargetLoss.lean) · [Step selector](../Algorithms/LogisticTargetLoss.lean)

Let $\kappa=(R/\gamma)^2$, $H=1/\sqrt\varepsilon$, $L=\log H$, $G=2^{91}L$, $\Delta=\log2-\varepsilon$, $Q=\log(2/\varepsilon)/\varepsilon$ and $M=\min(n,Q)$. Assume $n\ge5$, $\kappa\ge64$, and $0<\varepsilon<\log2$. The rows below are in the same order as the paired lower bound. Write $U_h=\lceil2144\kappa H\rceil$ and $\eta_h=H/R^2$.

| Accuracy and sample regime | Condition on $\kappa$ | Full-gradient calls and step |
|---|---|---|
| $H\le n$ | All | Low-accuracy formula below |
| $G\le n<H$ | $\kappa<G$ | $U_r,\eta_r$ |
| $G\le n<H$ | $G\le\kappa<\min(L^3,H)$ | $U_h,\eta_h$ |
| $G\le n<H$ | $\max(G,L^3)\le\kappa<H$ | $U_h,\eta_h$ |
| $G\le n<H$ | $H\le\kappa$ | $U_h,\eta_h$ |
| $n<H$, $n<G$ | $\kappa\le n$ | $U_r,\eta_r$ |
| $n<H$, $n<G$ | $n<\kappa<H$ | $U_s,\eta_s$ |
| $n<H$, $n<G$ | $H\le\kappa$ | $U_h,\eta_h$ |

For $H\le n$ and $\Delta\le1/32$ take $U=\lceil1024\kappa\Delta\rceil$ and $\eta=1/(8R^2)$. For $\Delta>1/32$ take $U=\lceil2144\kappa M\rceil$, with $\eta=n/R^2$ when $n\le Q$ and $\eta=2\log(2/\varepsilon)/R^2$ otherwise.

**Rank budget and step.** Let $d=\max(0,\lfloor\kappa-1/(512n\kappa)\rfloor-2)$, $J=1+\lfloor\log(16\kappa)/\log 2\rfloor$, and $K=1+\lfloor\log(16\kappa\max(n,1/\varepsilon))/\log 2\rfloor$. Then

$$U_r=\lceil16n\kappa\rceil+2J\sum_{i=0}^{d}\binom K i+2.$$

Set $a=1/[4096n\kappa(\kappa+8)]$, $m=\min(1/2,n\varepsilon/2)$ and $\theta=am/(nU_r)$. The step is $\eta_r=(n/R^2)\max(2/m,1/(\theta a m))$. The sum includes both endpoints and $\binom K i=0$ for $i>K$. [Rank count and step](../Algorithms/SeparableLogisticBinomialRate.lean)

**Sample budget and step.** Set $g=\gamma/(2R)$, $m=\min(1/2,n\varepsilon/2)$, $A=2n/g^2$, $b=\min(1/2,g^2n/4)$, $K=1+\lfloor\log(A/m)/\log(1+g^2/2)\rfloor$, and $J=1+\lfloor A/b\rfloor$. Then

$$U_s=1+2J(K+1)^{n-2}.$$

Set $\theta=\min(g^2m/(8n),g^2m^2/(4AnU_s))$. The step is $\eta_s=(n/R^2)\max(2/m,4/(\theta g^2m))$. [Sample count and scale](../Algorithms/SeparableLogisticLossGD.lean) · [Finite horizon](../Proofs/SeparableLogisticFiniteHorizon.lean)

At low accuracy the budget is at most $2^{17}(1+\kappa\Delta M)$. Write $P=9\log2+\log n+\log\kappa+\log(1+L)$. The rank count gives $U_r\le\exp((\kappa+4)P)$, and the sample count gives $U_s\le\exp((2n+4)P)$. On the middle row $G\le\kappa<\min(L^3,H)$, the scalar budget is at most $\exp(2\kappa+10)$. On the cubic and large-$\kappa$ rows it is at most $2145\kappa H$. The paired lower bound matches the order on the low, cubic and two large-$\kappa$ rows. The row-span argument transfers all iterate losses and the exact margin and radius to $\mathbb R^n$. [Derivations](../Proofs/LogisticTargetTable.lean) · [Row-span representation](../Proofs/LogisticTargetSpan.lean) · [Paired lower bound](LogisticTargetLossLowerBound.md)

Musat and Boumal, Corollary 4.2 and Appendix A, yield the generic binary rate $O(\kappa\max(n,H))$. Their Section 5 also studies steps that may depend on the dataset. Gong and Li, Section 2, give a large-step estimate using a hierarchy controlled by rank and margin. Here the near-initial-loss estimate tracks the vanishing gap $\Delta$, and the rank and sample counts give explicit public steps when the scalar bound grows exponentially in $L$. The counts and trajectories are developed in the source PRs. The contribution here is one parameter-only step rule, proved for the same setup as the lower bound, with finite constants and endpoints for every row. [Musat and Boumal](https://arxiv.org/html/2610.26748v1) · [Gong and Li](https://arxiv.org/html/2610.06675v1) · [PR 298](https://github.com/k3nfalt/longtails/pull/298) · [PR 299](https://github.com/k3nfalt/longtails/pull/299) · [PR 302](https://github.com/k3nfalt/longtails/pull/302)
