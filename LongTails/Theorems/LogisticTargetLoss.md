# Upper bound for reaching a target logistic loss

For signed examples $z_1,\ldots,z_n$, the objective is the mean of $\log(1+\exp(-\langle w,z_i\rangle))$. Let $R$ be the exact maximum row norm and $\gamma>0$ the exact unit-sphere separating margin. Start full-batch GD at zero. The step is one positive constant chosen from $n,R,\gamma,\varepsilon$ before seeing the rows. Each call returns the full gradient and the bit for loss at most $\varepsilon$. The method freezes at a successful query and returns its current iterate. After $U$ calls the output includes the update from the last call. [Theorem](LogisticTargetLoss.lean) · [Setup](../Setups/SeparableLogisticLossGD.lean) · [Step selector](LogisticTargetLoss.lean#L32)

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

For $H\le n$ use $U=\lceil 2^{17}\kappa\Delta M\rceil$. If $\Delta\le1/32$, the step $1/(8R^2)$ already succeeds by $\lceil256\kappa\Delta\rceil$. Otherwise the step is $n/R^2$ for $n\le Q$ and $2\log(2/\varepsilon)/R^2$ for $n>Q$, with success by $\lceil2144\kappa M\rceil$. Both counts are at most $U$ since $M\ge1$ and the second case has $\Delta>1/32$. [Distance and descent](../Proofs/LogisticTargetDistance.lean)

Write $P=\log(512n\kappa(1+L))=9\log2+\log n+\log\kappa+\log(1+L)$. The rank rows use $U_r=\lfloor\exp((\kappa+4)P)\rfloor$. The sample row uses $U_s=\lfloor\exp((2n+4)P)\rfloor$. The smaller integer counts $C_r,C_s$ below determine the steps. Once an iterate hits the target, it stays fixed for the remaining calls. [Integer count estimates](../Proofs/LogisticTargetCounting.lean) · [Stopped iteration](../Proofs/LogisticTargetUpper.lean)

Both steps rest on one count. Put $m=n\varepsilon/2$. If the first $N$ iterates all miss the target, the weights satisfy $\sum_ts_t\le2n\kappa$ with every $s_t\ge m$, and at most $4n\kappa$ of these iterates misclassify a row. The other iterates get distinct labels, and the number of labels is bounded.

**Rank step.** Let $K=1+\lfloor\log_2(4\kappa/\varepsilon)\rfloor$. A label is a string of $K$ bits with at most $\lfloor\kappa\rfloor+1$ ones, so

$$C_r=\lceil4n\kappa\rceil+\sum_{i=0}^{\lfloor\kappa\rfloor+1}\binom K i+1,\qquad \eta_r=\frac{32\kappa C_r}{\varepsilon^2R^2}.$$

**Sample step.** Let $K=1+\lfloor\log(4\kappa/\varepsilon)/\log(1+\tfrac1{2\kappa})\rfloor$. A label records for each row one of $K+1$ values, so

$$C_s=(\lfloor4n\kappa\rfloor+1)(K+1)^n,\qquad \eta_s=\frac{256\kappa^3C_s}{\varepsilon^3R^2}.$$

[Counts and steps](../Algorithms/LogisticTargetLoss.lean) · [Labels](../Proofs/LogisticTargetMisses.lean)

At low accuracy the budget is at most $2^{17}(1+\kappa\Delta M)$. On the middle row $G\le\kappa<\min(L^3,H)$ the budget satisfies $U_h\le\exp(2L+10)$, since $\kappa<H=e^L$. On the cubic and large-$\kappa$ rows it is at most $2145\kappa H$. The paired lower bound matches the order on the low, cubic and two large-$\kappa$ rows. The row-span argument transfers all iterate losses and the exact margin and radius to $\mathbb R^n$. [Derivations](../Proofs/LogisticTargetTable.lean) · [Row-span representation](../Proofs/LogisticTargetSpan.lean) · [Paired lower bound](LogisticTargetLossLowerBound.md)

On the middle row the two theorems give $\exp(L/2)\le T\le\exp(2L+10)$, so $T=\exp(\Theta(L))$. In the other exponential rows the factor $P$ occurs inside the upper exponent. A constant or polylogarithmic ratio $U/(D+1)$ throughout all eight rows remains unproved.

Musat and Boumal, Corollary 4.2 and Appendix A, yield the generic binary rate $O(\kappa\max(n,H))$. This also implies the middle-row upper bound $\exp(O(L))$ because $n<H$ and $\kappa<H$. Their Section 5 also studies steps that may depend on the dataset. Gong and Li, Section 2, give a large-step estimate using a hierarchy controlled by rank and margin. Here the near-initial-loss estimate tracks the vanishing gap $\Delta$, and the rank and sample counts give explicit public steps when the scalar bound grows exponentially in $L$. The counts and trajectories are developed in the source PRs. The contribution here is one parameter-only step rule, proved for the same setup as the lower bound, with finite constants and endpoints for every row. [Musat and Boumal](https://arxiv.org/html/2610.26748v1) · [Gong and Li](https://arxiv.org/html/2610.06675v1) · [PR 298](https://github.com/k3nfalt/longtails/pull/298) · [PR 299](https://github.com/k3nfalt/longtails/pull/299) · [PR 302](https://github.com/k3nfalt/longtails/pull/302)
