# The margin-limited polylogarithmic exponent of constant-step GD on separable logistic loss

This note accompanies the lower bound in [SeparableLogisticLossGDStaircaseLowerBound.lean](SeparableLogisticLossGDStaircaseLowerBound.lean). It is a contribution to the question studied in [PR #298](https://github.com/k3nfalt/longtails/pull/298): the minimax number of gradient queries of constant-step gradient descent on separable logistic regression as a function of the sample size, the margin and the target loss. It is a **lower bound only** and a **partial** closure of the gaps left by that PR; what it settles and what stays open is stated explicitly below.

## Setup

The setup is the file [Setups/SeparableLogisticLossGD.lean](../Setups/SeparableLogisticLossGD.lean), byte-identical to the setup of PR #298 (that PR is not part of the base of this one, so the file is added here unchanged). There are $n$ labeled observations in $\mathbb R^n$; the public parameters are $n$, the exact maximum norm $R$ of the observations, the exact maximum unit-norm separating margin $\gamma>0$, and the target empirical logistic loss $0<\varepsilon<\log 2$. A query at the current iterate returns the exact full gradient and the bit "loss $\le\varepsilon$". The only allowed algorithms are gradient descent from zero with one positive step $\eta$ (which may depend on the public parameters in any way), frozen at the first successful query; the output is the final iterate and success means loss $\le\varepsilon$. Cost is the number of queries. Nothing in the setup is changed.

Write $c=(R/\gamma)^2$ and $T(n,c,\varepsilon)$ for the worst-case number of queries with the best step.

## Result

Let $L=\log\frac1{2n\varepsilon}$. For an integer $r\ge2$ put

$$
C_r(n)=r+\frac{n^2}{(n-r)^2-r},\qquad q_r=\min\{1,\;c-C_r(n)\},\qquad
M_r=\max\Big\{4,\Big\lceil\frac{4c}{n-r}\Big\rceil\Big\},\qquad
m_r=\Big\lfloor \frac{L}{100\,M_r\,r\,\log(2^{22}\,r\,c/q_r)}\Big\rfloor-1 .
$$

**Theorem (formalized as `result : NonConvergence spec budget`).** For every valid parameter choice, every positive step $\eta$ and every budget

$$
b\ \le\ \max\Big\{\,m_r^{\,r-1}\ :\ r\ge2,\quad r\le n-r,\quad C_r(n)<c\Big\},
$$

there is a dataset with exactly the public radius and margin on which GD with step $\eta$ still has loss $>\varepsilon$ after $b$ queries. The dataset depends on the public parameters, $\eta$ and the depth $r$, but not on any seed. The Lean budget is exactly this maximum (a `Finset.sup` over $r<n$ of the gated power; it is $0$ when no $r$ is admissible, and a zero budget is a true but empty statement).

In words: **with $r$ "counter" rows one forces $\big(L/(100\,M_r\,r\log(2^{22}rc/q_r))\big)^{r-1}$ queries as soon as $c$ exceeds the finite-sample threshold $C_r(n)=r+1+O(r/n)$**. For $c\le n-r$ the factor is $M_r=4$; for $c>n-r$ each level additionally loses the factor $c/(n-r)$. When the gates of $r=\lceil c\rceil-2$ hold, the exponent of $\log(1/\varepsilon)$ is $\lceil c\rceil-3$; the maximum may be attained at a smaller $r$.

Non-vacuity. For $c=3.5$, $n=258$: $r=2$, $C_2=3.0157$, $q_2=0.484$, and $400\cdot2\cdot\log(2^{22}\cdot2\cdot3.5/q_2)\approx14336$, so the budget is $\lfloor L/14336\rfloor-1$; it is $\ge2$ once $L\ge43008$ and then grows linearly in $\log(1/\varepsilon)$. The gates also hold for small samples, e.g. $c=3.5$, $n=40$ ($C_2=3.11$) or $c=11$, $n=13$ ($C_2=3.42$). Beyond $c\le n-r$: for $n=12$, $c=40$ the depth $r=5$ is admissible ($C_5=8.27$, $M_5=23$), giving a bound of order $(L/2.4\cdot10^5)^4$, where the general-depth bound of PR #298 (which needs $24r^2\le c$) gives depth $0$. For $c=4.5$, $n=387$ ($r=3$, $C_3=4.016$) the budget grows like $(L/22292)^2$, and for $c=7$, $n=200$ ($r=5$, $C_5=6.05$) like $(L/37716)^4$. The constants are explicit but large; the statement is about high precision. A script that builds the actual instances and runs exact GD in high-precision arithmetic on the large-step branch (hitting times $7,11,19$ for schedule lengths $4,8,16$ at $r=2$, $c=3.5$; unchanged when the step is multiplied by up to $10^{40}$) was used as a sanity check during development and is not part of the repository; depth $r\ge3$ and the small- and moderate-step branches rest on the Lean proof alone.

## What is new, and what is not

*Known before.* Wen, Wen and Teng ([arXiv:2610.01459v1](https://arxiv.org/abs/2610.01459), Theorem 1, Corollaries 2–3) prove $\Theta_{n,\gamma}((\log\eta)^{\min(n,d)-2})$ for the transition time as $\eta\to\infty$ when $\gamma\le\gamma_n$ is small — the *sample-limited* end, with non-explicit dependence on $(n,\gamma)$; their lower construction (Proposition 13) already uses active rows plus copied auxiliary samples that cancel the first step, and the device of identical helper rows used here is theirs. Gong and Li ([arXiv:2610.06675v1](https://arxiv.org/abs/2610.06675), Theorem 2.2, Proposition B.13) prove upper bounds whose exponent is capped by the margin, $\min\{\mathrm{rank},\lfloor c+(c-1)/(h-1)\rfloor\}-2$ with $h=\lceil\ln 16c\rceil$, prove no lower bounds, and state that the optimality of this exponent is open.

[PR #298](https://github.com/k3nfalt/longtails/pull/298) (open, unmerged, its verification not finished and its head still moving when this note was written; statements below refer to commit `528a6d05`; a later commit `e2772a60` adds accuracy-independent upper bounds for small samples and does not touch the files shared with this pull request) proves: (i) the upper budget $16nc+2J_0\sum_{i\le d}\binom{K_0}{i}+2$ with $d=\lfloor c-\tfrac1{512nc}\rfloor-2$, $J_0\approx\log_2 16c$, $K_0\approx\log_2(16c\max\{n,1/\varepsilon\})$ (the binomial branch of its upper theorem `SeparableLogisticLossGD`, proof module `SeparableLogisticBinomialHitting`); (ii) a depth lower bound $(L/(400r\log(2^{22}rc)))^{r-1}$ that needs $24r^2\le c$, i.e. exponent about $\sqrt{c/24}$; and, in a commit made while this work was in progress, (iii) matching upper and lower bounds $\Theta(n+L+\dots+(L/\log(4/q))^{r-1})$, $q=\max\{\varepsilon,c-C_r(n)\}$, with universal constants, for $n\ge10^6$ and $c\le 6$ (that is, $r\le4$), with the same thresholds $C_r(n)$.

*New here.* The lower half of the law (iii) at **every** depth $r$ and every sample size with $r\le n-r$: a bound of the shape $(L/(K r\log(Krc/q_r)))^{r-1}$ starting exactly at $c>C_r(n)$, valid for every step. Relative to (ii) the margin requirement drops from $c\ge24r^2$ to $c>C_r(n)=r+1+O(r/n)$, so for $c>6$ the lower exponent rises from $\approx\sqrt{c/24}$ to $\lceil c\rceil-3$ (when the gates hold). For $r\le4$, $n\ge10^6$ this theorem reproduces the lower bounds of (iii) only up to the constants $400r$ and $2^{22}rc$ and without their lower-order terms, and claims nothing new there. At depth $r=2$ PR #298 also already has lower bounds starting at $C_2(n)$ for smaller samples (for $n\ge4$ and $3\le c\le16/5$, and $\lfloor(n+L)/2^{19}\rfloor$ for $n\ge128$ and $16/5\le c\le10$), so at $r=2$ this theorem is new only outside those ranges. The new content is $r=3,4$ with $n<10^6$ and all $r\ge5$.

*Consequences, combined with the upper bound (i) of PR #298 (which is not re-proved here).*

- For $c>C_r(n)$ with $r=\lceil c\rceil-2\le n/2$, the exponent of $\log(1/\varepsilon)$ in $T$ is exactly $\lceil c\rceil-3$: the upper exponent $d=\lfloor c-\tfrac1{512nc}\rfloor-2$ equals $r-1$ there.
- More precisely, for $c\le n-r$, $\big(L/(400\,r\log(2^{22}rc/q_r))\big)^{r-1}\lesssim T\lesssim 16nc+2\log_2(16c)\,(eK_0/(r-1))^{r-1}$. This is **not** a $\Theta$ with universal constants when $c$ grows. The per-level loss $\log(2^{22}rc/q_r)$ has two sources: $\log(1/q_r)$, which is genuine near the threshold (it appears on both sides of the law (iii) for $r\le4$), and $\log(rc)$, which comes from the symmetric coupling $a=q/(4c(r-1))$ of the counters in this construction and is not known to be necessary. Removing the $\log(rc)$, or proving an upper bound with it, is the precise open gap at the level of the base.
- $C_r(n)$ is proved to be the exact location of the jump only for $r\le4$, $n\ge10^6$ (by (iii)). For $r\ge5$ the upper exponent of (i) jumps at about $r+1+\tfrac1{512nc}$ and the lower bound here starts at $C_r(n)$; for $c$ between the two the exponent is undetermined by one.
- Relative to the published upper bound of Gong and Li the statement is weaker: their exponent cap $\lfloor c+(c-1)/(h-1)\rfloor-2$ can exceed $\lceil c\rceil-3$ (e.g. it is $2$ for $c\in(3.25,4)$), so against published work alone this theorem shows that the margin cap is real and correct up to that slack, not that it is exact.

No $\Omega(cn)$ term is proved here; PR #298 has one.

## Construction and proof

Normalize $R=1$, $g=\gamma/R$, $B=\eta R^2/n$. The instance has $r$ *counter* rows $y_i=g\,u+v_i$ with Gram matrix $1$ on the diagonal and $-a$ off the diagonal, row sum $s=1-(r-1)a$, and $N=n-r$ identical *helper* rows $h=g\,u-\sum_i t_iv_i$ chosen so that $N\langle h,y_i\rangle=2z_i-s$: after the first GD step (all sigmoids equal $\tfrac12$) the counters sit at prescribed heights $z_i$ and the helpers at height $\ge Ng^2/2$. PR #298's general-depth construction uses one helper and $r\,s=\tfrac14$, which forces $c\ge24r^2$. Here $s=1-q/(4c)$ (near-orthonormal counters, $a=q/(4c(r-1))$, heights at most $q/(64c)$), and the exact identity

$$
\|h\|^2=g^2+\frac{r\,(g^2+(s-2\bar z)/N)^2}{s-rg^2}+(1+a)\sum_i e_i^2
$$

($\bar z$ the mean height, $e_i$ the centered heights) shows $\|h\|\le1$ as soon as $c\ge C_r(n)+q$: at $a=0$, $z=0$ the condition $g^2+r(g^2+1/N)^2/(1-rg^2)\le1$ is exactly $c\ge r+n^2/(N^2-r)=C_r(n)$, and the slack $q/c$ pays for the coupling and the heights. As $N\to\infty$ the condition becomes $c\ge r+1$. Margin and radius are exact: $u$ has inner product $g$ with every row, $g\,u$ is a convex combination of the rows, and $\|y_i\|=1$. [Helper geometry](../Proofs/SeparableLogisticCopiedHelper.lean) · [Data, exact margin and radius](../Proofs/SeparableLogisticCopiedData.lean) · [Parameter inequalities](../Proofs/SeparableLogisticStaircaseScale.lean)

*Large steps* ($B\ge Q^8$, $Q=(2^{22}rc/q)^{4r(m+1)}$). The counter scores follow the firing recursion of PR #298: a backward-constructed nested schedule of length $\ge m^{r-1}$ in which exactly one counter has a non-negligible sigmoid at every step, so the loss stays above $\varepsilon$. That machinery (firing map, reverse path, schedule, shadowing with cumulative errors) is generic in the coupling $a$ and is reused unchanged. What is re-proved is that $N$ helpers stay inert: their common score is bounded below along the trajectory by a projection invariant, so their total push on a counter is at most $e^{-BV}$. [Witness and horizon](../Proofs/SeparableLogisticCopiedWitness.lean)

*Small and moderate steps* ($B<Q^8$). PR #298's moderate-step instance for this machinery needs $\gamma/R\le\tfrac18$ and cannot be used near $c=r+1$. Here the same frame is used with all counter heights equal to $\theta$, which makes the dynamics two-dimensional: $x_{t+1}=x_t+s\,\sigma(-Bx_t)-(s-2\theta)\,\sigma(-Bk_t)$ for the counters and a companion recursion for the helper height $k_t$. For $B\le11M\log Q$ take $\theta=0$: regardless of the helpers, $e^{Bx_t}\le1+Be^B+3Bt$. For larger $B$ take $\theta=\log(1+B)/B$: a monotone potential $s\,k_t+c_1x_t$ keeps $k_t\ge x_t$, hence $x_t$ is nondecreasing and $e^{Bx_t}\le1+B+3Bt$. In both cases the loss exceeds $\varepsilon$ for $Q$ steps provided $n\varepsilon\,Q^{25M}<1$. The helpers start at height at least $Ng^2/2$, so the switch between the two cases is at $B\approx 11M\log Q$ with $M\,Ng^2\ge4$; this is where the factor $M_r$ enters. This branch needs $r\le n-r$. [Moderate steps](../Proofs/SeparableLogisticCopiedModerate.lean) · [Case split and count](../Proofs/SeparableLogisticStaircaseBudget.lean)

## Files

New: the theorem and this note; `Proofs/SeparableLogisticCopiedHelper.lean`, `CopiedData`, `CopiedWitness`, `CopiedModerate`, `StaircaseScale`, `StaircaseBudget`. Copied unchanged from PR #298 (same paths; contents identical at its commits `8cc85e9c`, `528a6d05` and `e2772a60`, so the two pull requests merge without conflict unless PR #298 later edits these files): the setup, and `Proofs/SeparableLogistic{Comparator, Mass, Trajectory, Normalization, Instances, Execution, Firing, Schedule, ReversePath, Shadow, ShadowScale, Helper, SimplexParameters, HelperInvariant, SimplexFrame}.lean`. No dependency is added.

## Scope and limitations

This is a lower bound only, and it does not complete the tight characterization of the setup. Together with the upper bound (i) it fixes the exponent of $\log(1/\varepsilon)$ for $C_r(n)<c$ at every depth $r\le n/2$, and gives the lower half of the threshold law at every depth. Still open, to our knowledge:

- a matching upper bound of the shape $(L/\log(1/q_r))^{r-1}$ with the threshold $C_r(n)$ for $r\ge5$ (PR #298 has it for $r\le4$, $n\ge10^6$), and the removal of the $\log(rc)$ per-level loss on one of the two sides;
- the few-sample regime: for $n/2\lesssim c\lesssim n^2$ the exponent is now known to lie between $\min\{\lceil c\rceil-3,\lfloor n/2\rfloor-1\}$ (this theorem) and $\min\{n,\lfloor c\rfloor\}-2$ (PR #298), but the depths $n/2<r<n$ are not reached here (the gate $r\le n-r$ comes from the geometry lemma and the moderate-step branch, and the threshold $C_r(n)$ itself degenerates as $(n-r)^2\to r$), and the per-level factor $c/(n-r)$ for $c>n-r$ is a limitation of the small-step branch that is not known to be necessary; for fixed $n\ge4$ and $c\ge24(n-1)^2$ the exponent $n-2$ is known from PR #298 but the dependence on $c$ is polynomially uncertain;
- the many-sample moderate-margin band of PR #298 (constants in the exponent of $cH\exp(-\Theta(\log^{3/2}H/\sqrt c))$).

The bound is non-zero only when $2n\varepsilon\,(2^{22}rc/q_r)^{200M_rr}\le1$, uses duplicate rows (allowed by the setup), and its constants are far from sharp.
