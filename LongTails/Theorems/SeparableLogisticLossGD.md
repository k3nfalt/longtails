# Oracle complexity of constant-step GD on separable logistic loss

The algorithm receives the sample count $n$, maximum row norm $R$, maximum separating margin $\gamma>0$, and accuracy $0<\varepsilon<\log 2$. For signed rows $z_i=y_ix_i\in\mathbb R^n$, the objective is $F(w)=n^{-1}\sum_i\log(1+\exp(-\langle w,z_i\rangle))$. Both $R$ and $\gamma$ are exact. Each full-batch call returns the gradient and the truth value of $F(w)\le\varepsilon$. GD starts at zero, uses one positive step chosen from the four public parameters, and freezes on success. The output is the final iterate. The last update can enter the target without needing a further call. The initial loss is exactly $\log 2$, so zero calls suffice for every target at or above that value. [Setup and allowed update](../Setups/SeparableLogisticLossGD.lean) · [Step selection](../Algorithms/SeparableLogisticPrecisionRates.lean) · [Upper theorem and budget](SeparableLogisticLossGD.lean)

## When the call counts match up to polylogarithmic factors

Write $c=(R/\gamma)^2$ and let $T$ be the minimum, over positive parameter-only constant steps, of the worst-case number of full-gradient calls. In the family $c=n^{1+a}$ and $n\varepsilon=n^{-\kappa n}$ with fixed $a,\kappa>0$, there is a multiplicative-polylogarithmic match throughout $0<\kappa\le a-2$, including the boundary. For example, **$c=n^4$ and $\varepsilon=n^{-n-1}$** give
$$
\Omega(n^{n/2-5})\ \le T\le\ O(n^{n/2+9/2}).
$$
The earlier scalar upper horizon $O(c/\sqrt\varepsilon)$ gives the displayed upper count. The ratio is polynomial in $n$, and $\log(1/\varepsilon)=(n+1)\log n$. The polynomial degree in the comparison can depend on the fixed exponents. [Scalar horizon in the upper budget](SeparableLogisticLossGD.lean) · [Finite ratio for the two public budgets](../Proofs/SeparableLogisticReflectingPairs/Comparison.lean) · [Hard instances and exact cost](SeparableLogisticLossGDLowerBound.md#reflected-transfers-and-the-call-count-ratio)

The comparison also has a finite form with no power-law assumption. Write $E=n\varepsilon$, $\delta=\sqrt E$, $d=\lfloor[n-\lceil2n/\sqrt c\rceil]_+/2\rfloor-1$, $r=2(d+1)$, $u=\min(1/4,\delta^{1/d})$, $e=[3r(c-1)+1]/c^2$ and $L=\log(64nc^2/\delta)$. If $d\ge1$, $c\ge16n$ and $0<E\le1/8192$, the public sufficient budget $U$ and inclusive lower budget $D$ satisfy
$$
\frac{1+U}{1+D}
 \le 2^{61}nc\,\max\!\left\{cr(1+\sqrt{e/u})^{2d},L\right\}.
$$
Indeed $\delta(1+U)\le2^{46}nc$ and the lower theorem supplies the reciprocal bound through its explicit integer floor. The factor $(1+\sqrt{e/u})^{2d}$ is at most $\exp(2d\sqrt{e/u})$. For the power laws above, $d=n/2-O(1+n^{(1-a)/2})$, $u=n^{-\kappa}(1+o(1))$, and $e=O(n^{-a})$. This gives the multiplicative comparison even at $a-\kappa=2$. More generally, the finite ratio is polylogarithmic in $1/\varepsilon$ whenever $n,c$ are polynomial in $\log(1/\varepsilon)$ and $d\sqrt{e/u}=O(\log\log(1/\varepsilon))$. [Finite-parameter estimate](../Proofs/SeparableLogisticReflectingPairs/Comparison.lean) · [Potential estimate](../Proofs/SeparableLogisticReflectingPairs/Price.lean)

## Joint dependence on margin, sample count and target loss

Take $c=(R/\gamma)^2=n^{1+a}$ and $n\varepsilon=n^{-\kappa n}$ with fixed $a,\kappa>0$. The table gives lower and upper bounds on the leading coefficient of $\log T/(n\log n)$ as $n$ grows. $T$ is the optimal worst-case number of full-gradient calls over all allowed positive constant steps. No sign or sparsity condition is imposed on the data.

| Precision at this margin | Lower coefficient | Upper coefficient | Remaining gap |
|---|---:|---:|---|
| $0<\kappa\le a-2$ | $\kappa/2$ | $\kappa/2$ | The call ratio is polynomial in $n$, hence polylogarithmic in $1/\varepsilon$. This row exists for $a>2$. |
| $\max(0,a-2)<\kappa<a$ | $\kappa/2$ | $\kappa/2$ | The call ratio is at most $\operatorname{poly}_{a,\kappa}(n)\exp(O_{a,\kappa}(n^{1-(a-\kappa)/2}))$. A polylogarithmic match is open in general. |
| $\kappa=a$ | $a/2$ | $a/2$ | The leading coefficient is determined. The available upper bound on the count ratio is $\exp(O_a(n))$. |
| $a<\kappa<2a$ | $a/2$ | $\kappa/2$ | The interval has width $(\kappa-a)/2$. |
| $\kappa\ge2a$ | $a/2$ | $a$ | A factor of two remains between the leading coefficients. |

The lower estimate comes from a chain of adjacent pairs of signed rows. The finite lower theorem gives $\log(1+D)\ge\frac12\min(a,\kappa)n\log n-O_{a,\kappa}(n)$ after substitution. The two upper estimates are the scalar horizon $O(c/\sqrt\varepsilon)$ in this regime and the product of two binomial coefficients with lower index $n$ and upper indices $n+O(\log(1/\varepsilon)+\log(nc))$ and $n+O(c)$. The inequality $\binom{n+m}{n}\le[e(1+m/n)]^n$ gives the coefficient $a$ with additive error $O_{a,\kappa}(n\log\log n)$ in the log count. For example, $c=n^2$ and $n\varepsilon=n^{-n}$ give $\log T=\frac12n\log n+O(n)$. The older two-row pairing term gave coefficient $1/5$ at this point. [Finite public lower comparison](../Proofs/SeparableLogisticAdjacentPairs/Comparison.lean) · [Construction and assumptions](SeparableLogisticLossGDLowerBound.md#hard-instances-from-adjacent-pairs) · [Finite upper count](../Proofs/SeparableLogisticIntervals/Public.lean)

The same construction can realize pairwise nonpositive signed rows. At $n^2\le c\le2n^2$ it gives the exact leading coefficient $\min(\kappa,1)/2$ for that class and for any class permitting at most $o(n)$ endpoints of positive off-diagonal entries. For the lower estimate, use $b=n$ and reserve at least four helper rows in the finite bound below. For the upper estimate, take the better of the unrestricted scalar horizon and the sign-dependent count. Each step choice uses only the public parameters. The comparison leaves room for superpolylogarithmic ratios in the counts. [All-step signed hard instance](../Proofs/SeparableLogisticAdjacentPairs/Tagged.lean) · [Sign-dependent execution bound](../Proofs/SeparableLogisticPositiveSupport/CommonStep.lean)

## The leading exponent for pairwise nonpositive signed rows

Write $c=(R/\gamma)^2$. Fix $\kappa>5/2$, take $n^2\le c\le2n^2$ and $n\varepsilon=n^{-\kappa n}$, and let $n$ grow. The entries bound $\log T/(n\log n)$, where $T$ is the optimal worst-case number of full-gradient calls for the indicated data. The step is still one positive constant chosen from the public parameters.

| Signed rows | Lower bound | Upper bound | What remains |
|---|---:|---:|---|
| $\langle z_i,z_j\rangle\le0$ for every $i\ne j$ | $1/2-O(1/n)$ | $1/2+O_\kappa(\log\log n/\log n)$ | The leading coefficient is $1/2$. The certified multiplicative gap in calls is at most $\exp(O_\kappa(n\log\log n))$. |
| All admissible rows | $1/2-O(1/n)$ | $1+O_\kappa(\log\log n/\log n)$ | A leading coefficient above $1/2$ would require a positive pairwise inner product. The general coefficient and the multiplicative-polylogarithmic comparison remain open in this band. |

For the first upper bound put $C=4c$, $m=\min(1/2,n\varepsilon/2)$, $S=2nC$, $L=\max(0,\log\max(1,S/m))$ and $J=1+\lfloor\log_2\lfloor C\rfloor\rfloor$. The parameter-only constant step in `AdaptiveData.stopped` reaches the requested loss within
$$
1+2S+\bigl(16e^2J\sqrt{C/n}\bigr)^n\frac{(n+L)^n}{n!}
$$
calls on every dataset with the sign condition. At $C\le8n^2$, a simpler upper bound on the sufficient integer count is $1+32n^3+[2^{14}(1+\log n)(1+L/n)\sqrt n]^n$. Here $L=\kappa n\log n+O(\log n)$, so $L/n$ and $J$ together contribute $O_\kappa(n\log\log n)$ to the logarithm. The second upper entry follows from the unrestricted finite-sample budget. [Execution and exact integer count](../Proofs/SeparableLogisticObtuseRates/Execution.lean) · [Finite comparison](../Proofs/SeparableLogisticObtuseRates/Comparison.lean) · [Unrestricted finite-sample estimate](../Proofs/SeparableLogisticIntervals/Horizon.lean)

For a remaining set of normalized rows $F$, the Gram system $G_F\alpha=\mathbf1$ has a nonnegative solution. An update along one row raises its own score and contributes nonpositively to the scores of the other rows. The proof charges the disappearance of row $i$ using $\alpha_i\|z_i/R\|^2$ for that particular $F$. Along any deletion order the product of these charges is at most $(e^2\sqrt{C/k})^k$ for $k$ rows. Orthogonalizing in order bounds the squared triangular coefficients and the separator coordinates together. Counting the dates with these individual charges retains the factorial $n!$. Row lengths may differ. [Product estimate](../Proofs/SeparableLogisticObtuseRates/Product.lean) · [Date count](../Proofs/SeparableLogisticObtuseRates/Dates.lean) · [Hard instances](SeparableLogisticLossGDLowerBound.md#pairwise-nonpositive-hard-instances)

Wen, Wen and Teng analyze growing-step transition times at fixed $n$, with constants depending on $n$ and the margin. Gong and Li bound transition times in terms of margin and rank. Their bounds do not identify the coefficient in this joint limit, where $n$ grows and the target is specified before the step is selected. Both October 2026 papers are preprints. [Wen, Wen and Teng, Theorem 1, Corollaries 2–3 and Appendix E](https://arxiv.org/html/2610.01459v1) · [Gong and Li, Proposition B.13](https://arxiv.org/html/2610.06675v1#A2.SS4)

## How the signs of the inner products constrain the exponent

Continue to take $n^2\le c\le2n^2$ and $n\varepsilon=n^{-\kappa n}$ for fixed $\kappa>5/2$. Let $G_{ij}=\langle z_i,z_j\rangle/R^2$, let $k$ count all rows incident to a strictly positive **off-diagonal** entry, and put $\mu=\max_{ij}(-G_{ij})_+$. Both are properties of the dataset. The proof uses a single positive constant GD step computed from $n,R,\gamma,\varepsilon$. It needs neither $k$ nor $\mu$ to choose the step or detect success. [Common step and simultaneous execution bounds](../Proofs/SeparableLogisticPositiveSupport/CommonStep.lean)

For this step let $T_D$ be the number of full-gradient calls sufficient to reach the prescribed loss on dataset $D$. The finite estimates below give
$$
\frac{\log(1+T_D)}{n\log n}\le
\frac12+\min\!\left\{\frac{5k}{n},\ \max\!\left(0,\frac12+\frac{\log\mu}{\log n}\right)\right\}
+O_\kappa\!\left(\frac{\log\log n}{\log n}\right),
$$
where the second term inside the minimum is zero at $\mu=0$. In particular, the optimal worst-case leading coefficient on the class $k\le k_n$ is exactly $1/2$ for **every** prescribed $k_n=o(n)$. The lower construction has $k=0$ and applies against every admissible step. The same upper coefficient holds for $\mu\le (\log n)^a/\sqrt n$ with arbitrary fixed $a\ge0$, even if every row belongs to a positive pair. A matching lower bound for this latter class alone remains open. On unrestricted data the known interval for the leading coefficient is still $[1/2,1]$. For a sequence to exceed $1/2$ by a fixed $\delta>0$ under this step, it needs both $k/n\ge\delta/5-o(1)$ and $\mu\ge n^{-1/2+\delta-o(1)}$. [Positive-support estimate](../Proofs/SeparableLogisticPositiveSupport/Band.lean) · [Negative-interaction estimate](../Proofs/SeparableLogisticSignedInteraction/Comparison.lean) · [Lower construction](SeparableLogisticLossGDLowerBound.md#pairwise-nonpositive-hard-instances)

Here are the two finite estimates. Write $g=\gamma/(2R)$, $m=\min(1/2,n\varepsilon/2)$, $S=2n/g^2$, and take $K=1+\max(0,\log_2(S/m))/n$. For $n\ge3$ and $1/g^2\le8n^2$ the common step takes at most
$$
2+32n^3+\big[2^{17}(1+K)\big(\sqrt n+\mu n(1+\log n)\big)\big]^n
$$
calls. When $2k\le n$, it also takes at most
$$
1+32n^3+(2^{12}n^5)^k\big[2^{25}(1+\log n)^2(1+K)\sqrt n\big]^n.
$$
On the precision scale above, $K=O_\kappa(\log n)$. These estimates count all intervening gradient calls and allow unequal row lengths. The cumulative error in the logarithm of the query count can still be $O_\kappa(n\log\log n+k\log n)$ for $k=o(n)$. These estimates leave the multiplicative-polylogarithmic comparison open at the same accuracy. [Signed execution](../Proofs/SeparableLogisticSignedInteraction/Execution.lean) · [Positive-support execution](../Proofs/SeparableLogisticPositiveSupport/Execution.lean)

The first estimate charges a nested interval of a real GD trajectory by $q+\mu q^2$, where $q$ is its cumulative sigmoid weight divided by its displacement norm. For each threshold $b\ge1$, using alternate intervals with $q\ge b$ gives a bound of $10/(g^2b^2)$ on their count. Summing the first and second moments yields the displayed dependence on $\mu$. The second estimate assigns separate orthogonal coordinates to the $k$ exceptional rows in a geometric certificate. GD uses the original rows throughout. The certificate bounds the additional cost on this band by a factor $(2^{12}n^5)^k$. On the other $n-k$ rows, a dyadic bound on projected separator energy controls the product of the costs along a deletion order. The sharp lower examples come from the earlier pairwise nonpositive construction. [Interval charge](../Proofs/SeparableLogisticSignedInteraction/Coverage.lean) · [Moment bound](../Proofs/SeparableLogisticSignedInteraction/Moments.lean) · [Tagged geometry](../Proofs/SeparableLogisticPositiveSupport/Geometry.lean) · [Product along a deletion order](../Proofs/SeparableLogisticPositiveSupport/Calendar.lean)

## Progress at margins of order $R/n$

Write $c=(R/\gamma)^2$. For every $n\ge64$, $n^2\le c\le2n^2$ and $n\varepsilon\le n^{-5n/2}\exp(-64n\sqrt{\log n})$, the necessary number of queries exceeds $n^{\lfloor(n-4)/2\rfloor-1}$. This includes all sufficiently large $n$ at $n\varepsilon=n^{-\kappa n}$ for every fixed $\kappa>5/2$. At $c=n^2$ and fixed $0<\kappa<12$, the earlier exact-calendar construction improved the leading coefficient of the log lower count on the $n\log n$ scale from $\min(1/2,\kappa/24)$ to at least $\min(1/2,\kappa/5)$. The adjacent-pair construction above now gives the lower coefficient $\min(1/2,\kappa/2)$, a strict increase for $0<\kappa<5/2$. Matching the worst-case complexity to within a multiplicative polylogarithmic factor throughout this region remains open. [Lower theorem and comparison](SeparableLogisticLossGDLowerBound.md#a-lower-bound-from-exact-logistic-trajectories) · [Finite-parameter Lean inequality](../Proofs/SeparableLogisticExactCalendar/Comparison.lean)

## Query ratios for the cycle construction

Let $U$ and $D$ be the public upper and inclusive lower budgets. Assume $n\ge5$ and $0<\varepsilon<n^{-2}$, write $S=\log(1/(n\varepsilon))/12$, and take $h,r,F$ from the binomial construction. Let $L=1+\log F$. The following comparisons concern the **ratio of query counts**. [Lower formula and construction](SeparableLogisticLossGDLowerBound.md#a-binomial-lower-bound-with-one-row-per-degree)

| Regime | Sufficient precision | Bound on $(1+U)/(1+D)$ |
|---|---|---|
| $c\ge n,\ r\ge2$ | $S\ge 2^{20}nc[2^{29}(c/n)L]^n$ | $S^{3h+2}$ |
| $64\le c<n\le2c$ | $S\ge2^{18}c\log c$ | $2^{42}(16384\log c)^c S^{c-d}$, where $d=[r-1]_+$ |

For fixed $c/n>1$, $F$ and $h$ are bounded constants as $n$ grows. The first row gives a uniform polylogarithmic ratio at $S\ge\exp(O(n))$, compared with $\exp(O(n\log n))$ for the earlier three-helper estimate. For example, $c=2n,\ n\ge6146$ gives $h\le2048$, $F\le64$, and a ratio at most $S^{6146}$ when $S\ge2^{21}n^2(2^{33})^n$. The earlier estimate retains its smaller power $3072$ at its own threshold. These are sufficient precision thresholds. [High-side comparison](../Proofs/SeparableLogisticSparseCycle/Comparison.lean) · [Previous comparison](../Proofs/SeparableLogisticSeededStart/Comparison.lean)

The second estimate also holds at $c=n$. For any $w>0$ with $c+c/w\le n\le 2c$, imposing $S\ge (16384\log c)^{c/w}$ in that row gives a ratio at most $2^{42}S^{6660+6145w}$. The earlier proportional bound gives exponent $8w^2+5$ under its own conditions, including $S\ge(2^{18}\log c)^c$. The new exponent grows linearly as the relative distance from the diagonal shrinks. The earlier constants can be better for modest $w$. At $n=3c/2$, take $w=2$. For all sufficiently large $c$, the new polylogarithmic comparison applies already at $S=(16384\log c)^{c/2}$.

For $n\ge10^{10}$ and $n/2\le c\le n$, set $v=n/\max(\sqrt n,n-c)$. The high-precision lower degree is at least $c-516-6144v$, and the two applicable upper counts give degree at most $c-v/64$. In particular, $n-c\asymp n^{3/4}$ gives a degree deficit of order $n^{1/4}$. At $c=n$ the deficit is of order $\sqrt n$. A uniform multiplicative-polylog comparison across this transition and across the whole accuracy range remains open. [Low-side comparison](../Proofs/SeparableLogisticSparseCycle/LeftComparison.lean) · [Previous proportional bound](../Proofs/SeparableLogisticRepeatedRank/SampleSurplus.lean)

## A polylogarithmic query ratio above the sample count

Let $U$ be the sufficient query budget and $D$ the inclusive lower budget, so the worst-case complexity lies between $1+D$ and $U$. Write $S=\log(1/(n\varepsilon))/12$ and $c=(R/\gamma)^2$. Fix $n\ge5$ and $c\ge n+256$. Set $h=\lceil1024n/(c-n)\rceil$, $r=n-3h$, $d=r-1$, and $P=d\log(100r(r-1))$. For $r\ge2$ the following implication holds.
$$
S\ \ge\ 2^{40}c\,(8192cP)^{n-2}
\quad\Longrightarrow\quad
\frac{1+U}{1+D}\ \le\ S^{3h}.
$$
For every fixed $\delta>0$ and $c\ge(1+\delta)n$, sufficiently large $n$ gives $r\ge2$, and the power is at most $3\lceil1024/\delta\rceil$, uniformly in $n,c,\varepsilon$. For example $c=2n$, $n\ge3074$ gives $r=n-3072$ and power $3072$. The required precision grows rapidly with sample size. The cycle construction above covers a further range below this threshold. In the limit $c/n\to1$ the exponent here can grow with $n$. The earlier one-helper estimate gives a stronger comparison where its larger margin-price threshold applies. [Comparison proof](../Proofs/SeparableLogisticSeededStart/Comparison.lean) · [Lower construction](SeparableLogisticLossGDLowerBound.md#a-hard-instance-with-three-helper-types)

## Uniform comparison when the sample count and inverse margin grow

Let $U$ be the upper budget, $D$ the inclusive lower budget, and $T$ the optimal worst-case number of full-gradient calls. Then $1+D\le T\le U$. Fix any $n\ge5$ and $0<\varepsilon<n^{-2}$. Write $c=(R/\gamma)^2$, $H=1/\sqrt\varepsilon$ and $S=\log(1/(n\varepsilon))/12$. The following rows partition $3<c<H$. A universal constant in the powers means $\log(1+U)\le10^{10}\log(1+D)$, allowing the ratio $U/(1+D)$ to be large. A polylogarithmic ratio bounds the call counts themselves up to powers of the logarithms of the input parameters. [Growing-margin comparison](../Proofs/SeparableLogisticDimer/Regimes.lean) · [Finite-sample comparison](../Proofs/SeparableLogisticFiniteFace/Regimes.lean) · [Lower construction](SeparableLogisticLossGDLowerBound.md)

One formula gives both bounds throughout this domain. Let
$$
C_2=2+\frac{n^2}{(n-2)^2-2},\qquad
q=\min\{1,\max\{\varepsilon,c-C_2\}\},\qquad
s=\frac{\log(1/(n\varepsilon))}{\log(4/q)},\qquad u=\min\{n,c\}.
$$
Then
$$
\boxed{\ \log(1+T)=\Theta\!\left(
\log n+\min\{s,\ u[1+\log(c/u)+\log(1+s/u)]\}\right).\ }
$$
The constants are universal. Writing $A$ for the expression on the right inside $\Theta$, the proved inequalities are $A/(2\cdot10^9)\le\log(1+D)$ and $\log(1+U)\le8000A$. For example, $c=n$ and $\varepsilon=e^{-n^2}$ give $s=\Theta(n^2)$ and $T=n^{\Theta(n)}$. The same formula gives $\log(1+T)=\Theta(\log n)$ when $c\le C_2$, where the sharper direct comparison below gives $T=\Theta(n)$. The table records where the call counts themselves agree more closely. [Single-formula upper and lower comparison](../Proofs/SeparableLogisticFiniteFace/UniformRate.lean)

| Inputs with $3<c<H$ | Proved comparison | Remaining gap |
| --- | --- | --- |
| $64<c<H$, every $n\ge5$ | Universal constant in the powers. For example, $c=n\log n$, $\varepsilon=e^{-c}$ gives $T=\exp(\Theta(n\log\log n))$ as $n\to\infty$. | A polylogarithmic ratio holds for each fixed $\delta>0$ when $n\ge(1+\delta)c$, $c$ is sufficiently large depending on $\delta$, and $(2^{18}\log c)^c\le S$, and in the one-helper regime below whenever its factor is polylogarithmic in $1/\varepsilon$. The three-helper bound also gives a polylogarithmic ratio for $c\ge(1+\delta)n$ at the high precision specified above. The full row remains open for that ratio. |
| $3<c\le64$, every $n\ge5$ | Universal constant in the powers, and $(1+U)/(1+D)\le e^{20000}(1+S)^c$. | The call-count ratio is polylogarithmic for this whole row. Near the accuracy threshold below, a universal multiplicative constant suffices. |

For $64\le c\le H$, we have $q=1$ and $s=12S/\log 4$. Using the earlier normalization $S$ gives sharper numerical constants. Define
$$
A_0=\log n+\min\left\{S,\ u\left[1+\log(c/u)+\log(1+S/u)\right]\right\}.
$$
The two public budgets satisfy $A_0\le10^8\log(1+D)$ and $\log(1+U)\le64A_0$. Thus $\log(1+T)=\Theta(A_0)$ with universal constants. This remains informative when the loss target is smaller than any inverse polynomial in $n$. For example, at $n=2^{30}k^4$, $c=k$, $\varepsilon=e^{-k^3}$ and $k\to\infty$, it gives $T=\exp(\Theta(k\log k))$. On the family $c=n\log n$, $\varepsilon=e^{-c}$, the sample count caps $u$ at $n$, giving the $n\log\log n$ exponent in the table. [Parameter-only comparison](../Proofs/SeparableLogisticDimer/Comparison.lean)

There is also a region with matching call counts up to a universal **multiplicative** constant. For $c\ge3$ put $B=\max\{2,1+\log(2^{18}c^2/\varepsilon)/c\}$. Whenever $(e^3B)^c\le nc$, both bounds give $T=\Theta(nc)$. Indeed $\lfloor nc/2^{18000}\rfloor\le D$ and $U\le2^{40}nc$. The lower bound holds throughout $n\ge5$, $0<\varepsilon<n^{-2}$, $c\ge3$. The additional inequality ensures the finite-precision term of the upper estimate fits within $nc$. It permits simultaneous growth of the inverse margin and precision. For example, $c=\log\log n$ and $\varepsilon=\exp(-\exp(\sqrt{\log n}))$ eventually satisfy it, since $c\log(e^3B)=O(\sqrt{\log n}\log\log n)=o(\log n)$. [Sample-dominated regime](../Proofs/SeparableLogisticDimer/Regimes.lean) · [Product lower bound](../Proofs/SeparableLogisticDimer/SampleFloor.lean)

For bounded $c$, the margin-dependent upper estimate charges a polynomial in $1+S$ times the sample count. A separate lower construction pays for the sample-count factor. To compare logarithms even at arbitrarily small $\varepsilon$, the repeated two-row construction supplies a precision-dependent lower bound when $n\ge25$ or $c\ge6$ above $c=16/5$. For $c\le16/5$ the existing upper and lower budgets share a transition term involving the distance from $2+n^2/((n-2)^2-2)$. The constants in these comparisons are uniform in $n,c,\varepsilon$. [Upper estimate](../Proofs/SeparableLogisticDimer/PairUpper.lean) · [Two-row estimate](../Proofs/SeparableLogisticDimer/PairComparison.lean) · [Near the transition](../Proofs/SeparableLogisticDimer/PairThreshold.lean)

### An upper bound on the degree of the accuracy logarithm

When $n\ge5$, write $c=(R/\gamma)^2$ and set
$$
b=3(n-c)+5,\qquad d=1+\left\lfloor c+1+
\frac{b-\sqrt{b^2+108(n-4)}}{108}\right\rfloor_+,\qquad
J=\left\lceil\log_2\!\left(16c\max\{n,1/\varepsilon\}\right)\right\rceil.
$$
The public upper budget also offers
$$
\lceil16nc\rceil+
\left[1+(1+J)\lceil1024nc^2\rceil\right]^d+1.
$$
The algorithm compares this cost with the existing choices using only the problem parameters. If it selects this bound, it takes one constant step size from zero and returns the iterate selected by the empirical-loss test. The bound includes every query, including iterates with a negative signed score. The data may have arbitrary signed inner products. [Step and tuning](../Algorithms/SeparableLogisticVirtualFace.lean) · [Oracle execution](../Proofs/SeparableLogisticVirtualFace/Execution.lean) · [Public upper budget](SeparableLogisticLossGD.lean)

At $c=n\ge10^4$ the proved degree satisfies $n-\sqrt n/8\le d\le n-\sqrt n/16$. For each sufficiently large fixed $n$ this saves order $\sqrt n$ powers of $\log(1/\varepsilon)$ against the full-rank bound of Gong and Li as $\varepsilon\downarrow0$. In their equation (29) the degree is $n-2$ for every choice of $h\ge2$ at these parameters. Their Proposition B.13 bounds the transition time, at which their Theorem 2.2 gives loss at most $1/\eta$. The choice $\eta=1/\varepsilon$ therefore suffices for sufficiently small $\varepsilon$ at fixed $n,c$. The preceding PR budget also offered degree $n-3$ at $c=n$ through its truncated binomial sum with cutoff $\lfloor c-1/(512nc)\rfloor-2$. The new bound saves order $\sqrt n$ powers against that estimate as well. The polynomial base $1+(1+J)\lceil1024nc^2\rceil$ can be costly when $n$ varies, and the algorithm keeps the earlier budget when it costs fewer calls. [Degree comparison](../Proofs/SeparableLogisticVirtualFace/Comparison.lean) · [Gong and Li, equation (29), Theorem 2.2 and Proposition B.13](https://arxiv.org/html/2610.06675v1)

Two alternating groups of helpers give a lower comparison at the same parameters. For each fixed $c=n\ge10001$ the worst-case count is at least a positive $n$-dependent constant times $[\log(1/\varepsilon)]^{n-7\sqrt n-17}$ for all sufficiently small $\varepsilon$. Consequently the deficit from $n$ in the high-precision degree is of order $\sqrt n$. The bounds on the coefficient of $\sqrt n$ still differ. Their difference in degree can grow with $n$, so this comparison leaves the uniform multiplicative-polylogarithmic ratio open. [Alternating helper construction](SeparableLogisticLossGDLowerBound.md#initialization-with-two-alternating-groups) · [Rank after padding](../Proofs/SeparableLogisticAlternatingStart/Budget.lean)

To see where the missing powers come from, consider $r$ intervals of the actual trajectory ending at one feasible iterate, with successively smaller amounts of accumulated sigmoid weight. The displacement on each interval divided by its weight is a convex mean $v_i$ of the sample rows. Separating the weights by a large enough factor makes the upper bound on every pairwise inner product at most $1/r^2$. The common separator then gives $\sum_i(1-\|v_i\|^2)\le c-r+1$. Each mean with small deficit is close to a distinct actual row. These rows bound the squared length of every gradient update in the entire prefix, including updates before the intervals begin. At their common endpoint, projection onto the average of the $r$ directions gives $s=c-r+1\ge0$ and $n/2-2\le s[54s+3(n-c)+5]$. Solving for $r$ bounds the length of a sequence of nested intervals. Encoding their weight scales and positions counts all feasible iterates. [Representative rows](../Proofs/SeparableLogisticVirtualFace/Representatives.lean) · [Update energy](../Proofs/SeparableLogisticVirtualFace/Energy.lean) · [Endpoint inequality](../Proofs/SeparableLogisticVirtualFace/Capacity.lean) · [Counting queries](../Proofs/SeparableLogisticVirtualFace/Count.lean)

### The exact accuracy threshold for every sample count from five onward

For every $n\ge5$ put $C_2(n)=2+n^2/((n-2)^2-2)$. Throughout $3\le c\le C_2(n)+10^{-15}$ and $0<\varepsilon<n^{-2}$, both public budgets give the joint rate
$$
T=\Theta\!\left(n+\frac{\log(2/\varepsilon)}
{\log\!\left(4/\max\{\varepsilon,c-C_2(n)\}\right)}\right)
$$
with universal multiplicative constants. At every fixed $n\ge5$ and $c\ge3$, the query cost stays bounded as $\varepsilon\downarrow0$ exactly when $c\le C_2(n)$. In that case $T=\Theta(n)$ uniformly over $0<\varepsilon<n^{-2}$. For every fixed positive surplus $c-C_2(n)$, the lower bound grows at least as $\Omega_{n,c}(\log(1/\varepsilon))$. Close to the threshold, the displayed denominator gives the dependence on the surplus explicitly. For $n\ge24$, $C_2(n)+10^{-3}\le16/5$, where the existing small-margin bounds already yield this joint rate. The five-observation proof completes the threshold classification. [Uniform boundary comparison](../Proofs/SeparableLogisticFiniteFace/Regimes.lean) · [Small-margin bounds](../Proofs/SeparableLogisticDimer/PairThreshold.lean) · [Positive-surplus lower bound through $c=6$](../Proofs/SeparableLogisticFiniteFace/Comparison.lean) · [Lower bound through $c=64$](../Proofs/SeparableLogisticDimer/PairComparison.lean) · [Large-margin lower bound](../Proofs/SeparableLogisticDimer/Exceptions.lean)

The upper proof follows the exact full-batch updates even when earlier rows fire out of sequence. Write $P$ for the normalized iterate, $M$ for total cumulative sigmoid weight, and $e=(x_i+x_j)/2$ for the mean of a candidate pair with small scores and small mutual inner product. After the first query each row has received weight at least $1/2$. Applying the separator before and after subtracting half the next update bounds its weight by $4M/5$ at the relevant margins. A telescoping bound on $\|P-e\|^2$ then pays for every earlier update. At a subsequent contact it forces the extra weight since the first query, the dispersion of the other $n-2$ rows, and the negative part of $\langle x_i,x_j\rangle$ to be small in terms of $c-C_2$ and the finite step-size error. After the common initial half-dose, each of the other rows contributes very little additional weight through that contact. Each further encounter of the pair requires a multiplicative increase in weight; counting these increases gives the logarithmic quotient in the rate. Six rows suffice for the per-update inequality used here. The proof allows arbitrary signed, interacting rows in the setup. [Centered estimate](../Proofs/SeparableLogisticFiniteFace/Geometry.lean) · [Control of the intervening rows](../Proofs/SeparableLogisticFiniteFace/Contact.lean) · [Event count](../Proofs/SeparableLogisticFiniteFace/Horizon.lean) · [Oracle execution](../Proofs/SeparableLogisticFiniteFace/Execution.lean)

For five observations the threshold is $C_2(5)=39/7$. The two candidate rows leave just three other rows, so the preceding per-update estimate no longer gives the required coefficient. Write $A=9/4-\|P_1-e\|^2$ for the dispersion of these three rows after the uniform first step and $\lambda=c-1/\|e\|^2$. At a heavy update, take the weighted mean of the three rows using their actual current sigmoid weights. Its inner products with the three rows bound the cumulative weight the candidate pair must already have received. One then proves that either this single update has enough gain, or the entire trajectory through this update has enough gain after charging $3\lambda A/4$ once to the initial dispersion. Induction leaves $\lambda A/4$ available at the next pair contact. This gives the same joint rate for five samples, including $c=39/7$ and arbitrarily small positive surplus. [Mean and prior-weight estimates](../Proofs/SeparableLogisticFiniteFace/Five/Readings.lean) · [Cumulative estimate](../Proofs/SeparableLogisticFiniteFace/Five/Ledger.lean) · [Pair contact](../Proofs/SeparableLogisticFiniteFace/Five/Payment.lean)

The scalar inequality in the heavy-update argument covers continuous ranges of weights, scores and dispersion. Both gains increase with the prior weight on the pair. A tangent bound for a quadratic accounts for every current pair weight in $[0,2]$. The five remaining scalar intervals are subdivided, with outward-rounded integer bounds and a Lean proof that the two children cover each parent. Every terminal inequality and every subdivision is checked by the kernel. This computation analyzes the GD trajectory and uses no oracle queries. [Scalar estimates](../Proofs/SeparableLogisticFiniteFace/Five/Score.lean) · [Subdivision proof](../Proofs/SeparableLogisticFiniteFace/Five/Subdivision.lean) · [Verified inequality](../Proofs/SeparableLogisticFiniteFace/Five/Fee.lean)

The lower half uses the existing two-counter hard instance for every allowed step. If $c>C_2$, the scalar balance equation for its helper rows gives transfer fraction at least $(c-C_2)/(2c)$. The cost in log precision per additional level is therefore at most a constant times $\log(128/\min\{1,c-C_2\})$ for $c\le6$. Bounding this cost uniformly down to zero surplus is necessary for the matching claim. PR #299 also gives the finite-row threshold for its staircase lower bound. The new upper comparison permits arbitrary earlier helper activations on the original nonlinear GD trajectories. [Two-row balance and cost](../Proofs/SeparableLogisticFiniteFace/LowerPrice.lean) · [Staircase lower bound on PR #299](https://github.com/k3nfalt/longtails/blob/6f13808539efc5a2b9bbf054e4c1371135f2c9cb/LongTails/Theorems/SeparableLogisticLossGDStaircaseLowerBound.md)

### When the inverse margin grows and there are at least $3c$ samples

Write $S=\log(1/(n\varepsilon))/12$ as above. For $c\ge64$, $n\ge3c$, and $0<\varepsilon<n^{-2}$, the actual call budgets satisfy
$$
\frac{1+U}{1+D}\le(2^{18041}+1)S^7
\quad\text{if}\quad (2^{18}\log c)^c\le S.
$$
The exponent seven and the multiplicative constant are universal, including when $c$ and $n$ both tend to infinity. For example, take integer $c\to\infty$, $n=4c$ and $\varepsilon=\exp[-(\log c)^{2c}]$. The displayed condition eventually holds. The term $(e^3B)^c$ from the sample-dominated criterion exceeds $nc$ in this example. The earlier uniform tournament comparison requires $n\ge10c$. The present ratio estimate also covers $3c\le n<10c$ at the displayed precision. [Comparison of the call-count ratio](../Proofs/SeparableLogisticRepeatedRank/Comparison.lean)

The finite bounds also quantify the gap at lower precision. For $S\ge c$ and $S>\log n$, set $P=\log(1/(2n\varepsilon))/100-\log(1024c^2)$. Write $[x]_+=\max(0,x)$. Then
$$
\left[\left\lfloor\frac{P}{4c\log c}\right\rfloor-1\right]_+^{\lfloor c\rfloor-5}
\;\le D < T \le U\le 2^{40}\left(nc+(1024S/c)^c\right).
$$
At $n=2^{30}k^4$, $c=k$ and $\varepsilon=e^{-k^3}$, the displayed bounds recover the leading term $2k\log k$, with lower error $k\log\log k+O(k)$ and upper error $O(k)$. On this particular family the earlier tournament comparison is sharper and bounds the call-count ratio by $\mathrm{poly}(k)\exp(O(k/\log\log k))$. A polylogarithmic ratio on this family remains open. [Earlier tournament comparison](../Proofs/SeparableLogisticIsotonic/HighPrecision/TournamentRate.lean) · [Finite bounds](../Proofs/SeparableLogisticRepeatedRank/Bounds.lean)

The lower comparison uses the existing construction with $r=\lfloor c\rfloor-4$ interacting rows. At least twice as many helper copies are available. This gives the row transfer coefficient $a\ge1/c^2$, so each additional level costs at most $2\log c$ in log precision. The resulting power differs from $c$ by at most six at every rank. Comparing it to the existing $c$-dependent upper estimate costs a factor $(2^{18}\log c)^c$ and six powers of $S$. At sufficiently high precision the former costs at most one further power of $S$. The result sharpens the comparison of the two existing public theorems using their actual budgets. [Rank and transfer coefficient](../Proofs/SeparableLogisticRepeatedRank/Rank.lean) · [Cost of the six missing powers](../Proofs/SeparableLogisticRepeatedRank/Precision.lean)

### When the sample count is close to the inverse margin

For every $v\ge1$, suppose
$$
c\ge\max\{64,16v^2+16\},\qquad n\ge c+c/v,\qquad (2^{18}\log c)^c\le S.
$$
Then $(1+U)/(1+D)\le(2^{18041}+1)S^{8v^2+5}$. Thus any fixed relative sample excess $\delta>0$ gives a polylogarithmic call-count ratio by taking $v=\max(1,1/\delta)$. For instance $n=\lceil 3c/2\rceil$ permits $v=2$ and gives a ratio $O(S^{37})$ at the displayed precision. The degree seven above is sharper when $n\ge3c$. PR #299's staircase theorem permits at most $n/2$ interacting rows. At $n=\lceil3c/2\rceil$, the construction here permits $\lfloor c-34\rfloor$ rows. The factor for each added level still depends on the precision. A fixed polylogarithmic degree is unproved by this estimate if $\delta$ tends to zero. [Call-count ratio](../Proofs/SeparableLogisticRepeatedRank/SampleSurplus.lean) · [Staircase theorem on PR #299](https://github.com/k3nfalt/longtails/blob/6f13808539efc5a2b9bbf054e4c1371135f2c9cb/LongTails/Theorems/SeparableLogisticLossGDStaircaseLowerBound.md)

An estimate with no ordering assumption on $n$ and $c$ controls the leading power as both grow. For $u=\min(n,c)\ge1000$, $S\ge1024u\log c$ and $S>\log n$,
$$
\left(\frac{S}{128u\log c}\right)^{u-2u^{2/3}-4}
\ \le D<T\le U\le 2^{40}\left(nc+c(1024cS)^u\right).
$$
Along **every** sequence with $u\to\infty$ and $\log(nc)=o(\log S)$ this gives $\log T/(u\log S)\to1$. Indeed the lower exponent divided by $u$ tends to one and both logarithmic bases divided by $\log S$ tend to one. The additive $nc$ and prefactor $c$ have logarithms $o(\log S)$. At $n=c=k$ and $\varepsilon=\exp(-e^k)$ it gives $\log T=k^2+O(k^{5/3})$, compared with the constant-in-the-exponent estimate $\Theta(k^2)$ above. A polylogarithmic call-count ratio at $n=c$ does not follow. [Uniform finite inequalities](../Proofs/SeparableLogisticRepeatedRank/CapacityBounds.lean)

To obtain these bounds, choose $r$ interacting rows and $k=n-r$ copies of a helper in the existing hard instance. If $r\le vk$, $v\ge1$, $16v^2\le c$ and $r+8v^2+1\le c$, the coefficient passed from one interacting row to another is at least $c^{-2}$. Thus the cost in log precision per level is at most $4r\log c$. When $n\ge c+c/v$ one can set $r=\lfloor c-8v^2-2\rfloor$. For arbitrary relative sizes, $v=u^{1/3}/2$ allows $r=\lfloor u-2u^{2/3}-2\rfloor$. These choices establish explicit comparisons between the published budgets for the same GD problem. [Coefficient bound](../Proofs/SeparableLogisticRepeatedRank/Rank.lean) · [Choice of the number of interacting rows](../Proofs/SeparableLogisticRepeatedRank/Capacity.lean)

### When a single helper can support all other rows

Fix $n\ge5$ and $0<\varepsilon<n^{-2}$. Put $r=n-1$, $u=2\lceil\sqrt n/2\rceil+1$, and
$$
C_n=r+\frac{(u-2)(u+r)^2}{2r}.
$$
For every $c>C_n$ write $q=1-C_n/c$, $B=n\log(2n/q)$ and $Z=\log(65536c^2/q)$. At $S\ge1024(1+Z+B)$, the call-count ratio satisfies
$$
\frac{1+U}{1+D}\le 2^{40}c\,(2^{17}cB)^{n-2}.
$$
The right side is independent of accuracy. More explicitly, the inclusive lower budget is at least $[\lfloor((12S-\log2)/100-Z)/(4B)\rfloor-1]_+^{n-2}$ at every precision. At the displayed high precision the upper budget is at most $2^{40}c(1024cS)^{n-2}$. The two precision powers agree for **every** sample count above four. The constants can still grow rapidly with $n,c$ and as $c\downarrow C_n$. [Degree and price comparison](../Proofs/SeparableLogisticRepeatedRank/FullDegree.lean)

This gives a second growing-parameter regime with a polylogarithmic call-count ratio. For instance, take $c=n^{7/4}$ and $\varepsilon=\exp(-n^{4n})$. Since $C_n\le50n\sqrt n$, eventually $q\ge1/2$ and $B=O(n\log n)$. Then $c(2^{17}cB)^{n-2}=o(S)$ and the ratio is $O(S)$ with a universal constant. The argument uses the existing lower construction with one repeatedly updated helper. Its strict threshold $C_n$ is sufficient. PR #299's shorter or tuned initial phases reach the same degree at smaller values of $c$ for some sample counts. The comparison here gives explicit simultaneous dependence on $n,c,\varepsilon$ for the current public budgets. [One-helper geometry](../Proofs/SeparableLogisticRepeatedRank/HelperGeometry.lean) · [Tuned prefix, PR #299](https://github.com/k3nfalt/longtails/blob/6f13808539efc5a2b9bbf054e4c1371135f2c9cb/LongTails/Theorems/SeparableLogisticLossGDTunedPrefixLowerBound.md)

The new upper bound holds on every valid input. With $J=\lceil\log_2(16c\max\{n,1/\varepsilon\})\rceil$, it gives
$$
1+\lceil16nc\rceil
+\binom{n+J}{n}\binom{n+\lceil2700c\rceil}{n}.
$$
The algorithm compares the guaranteed budgets using only public parameters and chooses one constant GD step before the first query. Every unsuccessful iterate with a negative score contributes at least $1/2$ to the sum of the sigmoid weights. The margin controls this sum along the path and accounts for these calls in the additive term. The product of binomial coefficients counts all remaining unsuccessful iterates, including ones separated by large updates. [Step selection](../Algorithms/SeparableLogisticIntervalChoice.lean) · [Stopped execution](../Proofs/SeparableLogisticIntervals/Execution.lean) · [Public formula](SeparableLogisticLossGD.lean)

For that count, fix a terminal iterate of normalized GD. For a nested sequence of earlier iterates with nonnegative scores, let $M_i$ be the cumulative sigmoid weight from the $i$th start to the fixed endpoint and $d_i$ the displacement vector over the same interval. Subdivide by mass and displacement so that the next interval has mass at most $M_i/(2b_i)$, where $b_i=M_i^2/\|d_i\|^2$. All displacements share an endpoint. Feasibility at the earlier starts and the actual logistic update give $\langle d_i,d_j\rangle\le 2M_j^2$ for $i<j$. Testing the weighted sum of these displacements against a single separator yields $\sum_i b_i\le 20c$. The subdivision removes at least one distinct row at each level. One sequence of at most $n$ integers encodes the mass scales and a second encodes positions within those scales. Dyadic rounding makes the interval price recoverable from each position. Counting these sequences with their respective sum bounds gives the two binomial factors. This argument allows arbitrary signs of the row inner products. [Displacement estimate](../Proofs/SeparableLogisticIntervals/Displacement.lean) · [Removal of a row](../Proofs/SeparableLogisticIntervals/Calendar.lean) · [Counting the encoded dates](../Proofs/SeparableLogisticIntervals/Horizon.lean)

Gong and Li already use nested intervals and a factorial bound. In their Proposition B.13, normalized radius one, full rank and $c=n\log n$ give depth $n-2$ for every $h\ge2$ in equation (29). At their tuning $\eta=1/\varepsilon$ and $\varepsilon=e^{-c}$, the expression in (91), even at $h=2$, has logarithm of order $n\log n$. The sum bound on the interval prices yields $O(n\log\log n)$ here, and the paired lower construction gives the reverse order for every permitted constant step. Wen, Wen and Teng's Corollary 3 fixes $n$ and the margin when choosing its constants. Musat and Boumal's Theorem 5.1 permits an additional dataset-dependent quantity in the choice of step. The comparison here keeps the step uniform over datasets with the specified $n,R,\gamma,\varepsilon$. All three cited versions are arXiv preprints. [Gong and Li, Proposition B.13](https://arxiv.org/html/2610.06675v1#A2.SS4) · [Wen, Wen and Teng, Corollary 3](https://arxiv.org/html/2610.01459v1) · [Musat and Boumal, Theorem 5.1](https://arxiv.org/html/2610.26748v1)

For every fixed $n\ge7$, set $s=\lfloor(n-5)/2\rfloor$. At $\varepsilon=c^{-\kappa}$ with fixed $\kappa>3s+6$ and sufficiently large $c$, the lower bound reaches $\Omega_s(c^{s+3})$, against upper power $n-2$ up to logs. For nine observations at $\varepsilon=c^{-18}$ the lower power rises from four to five, and the upper power is seven. For eleven observations the lower power six now holds for $\kappa>15$ against upper power nine. The gap at fixed sample count and growing $c$ differs from the matched logarithmic degrees at fixed $c$ in the table below. [Lower bound, finite cutoffs and padding](SeparableLogisticLossGDLowerBound.md#a-lower-bound-for-every-number-of-added-pairs)

For seven observations, $c\to\infty$ and $\varepsilon=c^{-18}$, the companion construction now forces $\Omega(c^4)$ calls. The fixed-sample upper budget gives $O(c^5(1+\log c)^6)$ there. This leaves one power of $c$ up to logarithms. For fixed $n\ge7$, the arbitrary-depth construction with one added pair gives the quartic lower for $\kappa>9$, and up to a logarithmic factor at $\kappa=9$. The improvement over the prior quartic construction is the reduction from ten observations to seven, eight or nine. At fixed $n\ge10$ the earlier construction already gives quartic growth for $\kappa>17/2$. [Seven-point and padded lower budgets](SeparableLogisticLossGDLowerBound.md#seven-observations-and-quartic-growth)

## Matching rates

Write $c=(R/\gamma)^2$, $H=1/\sqrt{\varepsilon}$, $\Delta=\log 2-\varepsilon$, $c_0=33/4$, and $T$ for the smallest worst-case budget over allowed choices of the constant step. The table counts full-gradient calls. An unsubscripted $\Theta$ has universal constants. In $\Theta_c$, the constants may depend on $c$, so that row establishes only fixed-$c$ accuracy dependence. The lower theorem includes failure at its displayed integer budget. [Paired lower theorem](SeparableLogisticLossGDLowerBound.lean) · [Hard instances and comparison](SeparableLogisticLossGDLowerBound.md)

| Sample count and parameter range | Worst-case calls |
| --- | --- |
| $n=1$ | Exactly one |
| $n=2$, all valid parameters | $\Theta(1+c\Delta[1+\log\min(c,1/\varepsilon)])$ |
| $n=3,\ c\le c_0$ | $\Theta(1)$, including equality |
| $n=3,\ 0<c-c_0\le10^{-6}$ | $\Theta(1+\log(2/\varepsilon)/\log(1/(c-c_0)))$ |
| $n=3,\ c\ge c_0+10^{-6},\ H\ge3$ | $\Theta\!\big(c\min\{H,c[1+\log\max(1,H/c)]\}\big)$ |
| $n=3,\ c\ge c_0+10^{-6},\ H<3$ | $\Theta(1+c\Delta)$ |
| $n=4,\ 7<c<9$ | $\Theta_c(1+\log(1/\varepsilon))$, uniformly on closed subintervals of $(7,9)$ |
| $n=4,\ 8\le c\le10$ | $\Theta(L+[L/\log(4/\max\{\varepsilon,c-9\})]^2)$, with universal constants |
| $4\le n\le H,\ c\ge H$ | $\Theta(cH)$ with no upper cutoff on $c$ |

### Fixed-sample exponents from the two PRs

With $L=\log(2/\varepsilon)$, the upper budget here and the short-prefix lower budget on PR #299 give the following worst-case counts as $\varepsilon\downarrow0$. The lower proof applies the initial-phase construction from this branch with one fewer helper update. The upper budget contains $\lceil32nc\rceil+2JK^{n-2}$, with $J=O_{n,c}(1)$ and $K=O_{n,c}(L)$ at fixed $n,c$. Substituting $r=n-1$ in the other branch's lower budget gives the same degree. Its margin inequality is strict. [Upper theorem](SeparableLogisticLossGD.lean) · [Initial-phase construction](../Proofs/SeparableLogisticRepeatedDepth.lean) · [PR #299 lower theorem](https://github.com/k3nfalt/longtails/blob/484fa5251c67f285d1c4bf15906ab8a351264c44/LongTails/Theorems/SeparableLogisticLossGDShortPrefixLowerBound.lean)

| Samples | Fixed inverse squared margin | Combined call count |
| --- | --- | --- |
| $5$ | $c>69/5$ | $\Theta_c(L^3)$ |
| $6$ | $c>21$ | $\Theta_c(L^4)$ |
| $7$ | $c>33$ | $\Theta_c(L^5)$ |

For a comparison with universal constants, take $n=5$ and $14\le c\le16$. Throughout $0<\varepsilon<\log 2$, the two budgets imply $2^{-48}L^3\le T\le2^{42}L^3$. In the lower formula $r=4$, $u=3$, $C=69/5$ and $1-s\ge1/126$. Thus $\log V\ge (L-\log20)/100-16$ and the logarithmic denominator is at most $12\log378<72$. At $L\ge2^{16}$ the integer inside the cube is at least $L/28800$ after both rounding operations. At smaller $L$, zero calls fail. For the upper bound, $\log(1+1/(8c))\ge1/129$ gives $J\le720$ and $K\le1000L$. The alternative branches that can return a larger value than this polynomial expression have budgets below $2^{37}$ in this parameter box. The former threshold for a cubic lower bound at five samples was $34.4$. The sharp onset and uniform dependence as $c\downarrow69/5$ remain open. [Upper budget](SeparableLogisticLossGD.lean) · [Short-prefix parameters and comparison](https://github.com/k3nfalt/longtails/blob/484fa5251c67f285d1c4bf15906ab8a351264c44/LongTails/Theorems/SeparableLogisticLossGDShortPrefixLowerBound.md)

For four observations, every fixed $7<c<9$ gives logarithmic worst-case complexity. At $c=8$, for example, the general four-row squared-log upper estimate improves to a single logarithm, and for each public step some four-row dataset requires that order of calls. More precisely, writing $L=\log(2/\varepsilon)$, the new upper branch costs at most $\lceil 2^{44}L/(9-c)\rceil$. For $7<c\le9$ the lower theorem proves failure through $\lfloor \log(1/\varepsilon)/(2000\log(64/(c-7)))\rfloor$ calls. The multiplicative comparison is uniform on each closed subinterval of $(7,9)$ for all $0<\varepsilon<\log 2$. The lower bound can deteriorate when $c$ approaches seven with the target accuracy. [Four-row step](../Algorithms/SeparableLogisticSingleHelperRate.lean) · [Stopped execution](../Proofs/SeparableLogisticSingleHelperExecution.lean) · [Lower construction](../Proofs/SeparableLogisticFourSeedHard.lean)

For four observations there is a uniform constant-factor comparison across $c=9$. For $8\le c\le10$, let $X=L/\log(4/\max\{\varepsilon,c-9\})$. The upper budget is at most $\lceil2^{54}(L+X^2)\rceil$ and the inclusive lower budget is at least $\lfloor(L+X^2)/2^{30}\rfloor$. At $c=9$ this gives $\Theta(L)$ down to arbitrarily small accuracy. At every fixed $9<c\le10$ the rate is $\Theta_c(L^2)$, a degree already attained by the earlier three-active-row lower construction and general four-row upper estimate. The new comparison gives the endpoint and the dependence on a varying $c-9$. Between these cases both terms matter. For $c=9+\exp(-L^{1/3})$ and large $L$ the cost has order $L^{4/3}$. The transition occurs when $\log(4/(c-9))$ has order $\sqrt L$. The same public constant-fraction comparison applies on both sides and permits $c$ to vary with accuracy. [Stopped GD and step selection](../Proofs/SeparableLogisticFourContactChoice.lean) · [Cost in the public parameters](../Proofs/SeparableLogisticFourContactTuning.lean) · [Matching lower bound](../Proofs/SeparableLogisticFourContactLower.lean)

The upper proof examines a segment of the actual trajectory with a small absolute sum of sigmoid weights. Three rows must approach zero score, while one row has a score bounded away from zero. The margin inequality for two of the three rows and a normalized displacement gives a first estimate on their squared norms and inner products. This first estimate forces most of the displacement to come from the third row. Substituting its score back into the margin inequality bounds the adverse inner products of all three rows by $O((c-9)_++\varepsilon)$. When all three recur, the accumulated weight must increase by a factor comparable to the reciprocal of this bound. Counting intervals missing a row and intervals containing all three gives the $L+X^2$ dependence. The universal bound can require a very large accuracy-dependent step. For $c\ge9+2^{-32}$ a finite-sample analysis of the same allowed GD family suffices. [Three actual rows](../Proofs/SeparableLogisticFourContactPrice.lean) · [Weight along the trajectory](../Proofs/SeparableLogisticFourContactInterval.lean) · [Counting returns](../Proofs/SeparableLogisticFourContactCount.lean) · [Full trajectory](../Proofs/SeparableLogisticFourContactHorizon.lean) · [Outer interval](../Proofs/SeparableLogisticFourContactOuter.lean)

In a long interval with little total sigmoid weight, three of the four rows must have small scores. The separator bounds the squared norm of the current iterate from below using two of these rows and an earlier displacement of the GD path. The remaining row also bounds that norm from above. Its score at the start of the interval depends on how much weight the other three have accumulated since its last substantial update. Comparing the two estimates rules out such an interval for $c<9$. This reduces the count to a single logarithm. The bound uses a common step across all datasets with the supplied public parameters. Gong and Li's large-step estimate (29), specialized to four full-rank rows, allows a squared logarithm. The trajectory gap in Musat and Boumal's Theorem 5.1(ii) depends on the individual dataset. [Last substantial update](../Proofs/SeparableLogisticLastHelperScore.lean) · [Norm comparison](../Proofs/SeparableLogisticSingleHelper.lean) · [Gong and Li](https://arxiv.org/html/2610.06675v1) · [Musat and Boumal](https://arxiv.org/html/2610.26748v1)

For $4\le n\le21$ and $c\le3+8/(2n-3)$, the number of full gradients is bounded by a universal constant for every $0<\varepsilon<\log2$. In particular the four-observation bound stays constant down to arbitrarily small loss throughout $c\le23/5$. The earlier threshold $16/5$ left, for example, a logarithmic upper bound at $n=c=4$. Zero calls always return loss $\log2$, which proves the matching lower order. The step uses the requested accuracy and grows as $\varepsilon$ decreases. A uniform cap of $2^{24}n+4$ calls suffices throughout the displayed range. This cap is a sufficient bound. The precise largest $c$ for bounded complexity at each $n\ge4$ remains open.

The proof centers the squared-distance estimate at the midpoint of two distinct rows $x,y$ whose scores are small on consecutive iterations and whose inner product is small. Write $d$ for a normalized GD update and $M$ for its total sigmoid weight. After subtracting $\langle d,x+y\rangle$, the update costs at most $(n-6/5)M$ in squared norm. To obtain this estimate, keep the other rows' contribution fixed and interpolate over the four corners of the two selected sigmoid weights in $[0,1]^2$. Centering also removes both selected rows from the initial displacement. The margin inequality applied in the direction of the current point plus $(n-6/5)(x+y)/2$ contradicts a long unsuccessful run. The argument applies to every dataset with the prescribed exact radius and margin. [Update estimate](../Proofs/SeparableLogisticCenteredFourWork.lean) and [margin comparison](../Proofs/SeparableLogisticCenteredFacePrice.lean).

The same $2^{24}n+4$ call cap also holds for $4\le n\le21$ and $c\le5$ whenever, with $q=\max\{2,3-4/c\}+1/100$,
$$
(n-2)^2+(c-1)q^2+1/25\;\le\;4+2nq.
$$
Solving this inequality for $c$ at the specified $q$ gives the second threshold in the public budget. Taking its maximum with $3+8/(2n-3)$ retains the earlier range. This gives the following explicit intervals. Each entry applies uniformly to every admissible dataset and every $0<\varepsilon<\log 2$. The unit lower bound follows from the loss at initialization. The right endpoints are sufficient conditions for bounded complexity.

| Samples | Previous constant-call range | Constant-call range now proved |
| --- | --- | --- |
| $4$ | $c\le23/5$ | $c\le14/3$ |
| $5$ | $c\le29/7$ | $c\le9/2$ |
| $6$ | $c\le35/9$ | $c\le63/16$ |

The argument controls the first iterate after initialization at which two distinct rows could both have low normalized scores. Before that iterate all but one sigmoid weight are small. For the midpoint $e$ of any candidate pair, the first update has $\|P_1-e\|\le(n-2)/2$. Each later update of total weight $M$ adds at most $qM$ to $\|P-e\|^2$ while the loss exceeds the target. At a putative first simultaneous low score, applying the margin inequality to $P+(q/2)e$ contradicts the displayed condition. Induction makes this exclusion valid along the whole unsuccessful prefix. The stopped-execution argument then bounds the date of the first successful iterate. In particular the worst-case cost at $n=5,\ c=9/2$ is $\Theta(1)$ as $\varepsilon\downarrow0$. The gap for growing $n$ and $c$ requires a separate argument. [First simultaneous low score](../Proofs/SeparableLogisticFirstCollision.lean) · [Oracle execution](../Proofs/SeparableLogisticFirstFaceSmallExecution.lean) · [Public budget](SeparableLogisticLossGD.lean)

For high precision define $L=\log(2/\varepsilon)$ and $C_j=j+n^2/((n-j)^2-j)$ for $j=2,3$ in the sample ranges below. For $n\ge4$, $n\varepsilon<\log 2$, and $3\le c\le16/5$, the matching cost is
$$
\Theta\!\left(n+\frac{L}{\log(4/\max\{\varepsilon,c-C_2\})}\right).
$$
For integer $n\ge24$, $C_2$ lies in this interval, and the rate at $c=C_2$ is $\Theta(n)$. For $n\ge10^6$, $n\varepsilon<\log 2$, and $16/5\le c\le C_3+\min\{1/(100n),n\varepsilon/2^{22}\}$ the cost is $\Theta(n+L)$. This includes $c=C_3$ and a strip immediately above it. The chosen step in this second region uses $n,R,\varepsilon$ and is uniform across the threshold. In a slowly growing stretch of an unsuccessful run, the squared-distance bound and three distinct low-score rows force every other row to contribute very little sigmoid weight. Comparing the norm along the sum of these three rows with its projection on the separator bounds the total update weight on all but one row. Two consecutive large weights on that row would raise its score past the level at which the second weight is possible. This yields the logarithmic call count. [First transition](../Proofs/SeparableLogisticFaceRange.lean) · [Three-row estimate](../Proofs/SeparableLogisticFourthCriticalInterval.lean) · [Success on the actual output](../Proofs/SeparableLogisticFourthCriticalRange.lean)

The matched interval extends through $c=5$ with the same conditions on $n$ and $n\varepsilon$. For $16/5\le c\le5$, put $q=\max\{\varepsilon,c-C_3\}$. Both bounds have the order
$$
n+L+\left(\frac{L}{\log(4/q)}\right)^2.
$$
At $\varepsilon=e^{-n}$ and $c=C_3+1/(200n)$ the cost is $\Theta(n^2/\log^2 n)$. For the upper bound, three rows account for nearly all updates on any sufficiently slow interval. If all three receive appreciable weight again after some prefix, their self-inner products bound the mass in that prefix by a small fraction of the interval's total. Counting the subintervals in which one of those rows is absent gives the square. Above $C_3+1/(100n)$, the proof allows all $n$ rows to participate. On a slow interval whose last update has small weight compared with the weight accumulated earlier in that interval, the energy inequality forces one gradient call to carry at least a $1-O(c-4+\varepsilon)$ fraction of its total sigmoid weight. Between such calls, three nested intervals with nonnegative scores give a second multiplicative increase in weight. Counting these two kinds of increases supplies both logarithmic denominators. For $4+1/256\le c\le5$, the existing binomial count has degree at most two and the denominator is bounded by universal constants. The lower bound uses a three-row hard construction with pairwise adverse inner products tuned to $c-C_3$. [Full interval and step selection](../Proofs/SeparableLogisticFourthWideRange.lean) · [Counting actual updates](../Proofs/SeparableLogisticFourthPulseChronology.lean) · [Lower comparison](../Proofs/SeparableLogisticFourthPolynomialPair.lean)

For $n\ge10^6$ and $n\varepsilon<\log 2$, set $C_4=4+n^2/((n-4)^2-4)$ and $X=L/\log(4/\max(\varepsilon,c-C_4))$. On $5\le c\le6$ both budgets have order $n+L^2+X^3$. For example, $c=5+n^{-1/2}$ and $\varepsilon=e^{-n}$ give $\Theta(n^3/\log^3 n)$ for sufficiently large $n$. Above $C_4+1/(100n)$, split an interval at the first crossing of two thirds of its update weight. If all the earlier updates are small, the energy inequality for their sum leaves enough slack to count the suffix by a single logarithm. Otherwise one update carries most of the prefix weight. Its preceding interval is smaller by a factor of order $c-5+\varepsilon$, and its suffix admits the squared-log count. Summing the two costs gives the cube. For $5+1/256\le c\le6$, a degree-three binomial count suffices. For $5\le c\le C_4+1/(100n)$, two nested intervals with slowly growing total sigmoid weight and two weakly interacting endpoint rows identify four distinct training examples. The remaining rows have small sigmoid weight on the entire interval. Comparing the margin along the sum of the four examples with the displacement of the actual GD path bounds every adverse inner product by a universal constant times $(c-C_4)_++\varepsilon$. When all four examples reappear, this bounds the fraction of the interval weight accumulated before their return. Counting the intervals where at least one is absent supplies the cubic term at the finite-sample threshold. [Four-row geometry along GD](../Proofs/SeparableLogisticFifthInterval.lean) · [Stopped execution at the threshold](../Proofs/SeparableLogisticFifthInnerFormula.lean) · [Execution near five](../Proofs/SeparableLogisticFifthPulseFormula.lean) · [Counting the two interval types](../Proofs/SeparableLogisticCubicWindow.lean) · [Full comparison interval](../Proofs/SeparableLogisticFifthWideRange.lean)

For $c>6$, let $k=\lfloor c\rfloor-1$, $C_k=k+n^2/((n-k)^2-k)$, $L=\log(2/\varepsilon)$ and $X=L/\log(4/\max\{\varepsilon,c-C_k\})$. When $n\ge2^{30}k^4$ and $n\varepsilon<\log 2$, the upper budget is at most $\lceil16cn+(2^{25}L)^{k-2}+(2^{25}X)^{k-1}\rceil$. The lower budget is at least $\lfloor cn/2^{44}+(L/v)^{k-2}+(X/v)^{k-1}\rfloor$, where $v=2^{18}k(1+\log(4k))$. Thus for every fixed $k$ the complexity is $\Theta_k(cn+L^{k-2}+X^{k-1})$ throughout its interval, including sequences that approach $C_k$ as the accuracy increases. The constants are uniform over any specified bounded range of $k$. The displayed coefficients allow a gap of order $[2^{43}k(1+\log(4k))]^{k-1}$ if $k$ grows. The sample term alone gives a uniform $\Theta(cn)$ whenever the two powered terms in the upper bound are $O(cn)$. For example, with $\varepsilon=e^{-n}$ the rate is $\Theta(n^3)$ at $c=C_5$ and $\Theta(n^4/(\log n)^4)$ at $c=6+n^{-1/2}$ as $n$ grows. [Upper oracle bound](../Proofs/SeparableLogisticGroupBudget.lean) · [Lower oracle bound](../Proofs/SeparableLogisticGroupPair.lean)

The proof extracts $k-2$ nested displacements of the observed GD path and two endpoint rows. Near $C_k$, the displacements concentrate on distinct examples. An energy inequality bounds the **sum** of all adverse pairwise inner products of the displacement directions. It survives replacing each mixture by its dominant row because the nearly orthogonal rows have bounded sums of absolute inner products with each other. Testing the separator along the sum of the selected rows with coefficient $((n-k)^2-k)/(2n)$ yields the finite-sample threshold. When all selected rows recur, their total adverse interaction controls how much sigmoid weight could already have accumulated. Intervals missing at least one row reduce the exponent by one. Further from $C_k$, separating a single large update from an interval of dispersed updates gives a count at any depth. These arguments use exact gradient queries along the same zero-start GD trajectory in the setup. [Finite-sample certificate](../Proofs/SeparableLogisticGroupCertificate.lean) · [Transfer to actual rows](../Proofs/SeparableLogisticGroupAngles.lean) · [Counting intervals](../Proofs/SeparableLogisticGroupSpan.lean) · [Stopping guarantee](../Proofs/SeparableLogisticGroupHitting.lean)

For three observations above the threshold and $H\ge3$, the cost is $c^2[1+\log(H/c)]$ when $c\le H$, and $cH$ when $c\ge H$, up to universal factors. For example $H=c\sqrt{\log c}$ gives $\Theta(c^2\log\log c)$ as $c$ grows. These comparisons allow very small lower-bound constants. The returned loss guarantee is deterministic and applies to the empirical objective. [Three-row upper bound](../Proofs/SeparableLogisticThermalTuning.lean) · [Three-row lower comparison](../Proofs/SeparableLogisticHighWindow.lean)

For every valid $n^2\varepsilon\ge1$, put $\beta=(1-2/c)_+$. The common rate is
$$
\Theta\!\left(1+(c-2)_+\Delta\min\!\left\{n,\frac{\max(1,\beta\log(2/\varepsilon))}{\varepsilon}\right\}\right).
$$
This covers the $H<3$ line above. A sharper statement about a single call applies when $n\varepsilon\le\log 2$. For $n=2$ the exact condition is $c<9$. For $n\ge3$ it is $c<2+2/(n-2)$. The sufficient direction holds at every valid accuracy. The proof bounds the least possible inner product of a row with the initial mean row. A dataset with one exceptional row attains the boundary. [First update](../Proofs/SeparableLogisticFirstScore.lean) · [Converse](../Proofs/SeparableLogisticFirstWitness.lean) · [All sample counts at $n^2\varepsilon\ge1$](../Proofs/SeparableLogisticPracticalUpper.lean)

## Comparing the powers for varying sample size, margin and accuracy

Let $U$ be the public sufficient budget and $D$ the public inclusive failure budget. Thus $D+1\le T\le U$ for the worst-case full-gradient complexity of the best allowed constant step. Write $c=(R/\gamma)^2$ and $S=\log(1/(n\varepsilon))/12$. For every real $k\ge1$, the following comparison holds when
$$
 n\ge5,\qquad 0<\varepsilon<n^{-2},\qquad
 \max(64,n)\le c\le1/\sqrt{\varepsilon},\qquad
 \big(c\ge n^{1+1/k}\quad\text{or}\quad cS\ge n^{2+1/k}\big),
$$
where the last disjunction applies in addition to all preceding conditions. The two budgets satisfy
$$
 \log(1+U)\le6400(2k+1)\big[10^{34}+\log(D+5)\big].
$$
The lower budget also satisfies $D\ge1$ here. Absorbing the universal additive term gives the pure power comparison $1+U\le(1+D)^{10^{39}(2k+1)}$. The high-precision estimate below has much smaller constants. At $k=1$ this covers every $c\ge\max(64,n^2)$ in the stated accuracy and margin range. At $k=2$ it also covers $c\ge\max(64,n^{3/2})$, and every $c\ge\max(64,n)$ with $cS\ge n^{5/2}$. Fixing $k$ gives a constant-factor comparison of **logarithms**. Allowing $k$ to grow can leave an unbounded ratio. [Comparison of the two public budgets](../Proofs/SeparableLogisticPairedClock/PowerComparison.lean)

There is a more informative common scale at high precision. If $1024(1+\log c)\le S$ and the preceding conditions hold, put $M=\min\{S,n\log(cS)\}$. Then
$$
 \frac{M}{400(2k+1)}\le\log(D+5),\qquad
 \log(1+U)\le16M.
$$
The first upper estimate uses the stopped GD bound with the step chosen from the scalar optimization problem. The other uses the finite-sample upper with exponent $n-2$. Taking the smaller estimate gives the two branches of $M$. At lower precision the direct upper is polynomial in $c$ and the existing hard instance supplies the margin term. The large additive constant comes from its conservative universal prefactor. [Upper estimates](../Proofs/SeparableLogisticPairedClock/PowerUpper.lean) · [Hard instances](SeparableLogisticLossGDLowerBound.md)

The lower estimate chooses the number of pairs after fixing the public parameters. Put $m=\lfloor\min\{\max(1,n/40),S/[16(1+\log c)]\}\rfloor$, $r=2m$, and $X=Sc/(16r^2)$. In the high-precision range $m\ge1$. The paired schedule already proves failure through its binomial budget for every allowed step. Of its $2m-1$ counted coordinates, $m-1$ pay a larger transition cost $K$. Giving each coordinate its own side of a rectangle inside the counting simplex proves a count at least $X^m$ after dividing by $K^{m-1}$, subject to the physical cap $\lfloor e^S\rfloor-4$. The chosen rank pays the initialization charge $r\log c$ and keeps enough pairs to compare $m\log X$ to $M$. This proves a uniform comparison of existing certificates and uses the same algorithm and hard datasets. [Binomial estimate](../Proofs/SeparableLogisticPairedClock/PowerCount.lean) · [Rank choice and lower estimate](../Proofs/SeparableLogisticPairedClock/PowerRank.lean)

For example, $c=n\log n$ and $\varepsilon=e^{-c}$ give $cS=n^{2+o(1)}$. Neither growth condition holds for any fixed $k$ along this family. The comparison also leaves open a polylogarithmic ratio of call counts in general within its own range.

## A uniform bound when three examples remain active

For every $n\ge4$, set $c=(R/\gamma)^2$ and $\ell=1+\log(8192nc^3/\varepsilon)$. The new term in the minimum over sufficient full-gradient call budgets is

$$
\left\lceil 2^{20}c^2\bigl(n+\log(16c)\bigr)\ell^2\right\rceil
  \bigl(1+\lceil16c\ell\rceil\bigr)^{n-4}.
$$
The algorithm compares budgets using the public parameters, chooses one positive constant step before seeing the dataset, and returns the stopped GD iterate. The formula applies to arbitrary interactions among the $n$ signed examples and requires no rank or generic-position assumption. Its sample dependence makes it most useful for small $n$. [Algorithm and tuning](../Algorithms/SeparableLogisticThreeRowRate.lean) · [Budget and convergence theorem](SeparableLogisticLossGD.lean) · [Connection to the actual GD iterate](../Proofs/SeparableLogisticThreeRow/Execution.lean)

| Parameters | Lower bound | Upper bound | Remaining gap |
| --- | --- | --- | --- |
| $n=4,\ \varepsilon=c^{-4},\ c\to\infty$ | $\Omega(c^2\log c)$ | $O(c^2\log^3 c)$ | At most $O(\log^2 c)$ |
| $n=5,\ \varepsilon=c^{-\kappa}$, fixed $\kappa>5$, $c\to\infty$ | $\Omega(c^3)$ | $O_\kappa(c^3\log^4 c)$ | At most $O_\kappa(\log^4 c)$. [Five-point proof](SeparableLogisticLossGDLowerBound.md#five-and-more-observations-at-polynomial-accuracy) |
| $n=5,\ \varepsilon=c^{-5},\ c\to\infty$ | $\Omega(c^3/\sqrt{\log c})$ | $O(c^3\log^4 c)$ | At most $O((\log c)^{9/2})$. |
| $n=5,\ \varepsilon=c^{-4},\ c\to\infty$ | $\Omega(c^{5/2}/\sqrt{\log c})$ | $O(c^3)$ | At most $O(\sqrt{c\log c})$. [Five-point lower proof](../Proofs/SeparableLogisticOneLink/Precision.lean) |
| $n=6,\ \varepsilon=c^{-4},\ c\to\infty$ | $\Omega(c^{5/2}/\sqrt{\log c})$ | $O(c^3)$ | At most $O(c^{1/2}\sqrt{\log c})$. |
| Fixed $n\ge6,\ \varepsilon=c^{-4n},\ c\to\infty$ | $\Omega_n(c^{\lfloor(n+1)/2\rfloor})$ | $O_n(c^{n-2}\log^{n-1}c)$ | Up to logs, the ratio is at most $c^{n-2-\lfloor(n+1)/2\rfloor}$ for fixed $n$. The lower power is three at $n=6$ and grows by one with each additional pair. |

For **every** valid four-example input, let $U$ be the published upper budget and $B$ the inclusive failure budget. The two Lean formulas satisfy
$$
 U\le 2^{35}\exp(10^{34})\bigl(1+\log(2/\varepsilon)\bigr)^3(B+1).
$$
The additive one accounts for failure at $B$ calls. When $H<4$ or $H\le c$, the proof obtains the same comparison without the cubic logarithm. When $H\ge4$ and $c<H$, it uses the new upper term and the earlier lower construction. This proves a polylogarithmic ratio in reciprocal accuracy uniformly in $c$. The constant is very large. The cubic factor can also be polynomial in $\Lambda=\log(1/(2n\varepsilon))$, so sharp joint dependence on $c$ and $\Lambda$ remains open at extreme precision. [Comparison of both public budgets](../Proofs/SeparableLogisticThreeRow/Comparison.lean)

For four examples the gain survives taking the minimum over the earlier upper budgets. For example, at $\varepsilon=c^{-4}$ the old fixed-sample counting term has at least cubic growth in $c$. Its binomial sum includes all terms for large $c$. Its alternative $cH/V$ has $H=c^2$ and $V=1+o(1)$. For the old contact bound, choose the first dyadic $h\ge c^{11/4}$. The ruler construction gives $W(131072h,c)\gtrsim h^{10/11}$ by taking $d=\lfloor\log_{2048} h\rfloor$, whose price $4096d+4$ is below $c$ eventually. Thus $h\varepsilon W(131072h,c)\gtrsim c^{5/4}$, so the old first-crossing scale is at most $2c^{11/4}$. Its displayed call budget is at least a constant times $c^{9/4}$. The lower comparison in the table uses three active examples padded to four, with $H/c=c$. [Earlier upper formula](https://github.com/k3nfalt/longtails/blob/eff33befbdfb3852bb3952da71ac872e68b2cda6/LongTails/Theorems/SeparableLogisticLossGD.lean) · [Ruler bound](../Proofs/SeparableLogisticIsotonic/Ruler.lean) · [Paired lower bound](SeparableLogisticLossGDLowerBound.md)

For fixed $n\ge6$ at $\varepsilon=c^{-4n}$, the old fixed-sample term has order $c^{n-1}\log^{n-1}c$. At fixed $n$ the binomial sum again saturates, and $H=c^{2n}$ with $V=1+o(1)$. Taking a dyadic $h$ between $c^{3n}$ and $2c^{3n}$ gives $h\varepsilon W(131072h,c)\gtrsim c^{19n/11}$. The old contact budget is consequently $\Omega(c^{n+1})$. This explains the choice of precision in the table. At $\varepsilon=c^{-4}$ and fixed $n\ge5$, the earlier $O_n(cH)$ estimate already gives $O_n(c^3)$. [Earlier public budget](https://github.com/k3nfalt/longtails/blob/eff33befbdfb3852bb3952da71ac872e68b2cda6/LongTails/Theorems/SeparableLogisticLossGD.lean)

The proof uses the cumulative sigmoid weight $S$ along the normalized GD trajectory. At a block's start some row has score at least $g^2 S$, where $g=\gamma/(2R)$. Score changes are bounded by the increase in $S$. If the increase in $2S+4g^{-2}\log S$ across a block is below one, that same row stays below the prescribed weight cutoff and every row has nonnegative score throughout the block. This supplies the interval needed in the heavy-step argument proposed on PR #299. For more than four rows the proof recursively removes further rows, charging their combined effect at a single threshold for the entire horizon. [PR #299 argument](https://github.com/k3nfalt/longtails/pull/298#issuecomment-7435881951) · [Cold row and interval count](../Proofs/SeparableLogisticThreeRow/ColdCover.lean) · [Successive reductions](../Proofs/SeparableLogisticThreeRow/Extraction.lean)

On the resulting interval, the three retained rows start with scores inherited from all earlier updates. Subtracting the small subsequent displacement of the other rows yields exact three-row score increments. A bounded shift of the scores preserves feasibility. The three-row dual weights give a monotone weighted sum of scores. Within one factor of two in that sum, normalizing by its starting value bounds the mass available for pair excursions. Each completed excursion pays for its duration from this mass, and the final incomplete excursion has a direct length bound. Counting across the possible doublings gives the quadratic dependence on the accuracy logarithm at four rows. The proof allows simultaneous activations. [Removal of inactive updates](../Proofs/SeparableLogisticThreeRow/ReducedTrajectory.lean) · [Three-row excursion estimate](../Proofs/SeparableLogisticThreeRow/GramOrbit.lean) · [Count across potential levels](../Proofs/SeparableLogisticThreeRow/BandCount.lean)

Wen, Wen and Teng’s Corollary 3 already gives accuracy-logarithm degree $n-2$ at fixed $n,\gamma$ and dimension $d\ge n$, with constants depending on both $n$ and $\gamma$. The change here concerns the joint dependence on margin and accuracy. At four full-rank normalized rows and large $c$, Gong and Li’s Proposition B.13 has $\nu_h=2$. At $h=2,\ \eta=c^4$, its explicit transition bound has order $c^4\log^3 c$ from equations (29), (33), and (91). Musat and Boumal's dataset-dependent large-step guarantee uses an additional trajectory parameter. Our step uses only $n,R,\gamma,\varepsilon$. The comparison above counts queries in exact arithmetic, including the gradient and loss-threshold bit. It leaves open the multiplicative constants and logarithms in the four-point family, and the joint problem with growing $n$. [Wen, Wen and Teng, Corollary 3](https://arxiv.org/html/2610.01459v1) · [Gong and Li, Proposition B.13](https://arxiv.org/html/2610.06675v1#A2.SS4) · [Musat and Boumal, Theorem 5.1](https://arxiv.org/html/2610.26748v1)


## Uniform comparison at high precision and growing inverse margin

Let $\Lambda=\log(1/(2n\varepsilon))$. For every $n\ge10c$, $0<\varepsilon<n^{-2}$, and $128\le c\le\log\Lambda$, let $U$ and $B$ denote the public sufficient and inclusive failure budgets. The comparison of the two Lean definitions gives
$$
                 B<T\le U\le 2^{180}\Lambda^{33}(B+1).
$$
The exponent 33 and multiplier $2^{180}$ are universal, including at integral $c$ and when $c$ grows with $n$ and accuracy. Up to universal powers of $\Lambda$, the common rate is
$$
                nc+\left(\frac{\Lambda}{c\log c}\right)^c .
$$
For the unrounded comparison put $s=\lfloor c\rfloor-3,\ q=\lfloor\log_2(s+1)\rfloor,\ M=\Lambda/(2^{16}(s+1)q)$. The sufficient budget is at most $2^{35}(1+nc+\Lambda^{33}M^s)+1$; the failure budget is at least $\max\{\lfloor nc/2^{143}\rfloor,\lfloor M^s\rfloor\}$. Replacing $M^s$ by the displayed expression with exponent $c$ costs at most $\Lambda^{21}$. These comparisons use the budgets governing the original GD execution. [Comparison and change of parameters](../Proofs/SeparableLogisticIsotonic/HighPrecision/Comparison.lean) · [Upper estimate](../Proofs/SeparableLogisticIsotonic/HighPrecision/UpperEstimate.lean) · [Lower construction](SeparableLogisticLossGDLowerBound.md#uniform-comparison-at-high-precision)

The upper proof counts positive scalar sequences extracted from the GD trajectory. A sequence $a_1,\dots,a_N\in[1,A]$ must keep every prefix test $\sum_i[1-(a_i v_i-1)^2]$ below $c$ for positive nondecreasing $v_i$. Split at the first prefix reaching half the total mass. A prefix with no atom larger than $1-\delta$ times its mass pays at least $1+\delta$, and both remaining masses are at most half the original. If it contains such an atom, the prefix before that atom has mass at most $\delta$ times the original. A constant test through the atom charges at least $1-4\delta^2$ and leaves the entire suffix available to a single subsequent test. Matching the constant prefix slope to a lower bound on all future slopes makes the concatenated test admissible. For $P>1,\ 0<\delta\le1/4$, the resulting count is bounded by $(2/\delta+1)(Ac)^u P^c$, where
$$
u=\max\left\{\frac{\log(1+P^{-1-\delta})}{\log 2},
              \frac{-\log(1-P^{-1+4\delta^2})}{\log(1/\delta)}\right\}.
$$
With $P=128\Lambda/((s+1)q)$ and $\delta=1/(2\sqrt{\log P})$, the factor from $(Ac)^u$ is absorbed by a fixed power of $\Lambda$. [Prefix tests](../Proofs/SeparableLogisticIsotonic/HighPrecision/PrefixTests.lean) · [Two-case length proof](../Proofs/SeparableLogisticIsotonic/HighPrecision/WordLength.lean) · [Exponent and step execution](../Proofs/SeparableLogisticIsotonic/HighPrecision/Execution.lean) · [Choice of exponent](../Proofs/SeparableLogisticIsotonic/HighPrecision/PriceChoice.lean)

Fixed-sample upper bounds with powers or constants depending on $n$ do not give this uniform comparison. An alternative derivation uses the free level parameter of the charged-level formula developed on PR #299, taking $s=\lfloor c\rfloor-3$ also immediately above integers. The scalar argument here also applies to other choices of $P,\delta$ outside the comparison range. For example, $n=2^{30}k^4,\ \varepsilon=e^{-k^3},\ c=k+n^2/((n-k)^2-k)$ has $\log\Lambda\sim3\log k$ and $c\sim k$, so this matching theorem leaves that family open. [Wen, Wen and Teng, Corollaries 2–3](https://arxiv.org/html/2610.01459v1) · [Gong and Li, Proposition B.13](https://arxiv.org/html/2610.06675v1#A2.SS4) · [Free level bound, PR #299](https://github.com/k3nfalt/longtails/blob/f60404982a3d622f846a63a89067affeb29ff47c/LongTails/Proofs/SeparableLogisticChargedLevelFormula.lean)

### A wider interval with a universal exponent

Write $z=\log\Lambda$ and $Q=\log z$ in this section. Throughout $\Lambda>1$, $Q\ge64$, $128\le c\le zQ$, and $n\ge10c$,
$$
                         B<T\le U\le 2^{185}\Lambda^{48}(B+1).
$$
This estimate holds at every positive accuracy satisfying the displayed conditions. To see how much wider the interval is, take $z\to\infty$, $c=zQ$, $n=\lceil10c\rceil$ and $\varepsilon=\exp(-e^z)/(2n)$. The previous endpoint was $c=z$. The explicit threshold on $Q$ makes this an asymptotic result. [Uniform comparison](../Proofs/SeparableLogisticIsotonic/HighPrecision/UniformComparison.lean)

A more quantitative comparison holds for $\Lambda>1$, $Q\ge64$, $c\ge128$, $2^{16}c^2z\le\Lambda$ and $n\ge\max(10c,20z)$. In this larger region set
$$
P=1+nc+\left(\frac{e\Lambda}{c(Q+\log Q+1)}\right)^c.
$$
The lower budget satisfies $P\le2^{145}\Lambda^9 e^{20c/Q}(B+1)$, and the upper budget satisfies $U\le2^{45}e^{2c/Q}P$. A direct comparison gives $U/(B+1)\le2^{185}\Lambda^{10}e^{24c/Q}$. For $\log n>2cz$, the separate estimates $B\ge\lfloor nc/2^{143}\rfloor$ and $U\le2^{37}(1+nc)$ give $T=\Theta(nc)$ with universal constants. For $n=2^{30}k^4$, $\varepsilon=e^{-k^3}$ and $k\le c\le k+2$, the ratio bound is $\mathrm{poly}(k)\exp(O(k/\log\log k))$. A polylogarithmic match on that family remains open. [Budget comparisons](../Proofs/SeparableLogisticIsotonic/HighPrecision/UniformComparison.lean) · [Sample estimate](../Proofs/SeparableLogisticIsotonic/HighPrecision/TournamentRate.lean)

The upper proof strengthens the charge at a dominant entry of the scalar sequence. If the mass of its preceding prefix is a fraction $x$ of the total, a single admissible slope test charges at least $1+2x(1-x)$ in the marker case. Keeping this dependence on $x$ in the recursion gives the denominator $Q+\log Q+1$ in the comparison profile. The lower proof realizes a family of sequences on interacting logistic examples. The differing costs of interactions enter through their geometric mean over a balanced elimination tree. The construction covers every permitted constant step and the stopping rule of the supplied setup. [Upper recursion](../Proofs/SeparableLogisticIsotonic/HighPrecision/MarkerPotential.lean) · [Choice of exponents](../Proofs/SeparableLogisticIsotonic/HighPrecision/MarkerEstimate.lean) · [Hard instances and budget](SeparableLogisticLossGDLowerBound.md#balanced-elimination-at-high-precision)

Gong and Li's Proposition B.13 already gives factorial dependence in an upper estimate for reaching loss $1/\eta$ at sufficiently large $\eta$. Wen, Wen and Teng analyze transition time at fixed sample size and give matching powers of $\log\eta$ in their margin regime. Neither comparison supplies the lower bound here for an accuracy fixed before the algorithm chooses its step, with constants uniform as the sample size and inverse margin grow together. The criterion here is empirical logistic loss, with exact gradient and loss-threshold information. [Gong and Li, Proposition B.13](https://arxiv.org/html/2610.06675v1#A2.SS4) · [Wen, Wen and Teng, Theorem 1 and Corollaries 2–3](https://arxiv.org/html/2610.01459v1)

### Transition from sample-linear complexity

Fix $a>1$ and require $\log(2/\varepsilon)=(\log n)^a$. Put $k=a-1$, $x=\log\log n$, $b_*=1+\log k$, and
$$
c_b=\frac{\log n}{kx+\log x-\log\log x+b}.
$$
The sample size may grow without bound. For every sufficiently large $n$, the following comparisons hold for the minimum sufficient worst-case budget $T$ over public constant steps. The constants in the first row are universal. The threshold on $n$ may depend on the fixed parameters of each row.

| Range of inverse squared margins | Oracle calls |
|---|---|
| $128\le c\le c_{b_*}$ | $nc/2^{143}<B+1\le T\le U\le2^{38}(1+nc)$. This includes the endpoint. |
| $c=c_b$ for any fixed $b<b_*$ | $\log(T/(nc))/c\to b_*-b$. More explicitly, $B+1>nc\,e^{\delta c}$ and $U\le 2^{38}(1+nc)e^{\eta c}$ for any fixed $\delta<b_*-b<\eta$. |
| $c_b<c\le\Lambda/(2^{16}\log\Lambda)$ for fixed $b<b_*$ | $B+1>nc\,e^{\delta c}$ for every fixed $\delta<b_*-b$, where $\Lambda=\log(1/(2n\varepsilon))$. |

The last two rows use the same fixed $b$. The theorem does not determine a constant-factor or polylogarithmic rate throughout those rows. For example, take $a=3/2$. Decreasing the denominator of $c_{b_*}$ by one increases the necessary count from $\Theta(nc)$ to at least $nc\exp(c/2)$ for all sufficiently large $n$. The table uses an exact training-loss threshold and counts one full-gradient and threshold query per update. [Public budget comparisons](../Proofs/SeparableLogisticIsotonic/HighPrecision/SampleComparison.lean) · [Lower construction and assumptions](SeparableLogisticLossGDLowerBound.md#balanced-elimination-at-high-precision)

For any comparison value $C\ge c\ge1$, set $M=\log(131072\max(n,2C/\varepsilon)C)/C$, $q=\log\log M$, and $J=q+\log q+1$. When $M>0$ and $\log M\ge128$, the scalar recursion gives
$$
U\le 2^{35}\left[1+nc+5\left(e\left(1+\frac{M}{J}\right)\right)^C\right]+1.
$$
The argument uses $C$ to bound the length of the trajectory generated by the step selected at the actual $c$. For the first row take $C=c_{b_*}$. The denominator $J$ determines whether the nonsample term fits within $n$ at the endpoint. On the lower side the exact-radius, exact-margin construction retains enough transfer steps to reverse that comparison for each fixed $b<b_*$. The result describes the onset of costs larger than $nc$ at superpolynomial precision. General accuracies and offsets $b$ varying with $n$ can leave gaps. [Adaptive upper estimate](../Proofs/SeparableLogisticIsotonic/HighPrecision/AdaptivePrice.lean) · [Exact endpoint](../Proofs/SeparableLogisticIsotonic/HighPrecision/SampleEndpoint.lean) · [Lower estimate](../Proofs/SeparableLogisticIsotonic/HighPrecision/TournamentFrontier.lean)

The earlier partial binomial sum already identifies the leading scale $c\sim\log n/(k\log\log n)$ at which the sample term stops dominating. The charged sum on PR #299 also saves a factor of order $\log\log(M)$ per level in its upper estimate. Matching powers or that per-level order alone leaves a constant inside a base raised to $c$. The two-sided comparison above locates the additive constant $1+\log k$ in the denominator and quantifies the exponential change in the actual number of calls across it. Gong and Li's Proposition B.13 counts large-step trajectories up to a step-dependent loss; the present lower estimate holds against every public constant step for the prescribed accuracy. [Earlier partial sum](SeparableLogisticLossGD.lean) · [Charged upper estimate on PR #299](https://github.com/k3nfalt/longtails/blob/f60404982a3d622f846a63a89067affeb29ff47c/LongTails/Theorems/SeparableLogisticLossGDChargedRank.md) · [Gong and Li, Proposition B.13](https://arxiv.org/html/2610.06675v1#A2.SS4)

## How the algorithm attains the three-row bound

In the fifth line of the table the explicit upper budget is
$$
\left\lceil c\min\{2144H,\;2^{62}c[1+\log\max(1,H/c)]\}\right\rceil.
$$
When the first term wins, take $\eta=H/R^2$. At $n\le H$ the cumulative sigmoid weights before entry to stable descent are bounded by separation and a squared-distance estimate. Once the loss is at most $1/(8H)$, a reciprocal-loss estimate pays for reaching $\varepsilon$. This step and the ceiling $\lceil2144cH\rceil$ also give the last line of the table. [Entrance and stable descent](../Proofs/SeparableLogisticStableTail.lean) · [Actual stopped execution](../Proofs/SeparableLogisticUniformHitting.lean)

When the second term wins, $4c\ge32^{64}$, and $H\le(4c)^2$, set $B=H^2/(4c)$ and $\eta=3B/R^2$. The proof follows stretches during which one of the three rows has negligible sigmoid weight. Comparing scores at two contacts of the active pair bounds the displacement of the longer row in terms of the weight spent by the shorter row. At the third row's return, a projection cancels its adverse motion against the pair. The costs of the completed stretches sum against changes in the logarithm of accumulated weight. Direct charges early in the run and stable descent late in the run cost $O(c^2)$. Outside this tuning range the public algorithm compares the square-root step with the finite-sample three-row step. [Two-row stretch](../Proofs/SeparableLogisticThermalPure.lean) · [Cost of a return](../Proofs/SeparableLogisticThermalComplete.lean) · [Summation](../Proofs/SeparableLogisticThermalGlobal.lean) · [All tuning cases](../Algorithms/SeparableLogisticThermalRate.lean)

At $c=33/4$ the upper proof treats the nearly degenerate configuration where two rows can remain active after initialization. A segment-margin inequality controls their negative inner product, and a bound on total sigmoid weight forces two consecutive small updates within $10^8$ calls. Just above the threshold the same geometric estimate bounds the adverse inner product by a quantity of order $c-c_0$, leading to the denominator $\log(1/(c-c_0))$. [Critical geometry](../Proofs/SeparableLogisticCriticalSegment.lean) · [Threshold and equality](../Proofs/SeparableLogisticTripleHitting.lean) · [Approach from above](../Proofs/SeparableLogisticBoundaryUpper.lean)

For $c>6$ and $n\varepsilon<\log 2$, the independent binomial bound counts changes across ranks for the same public constant-step rule. A subsequent upper bound charges updates within each rank and accelerates the count further at growing rank. At $c=C_k(n)$, $n=2^{30}k^4$, $\varepsilon=\exp(-k^3)$, the comparison with the known lower construction still leaves a factor depending exponentially on $k$. [Binomial upper bound](https://github.com/k3nfalt/longtails/blob/c2b99cdb1e76a0304906dd60a65aa670055f326e/LongTails/Theorems/SeparableLogisticLossGDBinomialRank.md) · [Charged count and growing-rank example](https://github.com/k3nfalt/longtails/blob/c2b99cdb1e76a0304906dd60a65aa670055f326e/LongTails/Theorems/SeparableLogisticLossGDChargedRank.md)

## Growing samples and high accuracy

Write $z=\log n$ and $c=(R/\gamma)^2$. Consider the joint regime

$$
z\ge10^{10},\qquad 2^{31}z\le c\le 2z^4,\qquad
n^{-19/5}\le\varepsilon\le n^{-2}.
$$

Let $T_*$ be the minimum sufficient worst-case number of queries over all public positive constant steps. Put $M=\max(z^2,c/2)$, $w=1+\max(0,\log(z/\sqrt c))/4$, $d=\lceil 2^{18}\max(1,z^2/(2cw))\rceil$ and $S=c/(h_*\varepsilon)$. The two results give

$$
\max\!\left\{\left\lfloor nc/2^{143}\right\rfloor,\left\lfloor S/(2^{3d+143}M^5 z)\right\rfloor\right\} < T_*
\le \left\lceil 2^{35}(1+nc+S)\right\rceil .
$$

The upper theorem offers this budget at every valid sample size, margin and accuracy. The $nc$ term matters near $H=1/\sqrt\varepsilon=n$. At $n\varepsilon\le1$ an independent two-row-type construction supplies the necessary $nc/2^{143}$ term. At the smaller accuracies $n^{-19/5}\le\varepsilon\le n^{-11/5}$ the scalar term $S$ dominates $nc$ and the upper budget is at most $\lceil2^{37}S\rceil$. The comparison across the wider band combines the existing sample lower bound with the scalar lower bound. [Upper theorem](SeparableLogisticLossGD.lean) · [Sample lower bound](../Proofs/SeparableLogisticIsotonic/RowCapacity.lean) · [Joint comparison](../Proofs/SeparableLogisticIsotonic/CapacityInterval.lean)

At all valid accuracies in the displayed margin range, the lower theorem now uses the smaller of the target-accuracy profile and the length of a sequence that can be realized within the sample budget. They give the full $S$ term whenever $h_* Mz\le n^2$. More generally, for $n\le H\le n^2$, it suffices that $HMz\cdot 8c\exp(16z\sqrt{8z/c})\le n^2$. In particular, for every fixed $\delta>0$ and $c/z\to\infty$ within the price range the comparison eventually covers the entire interval $n\le H\le n^{2-\delta}$. At lower accuracies the expression can stop growing with $1/\varepsilon$. A constant-factor match at every accuracy remains open. [Lower budget and proof](SeparableLogisticLossGDLowerBound.md#a-lower-bound-when-the-sample-size-and-inverse-margin-grow-together)

At $\varepsilon=n^{-4}$ and $c=z^2$, the new lower bound reaches $\Omega(n^2\exp(-24\sqrt z)/z^{14})$. It improves the preceding lower budget by $\exp(\Omega(\sqrt z))$ for sufficiently large $z$. The four-part construction below subsequently gives a polylogarithmic comparison at the same parameters. [Boundary result and prior-budget comparison](SeparableLogisticLossGDLowerBound.md#a-lower-bound-when-the-sample-size-and-inverse-margin-grow-together)

For $c\ge z^2/2$, $d=2^{18}$ and the upper-to-lower ratio is $O(zM^5)$. This gives $O(z^{11})$ on $z^2/2\le c\le2z^2$ and $O(z^{27/2})$ at $c=z^{5/2}$ for sufficiently large $z$. For $c<z^2/2$, the ratio grows as at most $z^{11}\exp(O(z^2/(cw)))$. Within the displayed band, it remains polylogarithmic down to $c=z^2/[\log z\,(1+\log\log z)]$ for $z\ge10^{12}$. At that lower edge the preceding comparison allowed $\exp(O(\log z\log\log z))$. At $\varepsilon=n^{-3}$ and $c=z^{3/2}$ the exponent drops from $O(\sqrt z)$ to $O(\sqrt z/\log z)$. A polylogarithmic guarantee at that point and a uniform constant-factor guarantee across the band remain open. The prefactors and sample-size thresholds are large. [Explicit polylogarithmic range](../Proofs/SeparableLogisticIsotonic/VariableReserve.lean) The public budgets take the better of this estimate and the earlier estimates. [Upper theorem](SeparableLogisticLossGD.lean) · [Lower theorem](SeparableLogisticLossGDLowerBound.lean)

A second lower bound exploits variation with the margin while keeping $n$ and $\varepsilon$ fixed. Write $h(v)$ for the same dyadic scale at inverse squared margin $v$. At the physical price $c\le z^2$, set $u=c-100z/w$. Whenever $u\ge2^{31}z$, the lower theorem also proves failure through $\lfloor u/[2^{143}h(u)\varepsilon z^{11}]\rfloor$. This takes the larger of two necessary budgets for the same data class. At a price where $h(u)$ and $h(c)$ differ by only a polynomial in $z$, the upper and lower are within polylogs. [Lower construction](../Proofs/SeparableLogisticIsotonic/PairedPrices.lean)

For every fixed $\kappa\ge2$, let $\varepsilon=n^{-\kappa}$ and $z=\log n$. At sufficiently large $n$ the two budgets match within a fixed power of $z$ **at every margin** in $z^{3/2}/\log z\le c\le2z^4$. In particular this holds at $c=z^{3/2}$. The previous comparison had a polynomial ratio outside an exceptional subset of $[z^{3/2},2z^{3/2}]$ and a pointwise ratio of $\exp(O_\kappa((\log z)^2))$. A counting argument partitions the test-slope range once and bounds the change in the physical dyadic crossing after paying the lower construction's $O_\kappa(\sqrt c)$ margin cost. At $c=z^b$, $1<b<3/2$, the resulting ratio is at most $\mathrm{poly}_\kappa(z)\exp(O_\kappa(z^{3/2-b}))$. The comparison leaves a constant-factor gap even at $b=3/2$. [Pointwise comparison and explicit ratios](SeparableLogisticLossGDLowerBound.md#pointwise-comparison-at-intermediate-margins) · [Comparison of the public budgets](../Proofs/SeparableLogisticIsotonic/CutBudgetComparison.lean)

The scale $h_*$ uses only the public parameters. For $A\ge1$, let $W(A,c)$ be the maximum length of a sequence $1\le a_i\le A$ such that for every prefix of length $l$ and every $0<v_1\le\cdots\le v_l$,

$$
\sum_{i=1}^l \big[1-(a_i v_i-1)^2\big]\le c .
$$

Testing the constant slope $1/A$ bounds the length by $\lfloor Ac\rfloor$. Thus $W$ has a finite specification. For each candidate length the test and its negation involve finitely many real polynomial inequalities, so real quantifier elimination gives an in-principle computation. Take $h_*$ to be the first member of $n,2n,4n,\ldots$ with $h_*\varepsilon W(131072h_*,c)\ge c$. Length one is feasible, so the search terminates. The public step is $\max(n,h_*/2)/R^2$ when its proved count improves on the earlier step choices. The arithmetic to tune the step may be expensive. The oracle model counts every full-gradient and loss-test call together as one query. [Step and scalar inequalities](../Algorithms/SeparableLogisticContactStep.lean) · [Setup and update rule](../Setups/SeparableLogisticLossGD.lean)

For any dataset with the given exact radius and maximum margin, the proof extracts a scalar sequence from the GD trajectory before it reaches low loss. Each prefix inequality follows from projection on the separating direction and an estimate of cumulative gradient motion. The number of extracted amplitudes is bounded by $W$. Once the loss is at most $1/(8h)$, for normalized step $h=\eta R^2$, stable descent costs at most $\lceil32c/(h\varepsilon)\rceil$ more calls. Balancing these two costs proves the upper bound for the actual stopped iterate. The lower theorem constructs nonlinear logistic objectives with exactly $n$ signed rows to realize a sufficiently long sequence, uniformly over all public constant steps. [Trajectory extraction and stable phase](../Proofs/SeparableLogisticIsotonic/ThermalEnvelope.lean) · [Dyadic balancing](../Proofs/SeparableLogisticIsotonic/Balance.lean) · [Hard instances](SeparableLogisticLossGDLowerBound.md)

At $\varepsilon=n^{-3}$, the earlier constant-factor matches still apply for $100/49<c\le (\log n)/16$ and $c\ge(1+\log(1/\sqrt\varepsilon))^3$ for sufficiently large $n$. The new comparison covers the upper part of this transition up to polylogarithmic factors down to $c=z^{3/2}/\log z$ for sufficiently large $n$. Universal constant-factor tightness remains open at $c=z^{3/2}$ inside the new strip, at intermediate prices below its lower endpoint, and in the joint fixed-$n\ge4$ example $1/\sqrt\varepsilon=c\sqrt{\log c}$ as $c\to\infty$. [Earlier estimate across scales](../Proofs/SeparableLogisticGainCount.lean) · [Transport lower bound](../Proofs/SeparableLogisticFineProfile.lean)

For $n^{-3}<\varepsilon\le n^{-2}$ the lower construction can start its scalar sequence at $m=\varepsilon^{-1/3}$ and realize it on exactly $n$ observations. Put $V=-\log(\varepsilon)/3$. In the transition range $2^{33}V\le c\le 2V^4$, $2^{31}\log n\le c$ and $V\ge10^{10}$, the upper and lower budgets match within a fixed power of $\log n$ whenever $c(\log V)^2\ge V^2$. The pointwise bound above extends the polynomial ratio to $c\ge(\log n)^{3/2}/\log\log n$ in this window. These statements use universal constants over the given interval. [Lower-bound comparison on the physical sample](SeparableLogisticLossGDLowerBound.md#accuracy-between-the-inverse-square-and-inverse-cube-of-the-sample-size)

The sample-linear upper counts high-mass updates directly and subdivides the remaining low-mass intervals. Moving down one side of a subdivision reduces the remaining squared separator norm. Counting paths with bounded reductions gives a partial binomial sum. In the intermediate-margin range, a separate analysis compares the mass spent on a sequence of dyadic scales with the separation budget and permits a larger constant step. Each branch of the public budget is tied to the actual iterate count for its chosen step. The earlier PR proved the sample-linear regime through $(\log n)/(64\log\log n)$ and the $cH$ regime through $e^H$ under this specialization. Its upper bound at $c=(\log n)^2$ was $O(cH)$. [Binomial count](../Proofs/SeparableLogisticBinomialRegime.lean) · [Step multiplier](../Algorithms/SeparableLogisticDistributionRate.lean) · [PR #295 at its research commit](https://github.com/k3nfalt/longtails/blob/193c905c57233a70a4e771f045d5b0b63dd87c71/LongTails/Theorems/SeparableLogisticLossGD.md)

## Comparison with primary results

For $z=\log n\ge10^{10}$, $n^{-6}\le\varepsilon\le n^{-3}$ and $z^2\le c\le2z^4$, the sufficient count is $O(X)$ with $X=c/[h(c)\varepsilon]$. The four-part hard instance gives a necessary count greater than $X/(2^{786456}z^{4868})$ in this whole window. This closes the comparison up to powers of $\log n$ there, including $H=n^2$ and $H=n^3$, with a large remaining gap to constant factors. [Lower theorem and derivation](SeparableLogisticLossGDLowerBound.md#a-uniform-polylogarithmic-comparison-beyond-the-sample-capacity-cutoff) For $2^{33}z\le c<z^2$ in the same accuracy interval, the lower theorem also gives a pointwise polylogarithmic match when $c(\log z)^2\ge z^2$. The pointwise comparison above also covers $c=z^{3/2}$ within a fixed power of $z$. [Rates below the quadratic inverse-margin threshold](SeparableLogisticLossGDLowerBound.md#below-the-quadratic-inverse-margin-threshold) For every fixed $\kappa>6$, $\varepsilon=n^{-\kappa}$, $c(\log z)^2\ge z^2$ and $c\le2z^4$, the upper budget also matches the lower up to a fixed power of $z$ for sufficiently large $n$. The power and the threshold in $n$ depend on $\kappa$. The pointwise comparison for the tree also includes $c=z^{3/2}$ for every fixed $\kappa>6$. Constant-factor tightness remains open there. [Precision-dependent comparison](SeparableLogisticLossGDLowerBound.md#arbitrary-fixed-polynomial-precision)

Musat and Boumal give the generic $O(c\max(n,H))$ tuned-step upper bound. Proposition A.1 gives the binary margin and step normalization. Their Theorem 5.1 uses a trajectory-dependent gap for a fixed dataset. The public parameters here determine one choice of step for every dataset with the specified exact radius and margin. The improvements include the joint three-row law, the equality case of its threshold, and the growing-sample intermediate upper estimate. [Musat and Boumal, October 2026 preprint, Theorem 4.1, Corollary 4.2 and §5](https://arxiv.org/html/2610.26748v1)

Gong and Li's Proposition B.13 gives, for three full-rank rows and their auxiliary parameter $h=2$, the normalized upper count $1920c^3(3+2\log(4c))\log\eta$ above their step-size threshold. In the high-precision regime where $\eta=1/\varepsilon$ satisfies that threshold, the present upper count is $O(c^2\log(1/\varepsilon))$, with further improvement near $H=c$. Wen, Wen and Teng give the fixed-sample polylogarithmic dependence, including logarithmic dependence at three observations. Their transition-time lower target depends on $\eta$. Crawshaw and Liu's large-step upper analysis concerns planar data. The supplied setup includes rank-three triples and permits every positive public constant step. All guarantees here use exact real arithmetic and an exact empirical-loss test. [Gong and Li, preprint, Proposition B.13](https://arxiv.org/html/2610.06675v1#A2.SS4) · [Wen, Wen and Teng, preprint, Theorem 1 and Corollaries 2–3](https://arxiv.org/html/2610.01459v1) · [Crawshaw and Liu, COLT 2026, §§2–3](https://proceedings.mlr.press/v336/crawshaw26a.html)

## A faster upper bound for weakly positive signed inner products

Let $a_i$ denote the signed observations. Suppose that $\langle a_i,a_j\rangle\le\gamma^2/8$ for every distinct pair. This includes pairwise obtuse observations of unequal lengths. The algorithm starts at zero and uses one positive constant step determined by $n,R,\gamma,\varepsilon$. It queries the full gradient and stopping bit at each iterate. [Setup](../Setups/SeparableLogisticLossGD.lean) · [Stopped execution](../Proofs/SeparableLogisticMarked/Execution.lean)

Put $g=\gamma/(2R)$, $m=\min(1/2,n\varepsilon/2)$, $v=10^{12}(n+1)/(g^2m)$, and $q=128(n+1)\log v$. Choose $\eta=n v^{32(n+1)}/R^2$. With $a=(g/2)^2$, the returned iterate has loss at most $\varepsilon$ within

$$
\left\lceil\frac{[10^4(n+1)(q+1)]^n}{[a(2-a)]^{\lfloor n/2\rfloor}}\right\rceil+
\left\lceil\frac{4n}{g^2}\right\rceil
$$

oracle calls. At fixed $n\ge2$, the upper bound grows as $O_n(c^{\lfloor n/2\rfloor}[1+\log(c/\min(1,n\varepsilon))]^n)$. The displayed ceilings give the dependence when $n$ grows. The step can be very large and the oracle uses exact real arithmetic. [Step and count](../Proofs/SeparableLogisticMarked/Tuning.lean)

The proof marks each iteration at which every signed score is nonnegative. Each unmarked iteration contributes at least $1/2$ to the cumulative sum of the sigmoid weights. The analysis of the marked iterations keeps every intervening gradient update in the score identities. This avoids restarting the bound each time a signed score crosses zero. For an obtuse comparison matrix the cost of deleting a row is controlled by its diagonal inverse entry, the determinant of the complementary principal minor divided by the determinant of the matrix. These ratios cancel through recursive deletions. The normalized matrix with unit diagonal, nonpositive off-diagonal entries, and separator margin $h$ has spectrum in $[h^2,2-h^2]$ and trace $n$. Its determinant is therefore at least $[h^2(2-h^2)]^{\lfloor n/2\rfloor}$. Setting positive off-diagonal entries to zero preserves enough separation on the stated class to use $h=g/2$. [Iteration count](../Proofs/SeparableLogisticMarked/MarkedRecursion.lean) · [Determinant bound](../Proofs/SeparableLogisticMarked/Spectrum.lean) · [Recursive deletion](../Proofs/SeparableLogisticMarked/Determinant.lean) · [Comparison with the signed data](../Proofs/SeparableLogisticMarked/Comparison.lean)

At five points and $\varepsilon=c^{-4}$ the count on this class is $O(c^2\log^5 c)$. The unrestricted lower theorem gives $\Omega(c^{5/2}/\sqrt{1+\log c})$ at the same parameters for sufficiently large $c$. Thus datasets in this class alone cannot witness that worst-case lower bound against all public steps. The unrestricted upper bound is still cubic up to logarithms. The comparison here gives no matching lower bound for the restricted class. Musat and Boumal's uniform upper bound is cubic at these parameters, while their large-step bound for a fixed dataset uses a dataset-dependent separation parameter. [Unrestricted lower bound](SeparableLogisticLossGDLowerBound.md) · [Musat and Boumal, Corollary 4.2 and §5](https://arxiv.org/html/2610.26748v1)

## Adverse pairs that separate the data together

Let $x_i=z_i/R$, $G_{ij}=\langle x_i,x_j\rangle$ and $c=(R/\gamma)^2$. Suppose $\|x_i\|\ge1/2$ for every row. Fix $a,A\ge0$ and $r>0$. For every ordered pair with $G_{ji}<-a$, suppose there is a coefficient $0\le l\le A$ such that $G_{kj}+lG_{ki}\ge r$ for every $k$. This tests whether two observations whose updates interfere can together separate the entire sample. The coefficients may vary by ordered pair. Only the proof uses them.

For any public $B\ge1$, start GD at zero, use the constant step $Bn/R^2$ and return its stopped iterate. Set $S=804nc$ and $q=\log(3200Bn^3)$. The proved number of full-gradient calls is at most
$$
1+\left\lfloor 4 S+3200 n^2\left[2+
\frac{100n(\sqrt B+(1+A)q)}{r}+
(\sqrt B+B a)S\right]\right\rfloor
+\left\lceil\frac{32c}{Bn\varepsilon}\right\rceil .
$$
The last term covers the stable tail after the sum of sigmoid weights drops below $1/(100B)$. All calls up to that point are included. [Stopped GD execution](../Proofs/SeparableLogisticMarked/PairExecution.lean)

For fixed $n$, bounded $A$, $r\ge b/c$ and $a\le d/c$ with fixed $b>0$ and $d\ge0$, take $B=c^{5/2}$ at $\varepsilon=c^{-4}$. The bound is $O_{n,A,b,d}(c^{5/2})$. At five points the unrestricted public upper bound is cubic up to logarithms. The unrestricted lower theorem proves $\Omega(c^{5/2}/\sqrt{1+\log c})$ at five points and $\varepsilon=c^{-4}$. Its construction need not satisfy the pair condition. The restricted optimum remains open. For $a=0$ and the same other conditions, $B=\varepsilon^{-2/3}$ gives $O_{n,A,b}(c\varepsilon^{-1/3})$ whenever $0<\varepsilon<\log 2$. [Unrestricted lower bound](SeparableLogisticLossGDLowerBound.md) · [Musat and Boumal, Corollary 4.2 and §5](https://arxiv.org/html/2610.26748v1)

For an example outside the preceding weakly positive class, take $0<g\le1/10$ and unit vectors $e_0,u,v$ with $e_0$ perpendicular to $u,v$ and $\langle u,v\rangle=4g^2/(1-g^2)$. Use the four signed rows $ge_0\pm\sqrt{1-g^2}\,u$ and $ge_0\pm\sqrt{1-g^2}\,v$. Add the unit row $ge_0+2g^2u+\sqrt{1-g^2-4g^4}\,e_3$ with $e_3$ perpendicular to all three vectors. The margin is exactly $g$: $e_0$ attains it and the midpoint of either opposite pair is $ge_0$. At $a=3g^2$ the only pairs below the threshold are the two opposite pairs. Their sums have inner product $2g^2$ with every row, so $A=1$ and $r=2g^2$ suffice. Between the two pairs there are inner products of both signs, $5g^2$ and $-3g^2$. Setting positive off-diagonal entries to zero in the first four rows produces a matrix with row sum $-g^2$, which cannot be a Gram matrix.

To count visits, write $w_j(t)$ for the actual sigmoid weight and $M(t)=\sum_{u<t,j}w_j(u)$. In the normalized trajectory $P_t=\sum_{u<t,j} w_j(u)x_j$, the pair condition gives $\langle P_t,x_j+l x_i\rangle\ge r M(t)$. Once $M(t)$ is large, a significant weight on $i$ therefore forces the score of each strongly adverse $j$ to be large. Between successive visits to $i$, either the accumulated weight is large enough to move such a score appreciably, or those rows release very little weight throughout the interval. A capped exponential of the score of $i$ charges at most once for each such interval. Balancing the interval weight against the initial period before the pair separates gives the $\sqrt B$ terms. The proof retains every intervening update. [Visit count](../Proofs/SeparableLogisticMarked/AdverseVisits.lean) · [Pair comparison and elapsed calls](../Proofs/SeparableLogisticMarked/PairCertificate.lean)
