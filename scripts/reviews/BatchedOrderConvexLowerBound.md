# Novelty assessment: `BatchedOrderConvexLowerBound`

The theorem [`LongTails.Theorems.BatchedOrderConvexLowerBound.result`](../../LongTails/Theorems/BatchedOrderConvexLowerBound.lean) is stated as `NonConvergence` over [`BatchedOrderConvexLower.spec`](../../LongTails/Setups/BatchedOrderConvexLower.lean), which extends [`BatchedOrderConvex`](../../LongTails/Setups/BatchedOrderConvex.lean). The setup has a convex $L$-Lipschitz population objective on the radius-$R$ ball in $\mathbb R^d$, $d\ge1$. The oracle answers the query "is $\sum_{j\le b}\ell(x,\xi_j)\le\sum_{j\le b}\ell(y,\xi_j)$?" using $b\le B$ fresh IID samples, where the algorithm chooses $b$ adaptively. The centered increments satisfy an $L^q$ bound $G\|x-y\|$ with $1<q\le\infty$. Under these conditions, every randomized adaptive algorithm fails on some instance, where success means a population gap of at most $\varepsilon$ with probability at least $1-\delta$. The theorem quantifies over all algorithms, so there is no algorithm module to check.

**Proved necessary budget** (raw paired samples). The parameters are: $L$, the Lipschitz constant of the population objective; $G$, the increment-noise scale; $R$, the radius; $B$, the batch cap; $q$, the moment order; $\varepsilon$, the target accuracy; and $\delta$, the failure probability. The theorem assumes $0<\delta\le 1/8$ and $64\varepsilon\le R\min(L,G)$.
$$
N_{\rm lower}=\begin{cases}\infty, & B^{1-1/q}\le \dfrac{GR}{256\varepsilon},\\[4pt]
\Big\lfloor \big(\tfrac{GR}{16\varepsilon}\big)^{\max(2,\,q/(q-1))}\ln\tfrac{1}{2\delta}\Big\rfloor
=\Omega_q\!\Big(\big(\tfrac{GR}{\varepsilon}\big)^{\max(2,q/(q-1))}\log\tfrac1\delta\Big), & \text{otherwise.}\end{cases}
$$
The constant in $\Omega_q$ is $16^{-\max(2,q/(q-1))}$, which degrades as $q\downarrow1$. The bound does not depend on $d$. In the first case the proof uses the hidden horizon $N$ from `BatchedOrderConvexLower.Params`, so failure holds at every finite budget.

I checked how the theorem is proved. The cap branch uses `BatchedOrderCap.capped_failure`. The slope on one coordinate is $-u$ with probability $1-1/(4B)$. With probability $1/(4B)$ it is instead $2Bu$ in one world and $8Bu$ in the other. These two worlds have population slopes of opposite sign. A block sum of $b\le B$ samples is positive exactly when it contains a rare draw, so after coupling the two worlds, every reply is identical for every $b\le B$. The statistical branch uses `BatchedOrderLowerBudget.statistical_failure`, a $\chi^2$ two-point test in which the test sees the full raw samples.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Kovalev–Stonyakin–Gasnikov, [arXiv:2611.19611v1](https://arxiv.org/abs/2611.19611), Thm 1 (14 Nov 2026, prior). **Special case: $B=1$** (single-sample order oracle). | For $B=1$: the expected gap is at least $3MR/32$ for every $N$, so the budget is $\infty$ when $\varepsilon<3MR/32$ → for every cap $B$: $\infty$ whenever $B^{1-1/q}\le GR/(256\varepsilon)$. | The infinite-budget obstruction now holds for every $B\le (GR/(256\varepsilon))^{q/(q-1)}$, not only $B=1$. At $B=1$ the accuracy threshold is worse: $GR/256$ versus $3MR/32$. | Single-sample comparisons → summed comparisons with adaptive sizes $b\le B$. Bounded increments → an $L^q$ increment bound for every $q\in(1,\infty]$. | Expected-gap criterion → probability criterion with $\delta\le1/8$. Neither result converts to the other for every $\delta\le 1/8$. | The witness is affine. Kovalev et al. also allow a strongly convex mean with $\mu\le M/(8R)$. This result additionally needs $64\varepsilon\le R\min(L,G)$. |
| Devroye–Lerasle–Lugosi–Oliveira, [Ann. Statist. 2016](https://doi.org/10.1214/16-AOS1440), Thm 3.1 (two-point scaled-Bernoulli proof, §4.3), plus the classical bounded-noise two-point test for $q>2$. Applies through the reduction "comparison replies are functions of the raw samples". | The reduction gives $n=\Omega\big((GR/\varepsilon)^{\max(2,q/(q-1))}\log(1/\delta)\big)$ even with full sample access → the same order. | None: same order. | None. | None. | The bound is stated for mean estimation, not sign testing. Its two-point sign version is standard, but I did not recheck the constants. |

**Reduction check.** The statistical branch is a standard corollary. The setup in the second row allows sample access at least as strong as the comparison oracle. Optimizing $c\,x_1$ with $|c|\asymp\varepsilon/R$ requires identifying the sign of a mean. The Lean proof itself grants the test the raw prefix.

The cap branch does not follow from Kovalev et al. by substitution. Their construction rescales the loss by a sample-dependent factor. That rescaling preserves the order of each single sample but not the order of sums. The new step is the rare-event coupling, which makes every block size $b\le B$ indistinguishable simultaneously. Its $L^q$ norm $\asymp uB^{1-1/q}$ gives a threshold exponent $1-1/q$, not the variance exponent $1/2$, when $q>2$.

**Gap to the upper bound.** The companion upper theorem [`BatchedOrderConvex.result`](../../LongTails/Theorems/BatchedOrderConvex.lean) comes from the same commit, `6f66b5e4` (1 Dec 2026). It needs a cap of $B^{1-1/q}\ge 2^{28}GR/\varepsilon$. The two cap thresholds therefore differ by a factor of $2^{36}$.

Its sample budget is roughly $d^{4+e/2}\log^2(LR/\varepsilon)\,(2^{27}GR/\varepsilon)^{e}\log(d\log(LR/\varepsilon)/\delta)$, where $e=\max(2,q/(q-1))$. This form holds in the coordinate branch, which requires $B^{1-1/q}\ge 2^{27}\sqrt d\,GR/\varepsilon$. At smaller caps the upper budget is exponential in $d$. The dependence on $d$, the logarithmic factors and the constants remain open.

**Search coverage.** I searched on 1 Dec 2026 for comparison/order-oracle lower bounds, minibatch sign comparisons and heavy-tailed SCO and mean-estimation lower bounds. I read the theorem statements of Kovalev et al. (v1), Devroye et al. and Vural et al. ([COLT 2022, Thm 9](https://proceedings.mlr.press/v178/vural22a.html)).

Vural et al. Theorem 9 is an expected-error bound with a dimension factor, for heavy-tailed gradient oracles on an $\ell_\infty$ box. I did not verify that it transfers to this Euclidean increment model.

The repository result [`SphericalPreferenceLowerBound.result`](../../LongTails/Theorems/SphericalPreferenceLowerBound.lean) concerns single comparisons with spherical random utilities. Its class is incomparable with this one.

Jamieson–Nowak–Recht-type comparator models assume a calibrated probability margin, so they do not apply here. I did not check them in detail.

The companion note's descriptions of Kovalev et al. Thm 1 and of Devroye et al. match what I read; I did not recheck its CompSGD or Mi2P citations, which concern upper bounds. The note correctly limits the claimed novelty to the cap dependence. Priority over Kovalev et al. is by 17 days, so their $B=1$ obstruction is genuinely prior.

## Conclusion

**Yes, partly: the new part is the batch-size threshold; the sample-count part is standard.** The closest prior result is Kovalev–Stonyakin–Gasnikov (Nov 2026, Thm 1). It shows that comparing two points on a *single* sample can never certify accuracy below a constant.

| | Kovalev et al. ($B=1$) | This theorem (any cap $B$) |
|---|---|---|
| Impossible at every budget when | $\varepsilon<3MR/32$ | $B^{1-1/q}\le GR/(256\varepsilon)$ |
| Otherwise necessary | — | $\Omega_q\big((GR/\varepsilon)^{\max(2,q/(q-1))}\log\frac1\delta\big)$ |

The finite-budget row adds nothing new. It follows from classical two-point mean-testing lower bounds, which hold even when the raw samples are observed (Devroye et al. 2016, Thm 3.1, and the bounded-noise analogue). The new part is that summing up to $B$ samples before comparing still fails unless $B^{1-1/q}\gtrsim GR/\varepsilon$.

The companion upper theorem succeeds once $B^{1-1/q}\ge2^{28}GR/\varepsilon$. Together the two theorems pin the critical cap down to universal constants, and for $q>2$ this cap is below the batch size a variance argument would suggest. The construction is elementary: a rare-event coupling that makes every block size $b\le B$ indistinguishable. Kovalev et al.'s rescaling trick cannot produce this, because rescaling does not preserve the order of sums.

What remains uncertain is the dimension and logarithmic gap to the upper bound, and whether a batched obstruction appears in very recent work my search missed. What can be claimed is the first lower bound tying the comparison batch cap to the accuracy, $B^{1-1/q}\gtrsim GR/\varepsilon$, for every moment order. The sample-complexity term is a standard corollary.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
