# Why coarse values amplify the cost of corrupted gradients

[Lower theorem](CorruptedValuePrecisionLowerBound.lean) · [Dimension conditions](../Setups/HighDimensionalCorruptedValuePrecision.lean) · [Oracle model](../Setups/CorruptedValuePrecision.lean) · [Matching upper theorem](CorruptedValuePrecision.lean) · [Recovery algorithm](../Algorithms/PrecisionRecovery.lean)

Let $T=L\Delta/\varepsilon^2$ and $D=\min\{\eta,\Delta\}$. Every randomized algorithm fails on some instance at every integer number of calls strictly below

$$
1+\max\left\{
k+\left\lfloor\frac{T}{2^{25}}\right\rfloor,
\left\lfloor\frac{k\sqrt{LD}}{128\varepsilon}\right\rfloor
\right\}.
$$

The instance can depend on the algorithm and its budget but is fixed independently of the realized random seed. Failure means the outer probability that the returned point has gradient norm greater than $\varepsilon$ exceeds the specified tolerance in $[0,1/4]$. Both constructions actually exceed $1/4$. The range includes zero calls.

## What the algorithm sees

The objective on $\mathbb R^d$ has $L$-Lipschitz gradient and initial gap at most $\Delta$ above a global lower bound. Each call at any chosen point returns one value and one vector. Clean value error is at most $\eta$, and the clean vector is a fixed function within $\varepsilon/8$ of the gradient. At most $k$ joint replies may violate these conditions on any attainable history. Neither the location of faults nor the objective lower bound is supplied. The algorithm knows all other parameters, including the reference point $x_0$. The lower proof uses exact clean vectors. It needs only one fixed clean value map per instance, so fresh errors in the scalar are unnecessary for hardness.

The lower setup inherits the [existing high-dimensional regime](../Setups/HighDimensionalCorruptedFirstOrderNonconvex.lean) of $L,\varepsilon>0$, $T\ge 2^{26}$ and $d\ge 2^{32}(1+\lfloor T/2^{25}\rfloor)^4$, adding $\eta\ge0$. For example, $L=\varepsilon=1$, $\Delta=2^{26}$, $d=2^{32}3^4$ permit every $k$ and $\eta$. The upper setup allows all dimensions and $\Delta\ge0$. The common objective class includes coupled nonlinear losses such as sums of cosines of nonorthogonal linear forms plus a quadratic. No span, locality or output-selection restrictions are imposed.

## Two independent obstructions

**The clean cost and delay.** The [delayed construction](../Proofs/PrecisionDelay.lean) spends the first $\min\{k,N\}$ out of $N$ calls on zero replies, then uses exact values and gradients. The [hidden smooth chain](../Proofs/CorruptedFirstOrderChain.lean) has one more coordinate than the number of remaining calls. The [finite embedding argument](../Proofs/CorruptedFirstOrderHiding.lean) controls guesses even at the output and permits unbounded query locations. This reuses the argument of [CorruptedFirstOrderLowerBound](CorruptedFirstOrderLowerBound.md), checking exact clean answers for every tolerance including zero. [Carmon, Duchi, Hinder and Sidford, v3, Theorem 2](https://arxiv.org/pdf/1710.11606v3) already prove the randomized order $T$ at smoothness order one. The delay itself is elementary.

**The extra search cost.** The remaining case has $N>k$ and $128N\varepsilon\le k\sqrt{LD}$. Thus $D>0$ and there is room for many disjoint intervals. The [pulse construction](../Proofs/PrecisionPulse.lean) takes

$$
M=\left\lfloor\frac{\sqrt{LD}}{16\varepsilon}\right\rfloor,\qquad
P=\frac{D}{16\varepsilon},\qquad H=8M\varepsilon.
$$

For $u(t)=\max\{0,1-2M|\operatorname{fract}(t)-1/2|\}$, let $a=\int_0^1 u$ and $b(t)=at-\int_0^t u$. With a unit direction $e$ and phase $i=0,\ldots,M-1$, use
$$
f_i(x)=PH b(\langle e,x\rangle/P-i/M).
$$
The [periodic estimates](../Proofs/StationarityPulse.lean) and [gradient formulas](../Proofs/StationarityPulseOracle.lean) give $|f_i|\le PH/M=D/2$ and gradient Lipschitz constant at most $2MH/P\le L$. Hence every starting point satisfies the gap condition, and reporting zero as the scalar is always clean. Outside the phase's pulse the gradient is the same vector $Ha e$ of norm at least $2\varepsilon$. At most one phase is active at any point, even outside a fundamental period.

The [adversary](../Proofs/PrecisionMask.lean) gives the common pair $(0,Ha e)$ whenever appending it would keep the number of inaccurate replies at most $k$. Otherwise it gives the true pair. This rule is valid on every attainable history. For each fixed algorithm seed, follow the reference run consisting only of common pairs. Across all phases the sum of the counts of inaccurate reference replies is at most $N$. At most $N/(k+1)$ phases can exceed the fault allowance. Every other phase reproduces the reference run exactly. At most one phase can make its output successful. Since $M\ge4$ and $4N\le Mk$, at least half the phases fail for every seed. Averaging measurable supersets of the failure events gives one fixed phase with outer failure probability greater than $1/4$. This avoids a measurability restriction on arbitrary adaptive query rules.

[Chewi, Bubeck and Salim, ALT 2023, §2.1 and Theorem 2](https://proceedings.mlr.press/v201/chewi23a.html) use hidden intervals for exact gradient search in one dimension. The [earlier stochastic search bound](SharpConfidenceStationarityLowerBound.md) uses periodic pulses masked by independent random samples with a variance constraint. Here the amplitude simultaneously has to fit the initial gap and disappear inside the clean value uncertainty. The deterministic temporal budget lets the adversary erase the first $k$ informative visits. Neither multiplying a clean lower bound by $k$ nor delaying the first $k$ replies establishes this dependence.

## Tightness and scope

The [upper proof and comparisons](CorruptedValuePrecision.md) give a deterministic certified output using order $1+T+k(1+\sqrt{LD}/\varepsilon)$ calls by combining repeated scalar probes, blocks of normalized moves and recovery from failed checks. Thus the maximum in the lower threshold matches **all** terms up to universal constants on the stated common regime. When $\eta=0$ or $k=0$ the delayed chain suffices. For $\varepsilon^2/L\ll\eta\ll\Delta$ and $k\sqrt{L\eta}/\varepsilon\gg T$, the new term dominates and varies with the scalar precision. For $\eta\ge\Delta$ coarse values give no order improvement over gradients alone. The pulse is one-dimensional, while the clean part uses a high-dimensional nonlinear instance. The combined result makes no claim of a sharp dimension threshold, of a matching fixed-dimensional rate, or of hardness for one particular rounding scheme.
