# How much is a function value worth when gradient calls can fail?

[Upper theorem](CorruptedValuePrecision.lean) · [Problem](../Setups/CorruptedValuePrecision.lean) · [Algorithm and output](../Algorithms/PrecisionRecovery.lean) · [Matching lower bound](CorruptedValuePrecisionLowerBound.md)

A function value too coarse to verify even one gradient step can still save a polynomial number of queries. Write

$$
T=\frac{L\Delta}{\varepsilon^2},\qquad
W=1+\frac{\sqrt{L\min\{\eta,\Delta\}}}{\varepsilon}.
$$

For smooth nonconvex stationarity with value error $\eta$ and up to $k$ arbitrarily corrupted calls, the minimax number of joint calls in high dimension is **$\Theta(T+kW)$**. The [upper theorem](CorruptedValuePrecision.lean) gives $\lceil 2^{21}(1+T+kW)\rceil$ in every dimension. Its single returned point has gradient norm at most $\varepsilon$ on every execution. The lower theorem allows arbitrary randomized methods, even with failure probability $1/4$. The bounds match for $T\ge 2^{26}$ and $d\ge 2^{32}(1+\lfloor T/2^{25}\rfloor)^4$, uniformly over $k\ge0$, $\eta\ge0$ and all allowed failure probabilities. These sufficient dimension and accuracy restrictions concern the lower proof.

For $T$ large, corruption costs only order $k$ when $\eta\lesssim\varepsilon^2/L$. Its price increases as $k\sqrt{L\eta}/\varepsilon$ up to $\eta=\Delta$, where ignoring the values is optimal up to constants. For example, with $k=T$ integral and $\eta=\Delta/\sqrt T$, the optimal cost is order $T^{5/4}$. Gradient access alone costs order $T^{3/2}$, and simulating each clean joint query by majority costs order $T^2$ for a $T$-step method. The first comparison follows by supplying constant zero values to a gradient-only algorithm on the hidden pulses at scale $\Delta$, together with the value-independent clean gradient complexity and the upper algorithm's value-free branch. When $k\sqrt T\lesssim T$, the clean cost can already dominate both methods.

## Information and assumptions

The public input gives the dimension, $x_0$, $L,\varepsilon>0$, $\Delta,\eta\ge0$, integer $k$ and allowed failure probability in $[0,1/4]$. A differentiable objective on $\mathbb R^d$ has $L$-Lipschitz gradient and a lower bound $l$ with $f(x_0)-l\le\Delta$. Neither $l$ nor the objective is given to the method. Queries can be made anywhere. Each returns a scalar and a vector for one unit of cost.

* On a clean call at $x$, the scalar can be any number in $[f(x)-\eta,f(x)+\eta]$. The vector is $g(x)$ for one unknown fixed map with $\|g(x)-\nabla f(x)\|\le\varepsilon/8$.
* On at most $k$ calls along each attainable history, either or both replies can be arbitrary. The adversary sees the current query and past history. Faults can occur consecutively or concentrate on verification calls. Optimizer state is reliable.
* The formal failure test uses the outer measure of the bad outputs under the product of algorithm and oracle laws. It agrees with ordinary probability for measurable events. No stochastic accuracy, unbiasedness or independence of the errors is required.

This extends the [existing corrupted first-order model](../Setups/CorruptedFirstOrderNonconvex.lean) by making the value tolerance independent of the requested gradient norm. The classes are nested in $\eta$. The original tolerance is $\varepsilon^2/(128L)$. The [earlier algorithm](CorruptedFirstOrderDescent.md) uses depth thresholds spaced by $\varepsilon^2/(16L)$ and needs one clean step to clear the uncertainty in the threshold test. Its $O(1+T+k)$ cost is already optimal at that precision. The new question is what happens as the threshold test loses this property. The lower bound rules out maintaining the additive cost uniformly.

Independent scalar and vector precision arise, for example, when a reproducible full gradient is communicated alongside a coarsely logged loss. Rounding each gradient coordinate to the nearest multiple of $\varepsilon/(4\sqrt d)$ and the loss to the nearest multiple of $2\eta$ gives the stated clean bounds in the absence of overflow, with exact values at $\eta=0$. A bounded number of transient evaluation or transmission failures gives the exceptional calls. The count is a worst-case parameter, with no distributional claim about hardware. [Ma et al., ACL 2025](https://aclanthology.org/2025.acl-long.996/) study silent training errors with deterministic execution. Fixed clean gradients make repeated threshold decisions consistent. The proof uses this consistency for voting. It does not establish that repeatability is necessary, or cover arbitrary fluctuations in clean gradient decisions.

For a nonlinear family take
$$
f(x)=\tfrac{\lambda}{2}\|x\|^2+\sum_i a_i(1-\cos \langle u_i,x\rangle)
$$
with positive weights, $\lambda\ge0$ and nonorthogonal dense directions. Zero is a minimizer, $\Delta=f(x_0)$ suffices, and $L=\lambda+\sum_i a_i\|u_i\|^2$ bounds the Hessian norm. One sufficiently large term gives negative curvature where its cosine equals $-1$. The method needs no separability, global gradient bound or dimension-dependent tuning.

## Algorithm and proof

The [execution proof](../Proofs/PrecisionExecution.lean) separates certification from motion. A vector of norm at most $3\varepsilon/4$ adds one vote at the current query. At $k+1$ votes, the algorithm freezes its output there. A larger vector cancels one pending vote, or advances the algorithm if there are none. A clean small vector certifies the point. If the clean decision is large, each positive vote costs a fault. If the clean decision is small, each cancellation costs a fault. Hence at most $3k$ extra calls can elapse in an unfinished run beyond the advancing calls. Repeated probes, discarded blocks and calls after freezing are included in the public fixed budget.

For $\eta\le\Delta$ let $B=\lceil W\rceil$. Scale values by $L/\varepsilon^2$. The analysis uses $F=L(f-l)/\varepsilon^2$ and $G=\|\nabla f\|/\varepsilon$. Below, prices and observations are translated by the same unknown scaled $l$ for analysis. The code never subtracts $l$.

1. Initialize a stack at $x_0$ with price equal to the scaled median of $2k+1$ advancing values minus the scaled tolerance.
2. At the current frame $(x,A)$, take $2B+1$ advancing values and form the analogous lower estimate $z$. If $z>A+8B^2$, pop the frame, staying at the root if needed.
3. Otherwise take $B$ normalized steps of length $\varepsilon/(4L)$ opposite the advancing vectors. Push the endpoint with price $z-B/32$. The passing test caps this price at $A+8B^2$ even if the median is corrupted.

**Why a block can be trusted.** A reliable median satisfies $z\le F(x)\le z+2B^2$. Yet a clean block need only gain $B/32$, much less than this uncertainty. Requiring each block to show a measurable decrease would fail. Taking order $B^2$ steps to overcome the value uncertainty and restarting the entire block on a failed check would charge order $B^2$ per discarded block, losing a factor of $B$ if a single fault triggers the discard. Instead let $H=\max\{0,G(x)-B\}$. During the block the normalized gradient norm lies between $H$ and $H+2B$ by Lipschitz continuity and bounded travel. A clean move gains at least $(1+H)/32$. Even an arbitrary move loses at most $(1+H+2B)/4$. The [step](../Proofs/PrecisionSteps.lean) and [block](../Proofs/PrecisionBlocks.lean) lemmas give
$$
F(x_{\rm end})\le F(x)-B/32+2Br
\qquad (64r\le B),
$$
where $r$ counts faulty advancing replies in the probes and moves. A large initial gradient helps on the clean majority of steps. Simply bounding each corrupted move by a global gradient scale would lose the precision gain.

**Why an unreliable block cannot poison future decisions.** At depth $n$, with $a$ faults retained in the surviving pushes, the [stack proof](../Proofs/PrecisionStack.lean) maintains a nonnegative analysis bound
$$
U=F(x_0)-nB/32+4096Ba.
$$
The price is at most $U$, and either $F(x)\le U$ or $A+12B^2\le U$. A reliable passing test therefore implies $F(x)\le U$ even after arbitrarily bad history. For $64r\le B$ the block estimate controls the new objective and price. For $64r>B$ the increase in $U$ exceeds $28B^2$, enough for the capped price and the entire safety margin even when the actual objective is arbitrarily high. This is why a median of order $B$ probes matters. A single false scalar could otherwise cost order $B^2$.

A completely clean push guarantees $F(x_{\rm end})\le A_{\rm child}+2B^2$. Every rejection thus uses a fault in the current probes or removes a previously faulty push. The [clock invariant](../Proofs/PrecisionClock.lean) charges these faults only once. With at most $3B+1$ advancing calls per block, $U\ge0$ on the surviving stack yields the [total cost](../Proofs/PrecisionRate.lean).

For $\eta>\Delta$ use only vectors, reducing the step length by the factor $W/(W+k)$. The [value-free proof](../Proofs/PrecisionFree.lean) uses $G^2\le 2F$ to keep $F\le9W^2$ throughout. The accumulated adversarial travel is at most $W$ in normalized units. Summing descent costs $O(T+kW)$, including the loss from the smaller steps. This branch also covers zero initial gap.

## Closest results and limits

[Cao, Berahas and Scheinberg, v3, Oracle 0.1, Remark 2.4 and Theorem 4.11](https://arxiv.org/pdf/2205.03667v3) allow adversarially bounded scalar noise. Their trust-region result controls a minimum over iterates subject to an accuracy threshold containing a square root of the scalar tolerance, with per-query gradient reliability. [Scheinberg and Xie, v1, Assumption 3 and Theorem 2](https://arxiv.org/pdf/2511.19411v1) analyze stochastic adaptive methods and a hitting time. A certain unbounded failure at a selected iteration can violate these hypotheses. Conversely, their probabilistic oracles need not be repeatable. [Zhang and Cutkosky, ICML 2025, Theorem 5.1](https://proceedings.mlr.press/v267/zhang25o.html) analyze online convex regret with corrupted gradients. That criterion does not certify stationarity of a single returned point on a fixed nonconvex objective.

Simulating clean gradient descent by a $2k+1$ majority on each query works for every tolerance but costs $O((k+1)(1+T))$. Repetition cannot shrink a persistent scalar error. Running the earlier threshold method at gradient tolerance of order $\sqrt{L\eta}$ only certifies that coarser accuracy. The new result quantifies the full intermediate price of precision under temporal failures. It uses known parameters and loose numerical constants. It gives no optimality claim in fixed dimension or for stochastic, nonrepeatable clean gradients.
