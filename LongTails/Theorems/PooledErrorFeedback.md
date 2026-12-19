# The price of error feedback with a shared distortion budget

How many gradient calls are needed when the device reporting each gradient can save precision on one call and spend it on another? For smooth convex minimization, write $K=\sqrt{LR^2/\varepsilon}$ and $A=DR/\varepsilon$. In the nontrivial range $K>\sqrt{2}$ the [upper theorem](PooledErrorFeedback.lean) uses

$$
O(K+\sqrt K\,A)
$$

calls and guarantees objective gap at most $\varepsilon$ on every execution. The [companion lower bound](ThresholdErrorFeedbackLowerBound.md) shows that both terms are necessary for expected accuracy in sufficiently large dimension and $K\ge128$, even for one known deterministic compressor. The new part of the upper result is how to retain acceleration when the device can concentrate its error precisely at the algorithm's update times.

## What the device guarantees

The [setup](../Setups/PooledErrorFeedback.lean) takes any differentiable convex $f$ on $\mathbb R^d$ with $L$-Lipschitz gradient and a minimizer $x_\star$ within distance $R$ of zero. Public inputs are $d,L,R,D,\varepsilon$, with $L,R,\varepsilon>0$ and $D\ge0$. A call at any $y_t$ yields one vector

$$
q_t=\nabla f(y_t)+r_{t-1}-r_t,\qquad
r_0=0,\qquad \sum_{t=1}^n\|r_t\|^2\le nD^2.
$$

The last inequality must hold for every finite query history. The deterministic residual can depend on that whole history including the current point. The algorithm never sees the residual, exact gradients or values, and cannot reset the device, scale its input gradient or command a retransmission. The residual equals the cumulative difference between gradients and replies. The setup imposes no restriction on the optimization algorithm.

The proposed assumption gives a device an **online budget for total squared compression error**. For example, let the device form $v_t=\nabla f(y_t)+r_{t-1}$, send the coordinates above a magnitude threshold $\tau_t$, and store the omitted coordinates. It can choose the threshold adaptively up to

$$
\tau_t^2\le (tD^2-\textstyle\sum_{i<t}\|r_i\|^2)/d
$$

for $d>0$, since $\|r_t\|^2\le d\tau_t^2$. This permits coarser transmission during bursts of network contention. Another implementation rounds each entry of $v_t$ to the nearest multiple of $2\tau_t$, sending exactly at zero threshold. A schedule with $d\tau_t^2=tD^2/2$ at powers of two and zero elsewhere satisfies the budget and allows unbounded individual errors. Even a scalar quadratic queried to place $v_t$ halfway between grid points realizes these spikes. For fixed grid spacing $s$, the appropriate worst-case $D$ is $s\sqrt d/2$.

[Sahu et al., NeurIPS 2021, §4.2, Eq. (3)](https://arxiv.org/pdf/2108.00951v1#page=5) pose the problem of minimizing expected total squared compression error under a communication budget. They explain why direct optimization is intractable and simplify the problem in §4.4. Here the distortion itself is the constraint, pathwise and at every prefix. This distinction matters because it lets the optimizer handle a hidden, adaptive precision schedule. The proof uses only total distortion up to the final call. The prefix formulation gives a single device contract independent of the stopping time. A fixed deterministic absolute error cap is sufficient and strictly stronger. An expected squared error bound for a randomized compressor is generally incomparable.

The objective class includes, for example, $\sum_i w_i\log\cosh(a_i^\top x-b_i)$ with positive weights, dense nonorthogonal features, and $b_i=a_i^\top u$ for $\|u\|\le R$. Its Hessian is bounded above by $\sum_i w_i a_i a_i^\top$, so the operator norm of this matrix suffices for $L$. The directions can interact, and the result needs neither strong convexity nor interpolation.

## How to recover an accelerated update

If $LR^2\le2\varepsilon$, smoothness certifies the origin without a call. Otherwise the [algorithm](../Algorithms/PooledErrorFeedback.lean) uses exactly $2mN$ calls, where

$$
N=\lceil8K\rceil,\qquad
m=1+\left\lfloor16D\sqrt{N/(L\varepsilon)}\right\rfloor.
$$

Start with $x_0=z_0=0$ and $H_0=0$. For $i=1,\ldots,N$ let $B_i=i(i+1)/2$. Query $y_i=(B_{i-1}x_{i-1}+iz_{i-1})/B_i$ for $2m$ consecutive calls. Write $S_j$ for the sum of **all** replies from the start through call $j$ of this block. Set

$$
H_i=\frac1m\sum_{j=1}^m (2S_{m+j}-S_{2j}),\quad
h_i=\frac{H_i-H_{i-1}}{2m},\quad
z_i=z_{i-1}-\frac{i}{4L}h_i,\quad
x_i=y_i+\frac{i}{B_i}(z_i-z_{i-1}).
$$

Return $x_N$. The theorem also certifies integrability and expected gap under the product of the algorithm and oracle laws, both deterministic here.

During a block the sum of the true gradients is affine in the local time. Each extrapolation $2S_{m+j}-S_{2j}$ therefore targets its terminal value exactly in the absence of compression. Every local time enters at most twice. The [filter estimate](../Proofs/PooledFeedbackFilter.lean) and [execution identity](../Proofs/PooledFeedbackBlocks.lean) give

$$
h_i=\nabla f(y_i)+e_{i-1}-e_i,\qquad
e_0=0,\qquad \sum_{i=1}^N\|e_i\|^2\le 5ND^2/m^2,
$$

where $2me_i$ is the error of $H_i$ relative to the true cumulative sum, with the true sum first in the subtraction. Using raw block ends instead can lose a factor of $m$ in this squared bound. Residuals of norm $\sqrt{2m}D$ only at multiples of $2m$ are admissible.

The [momentum argument](../Proofs/PooledFeedbackMomentum.lean) subtracts $iL\langle e_i,z_i-x_\star\rangle$ from the usual scaled energy $LB_i(f(x_i)-f_\star)+2L^2\|z_i-x_\star\|^2$. The resulting cancellation and [uniform control of the momentum](../Proofs/PooledFeedbackRate.lean) yield the [executed bound](../Proofs/PooledFeedbackUpper.lean)

$$
f(x_N)-f_\star\le 16LR^2/N^2+80ND^2/(Lm^2).
$$

## What improves and what was known

* [Danilova and Gorbunov, v2, Definition 1.1 and Corollary 2.3, Eq. (9)](https://arxiv.org/pdf/2203.02383v2#page=5) analyze EC-SGD with pointwise mean-square absolute compression. On the common deterministic single-worker smooth convex specialization with exact local gradients, their averaged-output bound gives $O(K^2+KA)$ calls. Their framework also covers stochasticity and multiple workers. Their convex analysis states uniqueness, which the present proof does not require.
* With a uniform residual cap, treating ordinary batch means as unrelated absolute errors gives error at most $2D/b$ for batch size $b$. Budgeting that error at order $\varepsilon/R$ in accelerated optimization costs $O(K+KA)$ calls. For $A\gtrsim\sqrt K$ the new guarantee saves a factor of order $\sqrt K$ over this batching bound. Compression also dominates the EC-SGD bound once $A\gtrsim K$. For $1\ll A\ll\sqrt K$, acceleration survives here while that batching guarantee grows with $A$. At fixed positive $L,R,D$ the call exponent changes from $3/2$ to $5/4$ as $\varepsilon$ decreases. These are comparisons of guarantees.
* [Gao et al., AISTATS 2026](https://proceedings.mlr.press/v300/gao26c.html), [arXiv v2, Theorem 4.2 and Appendix E](https://arxiv.org/pdf/2503.08427v2#page=7), provide a stronger route than treating errors independently. Their absolute-compression example (Appendix F in the conference version) directly compresses gradients and retains an error floor. Their general accelerated inequality already controls squared weighted cumulative errors. Indeed, after the reconstruction above the weighted sum of errors through $j$ with weights $i/M$ is $(\sum_{i<j}e_i-je_j)/M$. Summing its squared norms costs at most $4N^2\sum_i\|e_i\|^2/M^2$. With $M$ a sufficiently large constant multiple of $L$, their inequality can thus supply the accelerated analysis. Under a uniform cap this argument also works with plain block endpoints. The distinction here is the deterministic reconstruction for pooled error and the matching fixed-device obstruction. Neither a new acceleration principle nor a faster rate than this reduction on the pointwise subclass is claimed.
* [Thomsen et al., ICML 2026, §3](https://proceedings.mlr.press/v306/thomsen26a.html) study contractive compressors and particular feedback algorithms. An absolute threshold can discard a small vector in its entirety, violating every strictly positive uniform relative contraction. Results requiring that contraction or access to compression of arbitrary auxiliary vectors have different hypotheses.

The bound concerns raw calls, including silent calls and every repetition. It gives no bit, latency or iteration-time guarantee. Fixed positive $D$ still costs a factor of order $A/\sqrt K$ over exact gradients when $A\gg\sqrt K$. The lower bound leaves open the best dependence in smaller dimensions and for particular encoders such as a fixed lattice.
