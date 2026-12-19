# Accelerated minimization with two finite-bit workers

Suppose each gradient evaluation takes $h$ seconds and each transmitted bit takes $b$ seconds. Can two workers in different locations use accelerated optimization when their local devices also vary the precision of gradient computations? The [theorem](TimedErrorFeedback.lean) gives a deterministic upper bound. Write $K=\sqrt{LR^2/\varepsilon}$. For $K>\sqrt 2$ the time is

$$
O\left(h\left(K+\sqrt K\,\frac{DR}{\varepsilon}\right)+b(d+1)K\right).
$$

The upper bound on total transmitted bits is independent of the local precision budget $D$. Actual message lengths can vary with the residual histories and the batch size. There is no accuracy logarithm multiplying $dK$, and no parameter bounding the size of a worker's gradient. This is a bound on the total length of variable-size messages. An individual exchange can be expensive.

## Model and the practical assumption

The [setup](../Setups/TimedErrorFeedback.lean) has two sites. Worker $j$ has access only to its own gradient device. Both know $d,L,R,D,\varepsilon,h,b$. The objective $f=f_0+f_1$ is a sum of differentiable convex functions on $\mathbb R^d$, its gradient is $L$-Lipschitz, and some minimizer $u$ satisfies $\|u\|\le R$. The parameters $L,R,\varepsilon,h,b$ are positive, $D\ge0$ and $d$ may be zero. There is no strong convexity assumption, data distribution, or shared minimizer requirement.

For example, each site can hold a different set of dense nonorthogonal features and minimize its share of $\sum_i w_i \log\cosh(a_i^\top x-b_i)$ with $w_i>0$. Taking $b_i=a_i^\top u$ ensures the radius condition. The operator norm of $\sum_i w_i a_i a_i^\top$ suffices for $L$. One can add $v^\top x$ at one site and subtract it at the other, for arbitrary $v$. The sum is unchanged. Even on this nonlinear family neither site alone has to admit a minimizer.

The practical assumption extends [pooled error feedback in PR 340](https://github.com/k3nfalt/longtails/pull/340) to **separate local precision budgets**. On each device, for every finite local query history, the raw reply at call $t$ is

$$
\nabla f_j(y_t)+r_{t-1}-r_t,\qquad
r_0=0,\qquad \sum_{t=1}^n\|r_t\|^2\le nD^2 .
$$

The deterministic residual may depend on the whole local history through that call. Neither worker sees it. A batch of $q$ consecutive evaluations at the same point occupies its device for $qh$ seconds. It returns the running sums of all its raw replies through each call of that batch. This is equivalent to returning the individual replies since one can difference successive sums, retaining the last value across batches. The device cannot be reset. Neither worker can query the other function directly.

For a low-precision accelerator, add the previous carry to each gradient before rounding, and store the rounding error as the next carry. With nearest-grid rounding of spacing $\Delta_t$, the residual has squared norm at most $d\Delta_t^2/4$. A controller choosing $d\sum_{t\le n}\Delta_t^2\le4nD^2$ at every prefix satisfies the assumption, even if it spends previously saved precision during contention. Spacing zero denotes exact output. Taking $d\Delta_t^2=2tD^2$ at powers of two and zero otherwise allows individual errors to grow with time. A fixed absolute cap also suffices. This models a local precision constraint distinct from the network carrying the optimizer's messages. [Sahu et al., §4.2 and §4.4](https://arxiv.org/pdf/2108.00951v1#page=5) motivate total distortion in sparsification. They pose expected total error minimization under a communication budget. Here distortion is a pathwise constraint on each device.

The two workers share a half-duplex link with zero startup latency, one in-flight packet and no queue. Sending $s$ payload bits costs $(s+64)b$ seconds, including the template's clock suffix. Each site can have one pending computation. The protocol serializes the two batches and the two packets in a round. It uses no timing information to encode data. Local arithmetic, storage and encoding are unpriced, as in the template. In particular the existence proof for the first codebook makes no claim of efficient encoding.

## Algorithm and deadline

If $LR^2\le 2\varepsilon$, output zero immediately. Otherwise choose

$$
N=\lceil 8K\rceil,\qquad
m=1+\left\lfloor\frac{16DN\sqrt N}{LR}\right\rfloor .
$$

The [protocol](../Algorithms/TimedErrorFeedback.lean) starts with $x_0=z_0=0$. At round $i=1,\dots,N$, set $B_i=i(i+1)/2$ and $y_i=(B_{i-1}x_{i-1}+iz_{i-1})/B_i$. Each worker repeats this query $2m$ times. Let $S_t$ be the sum of that device’s replies from its very first call through position $t$ of the current block. Only the index $t$ restarts at each block. The estimate is

$$
H_i=\frac1{2m^2}\sum_{t=1}^m (2S_{m+t}-S_{2t}).
$$

Each site tracks a quantized cumulative estimate $Q_i$ and its increment $v_i$, starting at zero. It encodes the prediction error of $H_i$ with grid spacing $s_i=LR/(16i\sqrt{N(d+1)})$. Coordinatewise, it forms

$$
q_i=\left\lfloor (H_i-Q_{i-1}-v_{i-1})/s_i\right\rfloor,\quad
v_i=v_{i-1}+s_iq_i,\quad Q_i=Q_{i-1}+v_i.
$$

Worker zero computes and sends first. Worker one computes and replies. Both can now reconstruct both increments, and both perform

$$
z_i=z_{i-1}-\frac{i}{4L}(v_{i,0}+v_{i,1}),\qquad
x_i=y_i+\frac{i}{B_i}(z_i-z_{i-1}).
$$

Thus the next query needs no broadcast. Worker zero returns $x_N$. The [execution proof](../Proofs/FeedbackSchedule.lean) charges exactly $4mN$ raw computations and at most $2048(d+1)N$ wire bits. It proves finite events at every deadline up to

$$
N\left(4mh+2048(d+1)b\right)
$$

and identifies the root output of the actual execution. Every execution has $f(x_N)-f(u)\le\varepsilon$. The gap is also integrable and its expectation under the template's joint seed law is at most $\varepsilon$. Both laws are deterministic.

## Why the messages fit

1. **Local reconstruction.** The uncorrupted cumulative response is affine within a block. The filter inherited from PR 340 extrapolates its endpoint while using each observation at most twice. The [filter proof](../Proofs/FeedbackFilter.lean) bounds the sum of squared errors in $H_i$ relative to $\sum_{\ell\le i}\nabla f_j(y_\ell)$ by $5ND^2/m^2$. Raw endpoints can lose a factor of order $m$ in this bound if distortion is concentrated at block boundaries.
2. **Weighted control.** Write $e_{i,j}=\sum_{\ell\le i}\nabla f_j(y_\ell)-Q_{i,j}$. [Rounding and the local budget](../Proofs/FeedbackEnergy.lean) give $\sum_{i=0}^N(i+1)^2\|e_{i,j}\|^2\le (LR)^2/4$ per worker. Thus the transmitted slope equals the gradient plus $e_{i-1,j}-e_{i,j}$. The [accelerated potential](../Proofs/FeedbackRate.lean) retains both a squared momentum movement and the convexity remainder of $f$ between $x_{i-1}$ and $y_i$. In particular $LN^2(f(x_N)-f(u))\le20(LR)^2$.
3. **Variation pays for later packets.** Split each local gradient change through $x_{i-1}$. The [component estimate](../Proofs/FeedbackGeometry.lean) controls one part by the aggregate convexity remainder and the other by the previous movement. This uses convexity of both components. Arbitrary cancelling nonlinear perturbations could defeat that argument. Including both physical and rounding errors, the [variation proof](../Proofs/FeedbackVariation.lean) gives $\sum_{i=2}^N i^2\|v_{i,j}-v_{i-1,j}\|^2\le2592(LR)^2$. Dividing by the grid scale shows that the sum of squares of all later integer coordinates is at most $663552N(d+1)$ per site. A sign bit and unary magnitude with delimiter suffice since $2048|q|\le q^2+1024^2$.
4. **Initialization without a gradient bound.** The first two integer vectors can individually be arbitrarily large. Their sum has $\ell_1$ norm at most $B=64N(d+1)$ because $\|\nabla f(0)\|\le LR$ and the errors are controlled. The [packet code](../Algorithms/FeedbackPackets.lean) colors the integer lattice so any two distinct vectors at $\ell_1$ distance at most $2B$ differ in color. The [coloring proof](../Proofs/FeedbackColoring.lean) bounds the number of excluded colors using padded unary difference strings. A worker's own vector and the other color uniquely identify the other vector. [Total traffic](../Proofs/FeedbackPayload.lean) includes both colors and all headers.

## What improves

[Alistarh and Korhonen, §6, Corollary 10 and Theorem 11](https://arxiv.org/pdf/2010.08222v3#page=11) give deterministic coding with side information and analyze quantized gradient descent in a bounded, strongly convex setting. Their coding principle already addresses large cancelling vectors. Their optimization theorem uses exact local gradients and scales with the condition number times logarithms. Adding curvature of order $\varepsilon/R^2$ to control regularization bias gives a condition number of order $K^2$ in the worst case.

A stronger comparison combines side information with the accelerated reconstruction of PR 340. With two pooled devices their summed residual has RMS at most $2D$. After local filtering, approximate the sum of the two $H_i$ to absolute error of order $LR/N^{3/2}$ each round. The sum of squared extra errors is then $O((LR)^2/N^2)$, sufficient for acceleration after changing universal constants. The sum of the $H_i$ across sites has norm $O(NLR)$ during a stable run. Indeed the same potential bounds $z_i-u$ by $O(R)$ throughout, $x_i$ is a convex average of previous momenta, and smoothness bounds the aggregate gradients by $O(LR)$. The filtered errors fit inside that range. With a sufficiently large range constant this argument applies inductively through each previous successful decoding.

The first worker can encode its vector using the negative of the second worker's vector as decoder side information. The second then quantizes the approximate sum and sends that common estimate back. Splitting the tolerance between the two transmissions gives $O(d\log(2N))$ bits per round by Corollary 10, with no dimension logarithm. This direct reduction costs
$$
O\left(h\left(K+\sqrt K\,DR/\varepsilon\right)+bK(64+d\log(2K))\right).
$$
The new protocol removes the accuracy logarithm from this communication term by charging **second differences of the locally reconstructed, quantized cumulative gradients** to the optimization trajectory. For $d\ge1$ and $b(d+1)\gtrsim h(1+DR/(\varepsilon\sqrt K))$ the two total guarantees differ by a factor of order $\log(2K)$. If computation dominates even the baseline communication term, the total orders agree. This comparison does not prove a logarithmic lower bound for other protocols.

[Gao et al., AISTATS 2026](https://proceedings.mlr.press/v300/gao26c.html), [arXiv v2, Theorem 4.2, Lemma 5.2 and Appendix C after (18)](https://arxiv.org/pdf/2503.08427v2), already use squared cumulative errors, weighted variation and the split through the previous primal iterate. Their ADEF algorithm uses an exact initial aggregate and a real query broadcast. A contraction guarantee on a compressor by itself supplies no bound on the wire lengths of these messages. The contribution here is coupling the physical precision errors with a causal prediction and rounding scheme that makes the actual total bit count linear in $dN$ for $d\ge1$, including initialization.

[Ye, Xiao and Sun, A-DEED-GD, Theorem 4.1](https://arxiv.org/pdf/2006.11401v1#page=9) already analyze accelerated finite-bit computation with smooth components, strong convexity of the sum and geometrically decreasing quantization tolerances. Their per-iteration bit statement starts at iteration one. The geometric rate depends on the strong-convexity parameter. With curvature $\Theta(\varepsilon/R^2)$ and the quantization decay parameter $c_0$ chosen halfway between their $c$ and one, the inverse contraction gap is of order $K$. Applying that geometric estimate to reduce a fixed initial error to the requested tolerance costs an additional logarithmic factor. It does not address the local pooled devices. [Tyurin, ICLR 2026, Assumption 1.4](https://arxiv.org/pdf/2506.23836v2#page=2) models transmission time per real coordinate in a stochastic stationarity problem, a different cost and accuracy model.

This is an upper bound for two sites, including the exact local gradient case $D=0$. It gives no distributed lower bound, scaling guarantee for larger networks, or bound on the time needed for local numerical arithmetic. The notion of time is precisely the one in the [distributed execution template](../TemplateDistributed.lean).
