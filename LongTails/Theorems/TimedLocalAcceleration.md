# When local steps reduce elapsed time

[The Lean theorem](TimedLocalAcceleration.lean) gives a fixed deadline for minimizing a smooth convex population loss. A worker can evaluate the same fresh sample at two points, paying $2h$ seconds. It costs $b$ seconds to transmit one bit on a link. Under mean-square Lipschitz variation of the gradient noise, **local steps can improve even the accelerated Minibatch SGD and single-worker time guarantees** of [Fradin, Richtárik and Tyurin, Section 2.4](https://arxiv.org/pdf/2509.23207v1). The comparison is for their dense-vector communication convention. The local algorithm pays for every bit, including headers.

For instance, take $h=L=D=\sigma=S=1$, $m=N^3$ helpers, $bd=N^2$ and target expected excess $\varepsilon=N^{-3}$. For any fixed or polynomially growing positive dimension, the deadline is $O(N^3(\log N)^{3/4})$. With even a single bit per coordinate for the vector exchange, the accelerated minibatch benchmark scales as $N^{7/2}$ and the unaccelerated benchmark as $N^5$. The new gain comes from using the interval between exchanges for a sequence of adaptive *local* queries.

## Problem and information

The [setup](../Setups/TimedPairedGradients.lean) takes the homogeneous convex case of [Fradin et al., Assumptions 1.1–1.4](https://arxiv.org/pdf/2509.23207v1). On $\mathbb R^d$, $f$ is differentiable, convex and $L$-smooth, with a minimizer $r$ of norm at most $D$. The public starting point is zero, by translation. The gradient oracle $G(x,\xi)$ is jointly measurable and unbiased, with square-integrable noise $e(x,\xi)=G(x,\xi)-\nabla f(x)$ satisfying, for all $x,c$,
$$
\mathbb E\|e(x,\xi)\|^2\le\sigma^2,\qquad
\mathbb E\|e(x,\xi)-e(c,\xi)\|^2\le S^2\|x-c\|^2.
$$
The second inequality is additional. It is [Dahan et al., Eq. (4)](https://arxiv.org/pdf/2606.01128v2) used directly, without requiring convex or uniformly smooth sample losses. The uncentered mean-square smoothness assumption of [Arjevani et al., Eq. (4)](https://arxiv.org/pdf/1912.02365v2) implies it by centering. We keep $S$ separate from $L$ since deterministic regularization can increase $L$ without increasing $S$. We require $L,D,h,\varepsilon>0$, $b,S,\sigma\ge0$, and $m\ge1$. The bounds, dimension, worker count and sample space are public. The sample law, oracle, loss and solution are private.

There is one computing leader and there are $m$ computing leaves. Each processor accepts one serial job at a time. A job requests a batch mean of $k$ singles at one point or a depth-$k$ adaptive policy with two evaluations per draw. Each pair of points is chosen before seeing its replies. Subsequent points can depend on the replies. The policy returns two vectors locally. No sample can be revisited on another draw. Jobs take $kh$ or $2kh$ seconds respectively. A zero-length batch uses no samples. Draws are jointly IID over job indices, workers and positions, expressed with three nested IID laws. In particular, the repeated evaluations require access beyond a black box returning an independent sample on every call. This is natural when the example or simulation randomness can be held locally for the second evaluation.

The star has concurrent, dedicated, directed links with zero additional latency. In each synchronous exchange the leader multicasts one identical frame on all outward links, and each leaf sends one frame to the leader. Routing is fixed by role, so the target field is redundant. There is one outstanding send per node until its exchange is received. Transmission starts at submission and lasts $b$ times the frame length. Delivery waits for the maximum of the individual finish times. Computation and communication have separate resources. Local algebra and encoding are free as in an oracle model. Every frame includes the [template's](../TemplateDistributed.lean) 64 bits, even when the payload is empty. A shared serial uplink or a serialized broadcast would require different accounting.

### Examples

For smooth generalized linear models, sample gradients with random Lipschitz constant $H(\xi)$ permit $S^2=\mathbb E H^2$. Logistic regression with correlated features of finite fourth moment works with $S^2=\mathbb E\|a\|^4/16$ and $\sigma^2=\mathbb E\|a\|^2$. Any deterministic quadratic regularizer cancels from the noise differences.

To see why a bound by the population Bregman divergence can fail even on the working ball, take nonorthogonal unit vectors $a_i$ spanning the space, positive weights summing to one and
$$
 f(x)=\sum_i w_i\phi(a_i^\top(x-r)),\qquad
 \phi(u)=u^2/2-\log\cosh u.
$$
Here $\phi''=\tanh^2$ and $L=1$ suffices. Add to the gradient a random fair sign times $\sigma\sin((S/\sigma)a_1^\top(x-r)+\pi/4)a_1$ for $S,\sigma>0$. This is bounded, centered gradient noise satisfying the two inequalities. One of the two sample losses has negative curvature along $a_1$ at $r$. The coupled population loss remains convex and nonlinear, with positive noise at the optimum. Along $r+u a_1$ the squared noise increment from $r$ is of order $S^2u^2$, whereas the objective gap is $O(u^4)$. For $\|r\|<D$ no finite multiple of the gap controls this increment even inside the ball.

## Deadline and output

Write $Z=(\sigma D/\varepsilon)^2$. The [budget](TimedLocalAcceleration.lean) uses
$$
\begin{aligned}
 w &= 17+\left\lceil\log_2\left((d+1)
      \left(1+(L+S)D^2/\varepsilon+Z\right)\right)\right\rceil,\\
 C &= b(dw+64),\qquad K=1+\lfloor C/h\rfloor,\\
 R &= \left\lceil \frac{16D\sqrt{L/\varepsilon}}{K}
       +32D\sqrt{\frac{S}{\varepsilon\sqrt K}}
       +\frac{512Z}{mK}\right\rceil,\\
 T &= R(3Kh+2C).
\end{aligned}
$$
The root returns the last epoch point $z_R$ with $\mathbb E[f(z_R)-f(r)]\le\varepsilon$. This includes measurability, integrability and finite event execution at every deadline up to $T$. There is no confidence parameter, expected stopping-time substitution or selection pass. There are $(m+2)KR$ gradient evaluations. No initial packet is required since all nodes know the first point. The final broadcast is charged.

For $H=h+C$, $Kh$ lies between $H/2$ and $H$. The time bound therefore scales as
$$
 H + hD\sqrt{L/\varepsilon}
   + h^{1/4}H^{3/4}D\sqrt{S/\varepsilon}+ hZ/m .
$$
This choice of $K$ balances the fixed cost of an exchange against sequential computation. Holding the word width fixed, the unrounded expression for $R$ decreases with depth while $KR$ increases. Replacing the ceiling by the maximum of one and its argument preserves both monotonicities up to a factor two. Thus choosing depth at this balance is within a constant factor of optimizing the displayed deadline over depths.

## Local algorithm

The [algorithm](../Algorithms/TimedLocal.lean) starts with $(z,v)=(0,0)$ and $q=4D^2/(R^2\varepsilon)$. In epoch $t=0,\ldots,R-1$, put $J=t+2$, $A=2qJ$ and $M(d)=(tz+2d)/J$. Each helper holds the same decoded and projected approximation $c$ to $M(v)$. The helpers take $K$ single gradients each at $c$ and send encoded clipped means. The leader averages the decoded means to obtain $a$.

The leader starts $u=p=v$. For $i=0,\ldots,K-1$ set $s=i^2/K^2$, $\ell=(2i+1)/K^2$ and
$$
 x=M\left(\frac{sp+\ell u}{s+\ell}\right),\qquad
 g=G(x,\xi)-G(c,\xi)+a .
$$
With $\Pi_D$ the projection onto the centered radius-$D$ ball, update
$$
 u^+=\Pi_D\left(\frac{u+\ell v-\ell A g}{1+\ell}\right),\qquad
 p^+=\frac{sp+\ell u^+}{s+\ell}.
$$
Set $(z^+,v^+)=(M(p),(u+p)/2)$ using the terminal pair, then transmit the next extrapolated point. The [protocol](../Algorithms/TimedLocalProtocol.lean) spends $Kh+C$ on gathering and $2Kh+C$ on the path and broadcast. The helpers wait during this path. The benefit uses many sequentially adaptive local steps on one worker and pooled estimates on the others. It does not establish a speedup for canonical FedAvg.

The [schedule proof](../Proofs/TimedLocalSchedule.lean) identifies the framed messages with the quantized vectors above and the final root data with the mathematical recursion. [Event transitions](../Proofs/TimedLocalEvents.lean) keep a per-node record of jobs, transmissions and received stages. [Deadline induction](../Proofs/TimedLocalDeadline.lean) shows that in the absence of a ready event every stage whose deadline has passed is complete. [Termination](../Proofs/TimedLocalExecution.lean) uses a decreasing count of remaining actions, possible wakes and time advances.

## Why both levels can accelerate

For the exact pooled mean $\bar g$ at the *decoded* point $c$, write $b_0=\bar g-\nabla f(c)$ and $d_0=a-\bar g$. Conditional on prior epochs, $\mathbb E b_0=0$ and $\mathbb E\|b_0\|^2\le\sigma^2/(mK)$. During the local path $b_0$ is fixed, so the iterates depend on it. The pull towards $v$ pays for its interaction with $u^+-v$, leaving the linear term against the pre-batch $v-r$ and a cost proportional to $\ell A^2\|b_0\|^2$. Projection allows $d_0$ to be charged by its first moment.

Concretely, put $\delta=\varepsilon/(64D)$ and $B=4(L+S)D+4\sigma^2/\delta+\delta$. Clip each helper's mean to radius $B$, then use a coordinate grid of spacing $\delta/(2(d+1))$. For the extrapolated point scale the spacing by $D/B$ and project after decoding. The [precision proof](../Proofs/TimedLocalPrecision.lean) verifies the grid range, $\|\nabla f(c)\|\le B/2$ and $S\|M(v)-c\|\le\delta$. The clipping residual for a mean $X$ is at most $2\|X-\nabla f(c)\|^2/B$. Averaging the resulting bounds gives $\mathbb E\|d_0\|\le\delta$ [under only second moments](../Proofs/TimedLocalPool.lean).

The main difficulty is to control the fresh difference noise without charging a fixed variance at every step. Consider
$$
 2qJ^2s[f(M(p))-f(r)] + \|u-r\|^2+s\|p-r\|^2+
 \frac{1-i/K}{4}\,s\|p-v\|^2 .
$$
The [projected energy estimate](../Proofs/TimedLocalEnergy.lean) retains $\|u^+-u\|^2/2+3\ell\|u^+-v\|^2/4$ of slack. Conditional on the batch and current state, the fresh variance costs at most
$$
 4(\ell A)^2\left[2\delta^2+
 \frac{8S^2}{J^2(s+\ell)}
 \left(s\|p-v\|^2+\ell\|u-v\|^2\right)\right].
$$
The choice to sample at the extrapolated center supplies $J^{-2}$. The factor $\ell^2/(s+\ell)\le4/K^2$ makes the contribution of $p-v$ affordable from the decrease of the last coefficient by $1/(4K)$. Jensen's inequality for $p^+$ and the retained slack pay for the other distances. The [drift inequality](../Proofs/TimedLocalWeights.lean) and [one-step proof](../Proofs/TimedLocalStep.lean) need $64qL\le K^2$ and $8192q^2S^2\le K$. This is what permits a deterministic $K$-step path and preserves the $L/K^2$ term.

The [inner proof](../Proofs/TimedLocalEpoch.lean) telescopes over the path. For $U_t=qt(t+2)[f(z_t)-f(r)]+\|v_t-r\|^2$, [integration over both jobs](../Proofs/TimedLocalOuter.lean) gives
$$
 \mathbb E[U_{t+1}\mid z_t,v_t]\le U_t+
 2A^2\sigma^2/(mK)+2AD\delta+4A^2\delta^2 .
$$
The [budget proof](../Proofs/TimedLocalBudget.lean) absorbs all three terms and $U_0\le D^2$. The resulting epoch scale corresponds to
$$
 \left(\frac{L}{K^2}+\frac{S}{\sqrt K}\right)\frac{D^2}{R^2}
     +\frac{\sigma D}{\sqrt{mKR}},
$$
with the word width chosen for the requested accuracy.

## Comparisons

**Elapsed-time benchmarks.** Put $A_0=LD^2/\varepsilon$, $n=m+1$. At the same expected excess target, [Fradin et al., Theorem 2.2, Eq. (3)](https://arxiv.org/pdf/2509.23207v1) give, up to constants,
$$
 \min\{(h+\tau)A_0+hZ/n,\ h(A_0+Z)\}.
$$
Their Section 2.4 replaces $A_0$ by $\sqrt{A_0}$ with accelerated minibatch and accelerated single-worker methods. Optimizing the batch length in a bound with $U$ sequential rounds uses order $\max(1,Z/(nU))$ samples per node per round, giving the displayed noise cost. The new oracle supports the same single-gradient queries. Comparing with these methods gives them the benefit of exact vector exchanges. On the same concurrent star a gather and a broadcast of $w$-bit coordinates cost $2C$. We also compare to the more optimistic accounting $\tau=bd$, ignoring the return trip, headers and all but one bit per coordinate. This is a comparison of **guarantees** with dense-vector time prices. It is neither a lower bound for arbitrary compressed protocols nor a statement that $d$ bits suffice to transmit real vectors exactly.

| Parameters varying with $N$, with $L=D=h=\sigma=1$ | New deadline | Minibatch | Accelerated minibatch | Accelerated single worker |
|---|---|---|---|---|
| $S=1,\ bd=N^2,\ m=N^3,\ \varepsilon=N^{-3}$ | $O(N^3\log^{3/4} N)$ | $N^5$ | $N^{7/2}$ | $N^6$ |
| $S=N^{-3/2},\ bd=N,\ m=N^6,\ \varepsilon=N^{-4}$ | $O(N^2\log^{3/4} N)$ | $N^5$ | $N^3$ | $N^8$ |

Here and below dimensions can be fixed or grow polynomially in $N$. With the actual packet width $w=\Theta(\log N)$ the local depths are respectively $\Theta(N^2\log N)$ and $\Theta(N\log N)$. In both cases $R=\Theta(N/\log^{1/4}N)$. In the second example one may alternatively set $\sigma=N^{-2}$ and $m=N^2$. The new and accelerated minibatch orders persist, and the accelerated single-worker benchmark becomes $N^4$. The gain requires costly communication, enough workers to suppress the statistical term and sufficient noise to make the single-worker guarantee slow. The constants in the proved deadline are large, so these asymptotic regimes need not yield practical crossovers. Single-worker acceleration is preferable in the noiseless case and the local bound can lose for large $S$.

**A stronger reduction than plain minibatching.** [Allen-Zhu, Katyusha X, Lemmas 3.3 and 4.1, Theorem 4.6](https://arxiv.org/pdf/1802.03866v1) provide a useful test. Although the theorem concerns finite sums, one can use the inner lemma for the population loss tilted by $\langle b_0,x\rangle$, with an exact unquantized pooled snapshot at $y$. Conditional on that snapshot, the estimator is unbiased for this tilted problem with variance at most $S^2\|x-y\|^2$. Using the geometric stopping argument in Appendix B with mean length $K\ge 2$, the lemma requires
$\eta\lesssim\min(1/L,1/(S\sqrt K))$.
Writing $\lambda=K\eta$, removing the tilt at endpoint $x'$ against any pre-batch comparator $u$ costs $\mathbb E\langle b_0,u-x'\rangle$. The term against $u-y$ vanishes. Young's inequality pays for the remainder with $\mathbb E\|x'-y\|^2/(8\lambda)+2\lambda\sigma^2/(mK)$, leaving half the negative displacement term in Lemma 3.3. Halving the outer step in Lemma 4.1 and summing with weights of order $(t+2)^2$ gives order
$$
 \frac{D^2}{\lambda R^2}+\frac{R\lambda\sigma^2}{mK}.
$$
Optimizing $\lambda$ subject to the step cap gives $(L/K+S/\sqrt K)D^2/R^2+\sigma D/\sqrt{mKR}$. This comparison grants expected running time and idealized communication. The first example does not separate the leading polynomial order from this reduction. In the second example the $L/K$ term requires a benchmark time of order at least $(K+N)N^2/\sqrt K$ even ignoring sampling, minimized at $K=N$ with order $N^{5/2}$. The new bound replaces $L/K$ by $L/K^2$ while retaining the $S/\sqrt K$ term, using fixed job lengths and actual finite messages.

[Lan and Li, Eq. (2.4) and Propositions 2.2 and 2.4](https://arxiv.org/pdf/2311.02814v2) already use accelerated outer iterations with two inner outputs. Their SGD certificate needs inner length of order at least $(L+\beta)/\beta$ for a fixed relative tolerance and proximal weight $\beta$, leading to the $L/K$ scale. Bounding the difference variance uniformly by $4S^2D^2$ on the ball leaves an additive inner noise term of order $S^2D^2/(\beta K)$. Controlling the weighted displacement from the extrapolated center is essential here.

**Other oracle models.** [Dahan et al., Local MixVR, Theorem 2.2 and Algorithm 3](https://arxiv.org/pdf/2606.01128v2) assume smooth sample losses, with convex samples in the stated setup. Their bound scales as
$LD^2/(KR)+\widetilde\sigma D/(\sqrt K R)+\widetilde\sigma D/\sqrt{mKR}$ with $\widetilde\sigma$ of order $\sigma+SD$. It already demonstrates a benefit of local steps with paired queries. Its deterministic and drift terms have one power of $R$. [Lin et al., Assumption 1 and Theorem 3.6](https://arxiv.org/pdf/2304.07504) study a strongly convex finite sum under average second-order similarity with component access and local subproblems. An exact finite-sum refresh or repeated optimization of a retained sample is unavailable here. [Tyurin, Theorem 1.5](https://arxiv.org/pdf/2603.20735v1) treats bandwidth for nonconvex stationarity with a different oracle and accuracy target.

The earlier [LocalAcceleration contribution](https://github.com/k3nfalt/longtails/pull/337) proved a synchronization bound for paired gradients under a centered Bregman bound $2V B_f(c,x)$ and variance at the solution. We reuse parts of its sampling proof and momentum calculation. The assumptions are incomparable. The example above violates its Bregman condition, and uniform variance here excludes some growing-noise instances there. Regularization by $\lambda\|x\|^2/2$ permits $V=S^2/\lambda$, but the usual worst-case bias budget requires $\lambda=O(\varepsilon/D^2)$. Substitution into its $VD^2/(KR^2)$ term yields a round requirement of order $SD^2/(\varepsilon\sqrt K)$ using this reduction, compared with the square root of that quantity here. Its initialization term $\sigma D/(\sqrt K R^2)$ can also dominate. Conversely, small $V$ can favor the earlier guarantee.

The new contribution is the joint time guarantee for a population oracle with these two moments, including the deterministic acceleration term, paid paired evaluations and finite-bit execution. It does not establish optimality for the star or remove the need for common-sample access. The comparison with the published and preprint results above is based on their stated assumptions and the reductions described here.
