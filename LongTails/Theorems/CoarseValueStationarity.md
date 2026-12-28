# How accurate must function values be to protect gradient descent from faulty replies?

A smooth nonconvex optimizer can tolerate $k$ arbitrary oracle failures at an extra cost proportional to $k$ if it sees values accurate to the scale of one descent step. What if it only sees a coarse loss? Write
$$
T=L\Delta/\varepsilon^2,\qquad
s=\sqrt{L\min\{\eta,\Delta\}}/\varepsilon .
$$
Here $\eta$ bounds the absolute error of an ordinary loss report. The [upper theorem](CoarseValueStationarity.lean) and [matching lower theorem](CoarseValueStationarityLowerBound.lean) give the high-dimensional minimax number of joint calls up to universal factors,
$$
\Theta\big(T+k(1+s)\big).
$$
The lower bound applies for $T\ge 2^{26}$ and $d\ge 2^{32}(1+\lfloor T/2^{25}\rfloor)^4$. The upper bound applies in every dimension. The [lower note](CoarseValueStationarityLowerBound.md) details the dimension requirement, randomization and strict budget threshold.

## What changes with precision

* At $\eta=O(\varepsilon^2/L)$ the complexity is $\Theta(T+k)$. This recovers the order of the [earlier accurate-value result](CorruptedFirstOrderDescent.md).
* For $\varepsilon^2/L\ll\eta\ll\Delta$, the additional term scales as $k\sqrt{L\eta}/\varepsilon$. This matters for total cost when $k\sqrt{L\eta}/\varepsilon$ dominates $T$.
* At $\eta\ge\Delta$ the complexity saturates at $\Theta(T+k\sqrt T)$. For $\eta>\Delta$ the algorithm's decisions ignore the reported values. A gradient-only solver can run this branch with dummy scalar replies. Conversely a gradient-only solver can ignore the scalars in the joint model, so the lower bound applies to it too. This is a reduction from the formal finite-precision results. No assumption that $|f|\le\Delta$ is needed.

For example, take $k=\lceil T\rceil$. Accurate values cost order $T$, precision $\Delta/\sqrt T$ costs order $T^{5/4}$, and gradients alone cost order $T^{3/2}$. Thus values can change the polynomial order even in dimensions where exact gradients alone already attain the optimal clean rate. When $k\lesssim\sqrt T$, all three total costs are of order $T$.

## Problem and oracle

The [setup](../Setups/CoarseValueStationarity.lean) gives the algorithm $d,x_0,L,\Delta,\varepsilon,k,\eta$ and the failure allowance $\delta\in[0,1/4]$. Here $L,\varepsilon>0$, $\eta,\Delta\ge0$ and $k$ is a nonnegative integer. The unknown differentiable $f$ on $\mathbb R^d$ has $L$-Lipschitz gradient and $f(x_0)-\inf f\le\Delta$. The infimum is finite and unknown. A call at any $x$ returns a scalar and a vector. On every reachable history, at most $k$ replies may violate
$$
|v-f(x)|\le\eta,\qquad u=g(x),\qquad
\|g(x)-\nabla f(x)\|\le\varepsilon/8
$$
for one fixed map $g$ satisfying the last inequality everywhere. Clean scalars may vary. Faults can alter both fields arbitrarily, observe the query and history, and occur consecutively. Only the oracle is vulnerable. Every call, including repetitions, counts. There is no algorithm restriction. Success means the outer probability of $\|\nabla f(X)\|>\varepsilon$ is at most $\delta$ under the joint seed law. The deterministic construction succeeds on every execution.

One use case is repeatable full-gradient computation with a separately rounded loss report. Rounding the loss to the nearest multiple of $2\eta$ gives the prescribed error for $\eta>0$. Rounding each gradient coordinate to the nearest multiple of $\varepsilon/(4\sqrt d)$ gives the vector bound for $d\ge1$. Exact replies also qualify. The budget models transient failures of evaluations, with reliable optimizer memory. [Altenbernd et al., §§I–III](https://arxiv.org/abs/2604.00726v1) discuss silent corruption in training. A worst-case temporal budget is a modeling choice here, not a fault frequency inferred from those experiments.

An interacting nonlinear family is $f(x)=\lambda\|x\|^2/2+\sum_i a_i(1-\cos\langle u_i,x\rangle)$ for dense nonorthogonal directions and $a_i,\lambda>0$. Take $L\ge\lambda+\sum_i a_i\|u_i\|^2$ and $\Delta\ge f(x_0)$ since $f(0)=\inf f=0$. The Hessian can have negative curvature, for instance when one term dominates in its direction at phase $\pi$. The linear part of the gradient grows without bound. A global clipping analysis that charges a fixed upper bound on gradient norms to each fault would exclude even this family.

## Algorithm and proof

The [algorithm](../Algorithms/CoarseValueSearch.lean) returns the point certified by a vote, with an absorbing final state. Its public budget is
$$
\left\lceil100000\big(1+T+k(1+s)\big)\right\rceil .
$$
It uses $m=1+\lceil s\rceil$, $n=64m$, $B=n^2$, $h=\varepsilon/(8L)$ and $D=Bh\varepsilon/32$. In particular $D\ge16\min\{\eta,\Delta\}$. An initial $2k+1$ calls yield a median plus $2\eta$, denoted by $a$.

1. At stack depth $j$, take $2m+1$ values at the current point. For $\eta\le\Delta$, pass if the median is at most $a-jD$. For $\eta>\Delta$, pass only at the root. On failure pop one point, retaining the root if necessary.
2. On a pass, attempt $B$ moves. A large reply moves by $-hu/\|u\|$ if no votes are pending. After $B$ moves push the endpoint and check again.
3. A reply of norm at most $3\varepsilon/4$ adds a vote without moving. A large reply cancels one pending vote if possible. Return at $k+1$ pending votes. A point whose fixed clean reply is large cannot get that many votes. Otherwise its true gradient norm is at most $7\varepsilon/8$. Repeatability fixes the clean vote at each point. Alternating admissible errors around the threshold could otherwise cancel votes forever.

The main estimate concerns a block with at most $m$ faulty moves. In units $F=f/(h\varepsilon)$ and $U=\|\nabla f\|/\varepsilon$, [each move](../Proofs/CoarseValueMove.lean) changes $U$ by at most one. A faulty move increases $F$ by at most $U+1$. A clean move decreases it by at least $1/8+U/4$. The [block proof](../Proofs/CoarseValueBlock.lean) splits the path into $n$ windows of length $n$. In each window put $a'=\max(0,U_{\rm start}-n)$. Then $a'\le U\le a'+2n$. With $b$ faults the decrease is at least
$$
n(1/8+a'/4)-b(2a'+2n+2).
$$
Since $8b\le n$, the unknown gradient scale cancels. Summing leaves at least $B/16$ decrease, or $2D$ in objective units. This handles concentrated bursts and changes of direction along nonlinear trajectories.

The [ledger](../Proofs/CoarseValueLedger.lean) assigns each nonroot stack entry a signed cost $\pm(B+2m+1)$. The positive sign requires $\eta\le\Delta$ and $f(x)+\eta\le a-jD$. With at most $m$ combined check and movement errors, a rejected entry has negative sign, or an accepted block creates a positive child. For $\eta>\Delta$, a completed lightly corrupted root block would contradict the initial gap. A wrong stack transition costs at most two blocks and requires more than $m$ errors, hence costs $O(m)$ per fault. Pending votes have a separate signed count. Each clean vote operation adds one to that count and each faulty one loses at most one. This avoids paying $k$ at every near-stationary trial. The [checks](../Proofs/CoarseValueProgress.lean), [walk](../Proofs/CoarseValueWalk.lean), [cost bound](../Proofs/CoarseValueBudget.lean) and [execution proof](../Proofs/CoarseValueExecution.lean) give the displayed budget including the initial median and any calls after certification.

## Prior work and reductions

[Carmon et al., v3, Theorem 2](https://arxiv.org/abs/1710.11606v3) give the smooth clean lower bound for $p=1$. Clean gradient descent attains order $T$ for a selected point. Repeating every gradient $2k+1$ times recovers the fixed clean vector, giving $O((1+T)(1+k))$. This is order $T^2$ at $k=\lceil T\rceil$. Repeating clean scalar queries cannot improve the worst-case precision because the same signed error can recur. The [earlier stack](CorruptedFirstOrderDescent.lean) uses $\eta=\varepsilon^2/(128L)$ and needs one clean step to pay for the uncertainty on both sides of a comparison. Simply grouping $B$ steps and charging a whole failed block to one error gives an overhead of order $kB$. The window estimate and repeated checkpoint test together reduce this to order $k\sqrt B$. Restarting without scalar information gives the saturated rate and loses a factor of order $\sqrt{\Delta/\eta}$ in the intermediate regime when both fault terms dominate.

[Zhang and Cutkosky, ICML 2025, §2, Eq. (4) and Theorem 5.1](https://proceedings.mlr.press/v267/zhang25o.html) include arbitrary replacements in a clipped corruption budget for bounded clean gradients and prove convex online regret. [Chang et al., OPT 2022, Theorem 5](https://opt-ml.org/papers/2022/paper26.pdf) analyze objective error under a PL condition, bounded gradients and a magnitude budget. [Scheinberg and Xie, v1, §3.2 and Theorem 3](https://arxiv.org/abs/2511.19411v1) require a probabilistic accuracy condition for unreliable inputs. A deterministic burst can make the next reply wrong with certainty. These guarantees do not yield the claimed temporal-budget stationarity rate. The contribution is the matching precision law under arbitrary replacement, including its gradient-only consequence. It does not address unknown budgets, corruption of optimizer state, or general stochastic gradients.
