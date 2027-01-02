# How much squared distance survives a random coordinate sweep?

For a positive definite real symmetric matrix $A$ with unit diagonal write $s=\lambda_{\min}(A)$, $a=1-s$, $R=na$ and $J=na^2$. From any fixed nonzero $x_0$, minimize $x^\top A x/2$ by random permutation coordinate descent (RPCD). Each sweep uses a fresh independent uniform permutation. At coordinate $i$ we query $(Ax)_i$ once and subtract it from $x_i$, exactly minimizing in that coordinate. Return the last iterate. After $K$ sweeps the error is

$$
P_K=\mathbb E\Vert x_{Kn}\Vert^2/\Vert x_0\Vert^2.
$$

The [setup and algorithm](../Setups/PermutationCoordinateDescent.lean) prescribe this method. An unrestricted solver could return the origin immediately. The same error recursion holds after translating a quadratic by its minimizer. Squared distance can increase even as objective energy decreases.

## Finite guarantee and the published conjecture

[Kim, Lee and Yun, ICML 2025](https://proceedings.mlr.press/v267/kim25x.html), [Conjecture 4.1](https://arxiv.org/pdf/2505.23152#page=7), propose that the limit of $P_K^{1/K}$ is at most the larger of $(1-1/n)^n$ and $(1-s/n)^{2n}$. We prove existence for every admissible instance and the **numerical inequality for every matrix and start when $s\ge 0.9$**. The general inequality for smaller $s$ remains unresolved here. See [true_limit and high_limit](../Proofs/RpcdLimit.lean). Reversing a sweep gives its energy adjoint. The expected squared energy inner product between the start and the iterate after $2K$ sweeps equals the squared Frobenius norm of the second moment matrix of $A^{1/2}x_{Kn}$. This sequence is log-convex and lies between $1/n$ and 1 times the square of expected energy. Its root limit thus controls the distance root, including the zero case.

Let $z$ maximize the following profile and let $M$ be its maximum, with $0.29\le M\le0.30$ [proved in Lean](../Proofs/RpcdPeak.lean).

$$
M=\max_{v>0}\frac{1-(1+v)e^{-v}}{v},\qquad q=M^2+\frac{10a}{1+31a}.
$$

For $0<a\le0.1$ and every integer $l\ge0$, [sweep_bound](../Proofs/RpcdExecution.lean) proves

$$
P_{l+2}\le (1+10J)q^l.
$$

The [public convergence theorem](PermutationSweeps.lean) charges exactly $n$ calls per sweep. For $\varepsilon\ge1$ it uses zero calls. Otherwise, if $d=(n-1)a$ vanishes one sweep suffices. For $0<d\le1/4$ it uses the ceiling of $\log(1/\varepsilon)/\log((1-d^2)/d^2)$. For larger $d$ and $s\ge0.9$ it uses two sweeps plus the ceiling of $\log((1+10J)/\varepsilon)/\log(1/q)$. The remaining range uses the [energy guarantee](../Proofs/RpcdEnvelope.lean) $P_K\le (s+R)(1-\min(s,1/2))^K/s$ rounded up to the first sufficient sweep count.

## Why the dimension enters twice

Write $B=A-sI$, $X=\Vert x\Vert^2$, $H=x^\top Bx$, $D=sX+H$. Large $R$ allows a large initial energy at unit distance. The key is to bound how much of it survives in directions that can persist.

* [Erase one coordinate](../Proofs/RpcdOrders.lean) from the random order. Conditioning on the last entry gives a variance bound through these deletions. The [update geometry](../Proofs/RpcdGeometry.lean) bounds the feature variance $\mathbb E H(x')-H(\mathbb E x')$ by $a(D(x)-\mathbb E D(x'))$ for one sweep.
* Independently keep each coordinate with probability $t$ and average over uniform orders of the retained set. The [mean path](../Proofs/RpcdFlow.lean) satisfies $f'=-sx-Bf+r$ with $\Vert r(t)\Vert^2\le ta^2D(x)$. In the absence of the residual, its endpoint multiplier is $m_s(v)=e^{-v}-s(1-e^{-v})/v$ with $m_s(0)=a$. The actual mean differs by $e$ with $X(e)+H(e)\le a^2D(x)/2$.
* Since $-sM\le m_s\le a$ and $\lvert vm_s(v)\rvert\le1$, the first sweep bounds expected feature energy by $2sMX+(a+a^2)D$. [Intermediate sweeps](../Proofs/RpcdTransfer.lean) contract $(1+s)X+(1+b)H$ with $b=1/(8a)+13/4$. The last sweep converts back to distance. This accounts for $1+J$ even when $R$ diverges.

## A persistent obstruction

For $0<a\le0.1$ and $R\ge17$, set $c=a/2$. The [matched_witness lemma](../Proofs/RpcdWitness.lean) gives an integer $k$ with $z\le ck\le z+c$, one admissible matrix and one fixed nonzero start for **all** $l\ge0$. With $m=\lfloor n/k\rfloor$, $N=mk$ and $h=(\max(0,M-3a))^2$ they satisfy

$$
P_{l+1}\ge h^l\max\bigl(h,\ (mc/2)(1-c)^{2k}(1-(1-c)^{2N})-1\bigr).
$$

On $m$ groups of size $k$ use $A=sI+c(\mathbf1\mathbf1^\top+\mathrm{blockdiag}(\mathbf1_k\mathbf1_k^\top))$, with identity padding. From active ones, the quantities $u=s+ck+c\sum x_i$ and $w_j=c(k-\sum_{i\in j}x_i)$ undergo pairwise averaging with mixing weight $c$ whenever group $j$ is visited. All contributions are nonnegative. Squaring and summing the retained amounts, then centering across groups, gives the second term for every first permutation. Symmetry makes mean differences of group totals evolve by one scalar. The mean profile bounds its magnitude from below and Jensen propagates the contrasts. Starting instead with a group difference gives the first term. See the [block](../Proofs/RpcdBlocks.lean) and [mode](../Proofs/RpcdModes.lean) arguments.

These are supporting inequalities for whole sweeps. They give no necessary budget for each public start or arbitrary partial sweeps. The following asymptotics are deductions from the finite formulas. As $a\downarrow0$ with $R\ge17$, both exponential bases approach $M^2\approx0.08906$. When $J$ diverges the second term inside the maximum is asymptotic to $Je^{-2z}/(8z)$, approximately $0.00193J$. Its finite onset is late. For bounded $J$ the first term suffices. Thus the worst-case error for every $K\ge2$ has prefactor of order $1+J$ with bases $M^2+O(a)$ and $M^2-O(a)$. This identifies a sharp limiting root even though the finite constants differ substantially.

## Equal-call comparison

[Li and Sun, Theorems 3.2 and 3.4](https://arxiv.org/pdf/2612.09654#page=9) give the order for objective error. Converting their upper bound to distance gives the energy guarantee above. [Kim, Lee and Yun, Theorem 3.3 and Appendix G](https://arxiv.org/pdf/2505.23152) already analyze highly symmetric matrices. On just $A=sI+a\mathbf1\mathbf1^\top$ from ones, the separation is much easier. When $R$ diverges and $J$ vanishes, two permutations suffice eventually at fixed tolerance by the structured recurrence. The advance here is uniform control of **all** matrices together with persistence of the worst-case scale as the sweep count grows.

For independent uniform coordinate draws with replacement, put $p=1-1/n$. At $T$ calls the [independent recursion](../Proofs/RpcdIndependent.lean) gives an upper bound $(s+R)(1-s/n)^T/s$ for all starts and matrices. For the preceding ones example with $n\ge2$, a lower bound is

$$
p^T\left(1+(n-1)a^2\sum_{j=0}^{T-1}(s^2p)^j\right).
$$

One can also condition on the last visit to each coordinate and square its conditional mean. As $a$ tends to zero with $R$ diverging and $J$ bounded, the worst-case cost at fixed tolerance in $(0,1)$ is bounded in sweeps for RPCD and grows as $\log R$ in units of $n$ independent draws.

The table evaluates these bounds outside Lean at $\varepsilon=0.01$ using $M\le0.30$. Error columns use the **same** $T=nK$ calls. The last column brackets the smallest sufficient worst-case independent budget by finding the first integer crossing of each bound. The lower expression's successive ratios decrease, so a crossing below the target cannot be followed by a rebound.

| $n$ | $s$ | RPCD sweeps $K$ | Energy conversion sweeps | RPCD upper | Independent lower | Independent calls |
|---:|---:|---:|---:|---:|---:|---:|
| 100 | 0.9 | 9 | 11 | 0.005091 | 0.000707 | 637–786 |
| 1,000 | 0.99 | 5 | 11 | 0.009205 | 0.03887 | 6,358–7,080 |
| 10,000 | 0.99 | 6 | 14 | 0.008421 | 0.12637 | 85,366–93,231 |
| 1,000,000 | 0.9999 | 4 | 14 | 0.009109 | 0.92958 | 8,532,151–9,221,308 |

The first row favors the independent upper certificate. The other rows certify a strict advantage in this error metric. The comparison depends on initialization, counts scalar queries only and gives no typical-data or wall-clock ranking.
