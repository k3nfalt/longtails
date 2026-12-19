# Even a known threshold device can delay every new direction

The [lower theorem](ThresholdErrorFeedbackLowerBound.lean) measures the number of calls needed to minimize a smooth convex function when the gradient device accumulates small updates until they cross a fixed threshold. The device is deterministic and its rule is public. Its silence is informative. The proof allows the optimizer to use that information.

## Model and result

Use the [threshold setup](../Setups/ThresholdErrorFeedback.lean) with the objective class from the [pooled setup](../Setups/PooledErrorFeedback.lean). The algorithm knows $d,L,R,D,\varepsilon$. The unknown differentiable convex function on $\mathbb R^d$ has $L$-Lipschitz gradient and a minimizer $x_\star$ of norm at most $R$. Here $L,R,\varepsilon>0$ and $D\ge0$. Each query can be any vector, chosen adaptively with private randomness. Starting with $r_0=0$, the device forms $v_t=\nabla f(y_t)+r_{t-1}$ and returns

$$
(q_t,r_t)=
\begin{cases}
(0,v_t) & \|v_t\|\le D,\\
(v_t,0) & \|v_t\|>D.
\end{cases}
$$

Only $q_t$ is observed. All calls count, including zeros. The optimizer cannot rescale the gradient, reset the device, command a transmission or query a value. It may return any point. Success requires an integrable objective gap with expectation at most $\varepsilon$ over the joint seed law.

This is hard thresholding with a single vector block. It models suppressing a whole message until the pending update justifies the cost of transmission. [Sahu et al., NeurIPS 2021, §4](https://arxiv.org/pdf/2108.00951v1#page=5) motivate the related coordinatewise policy and total distortion criterion. Their coordinate threshold and this whole-vector rule are different. The new practical assumption of the paired contribution is a shared, pathwise budget $\sum_{t\le n}\|r_t\|^2\le nD^2$ on every query history. It permits variable precision and distortion spikes. This fixed device satisfies even $\|r_t\|\le D$, as [proved in Lean](../Proofs/PooledFeedbackPackets.lean). Thus the lower bound does not depend on an adversary spending the budget strategically.

Let $T=LR^2/\varepsilon$ and define

$$
K=\lfloor\sqrt T/128\rfloor,\qquad
m=1+\left\lfloor\frac{DR}{64\varepsilon\sqrt K}\right\rfloor.
$$

For $K\ge1$ and $d\ge 2^{20}(Km+1)K^5$, **every randomized algorithm fails on some admissible instance at every budget strictly below $Km$**. The instance may depend on the algorithm and budget and is fixed before its random seed. For example, $L=R=1$, $\varepsilon=1/16384$ and $D=1/256$ give $K=1$, $m=2$ and allow every $d\ge3\cdot2^{20}$. Choosing $\varepsilon=LR^2/(128K)^2$ gives arbitrarily long chains.

The [upper theorem](PooledErrorFeedback.md) works in every dimension for every deterministic device satisfying the pooled budget, with accuracy on every execution and in expectation. The [inclusion proof](../Proofs/PooledFeedbackLower.lean) permits its use for this fixed rule. On the common parameter range both the threshold model and the larger pooled class have expected-gap call complexity

$$
\Theta\!\left(\sqrt T+T^{1/4}\frac{DR}{\varepsilon}\right).
$$

Here the upper and lower bounds sandwich the expected-accuracy problem in each class. In particular the lower theorem tests the weaker expected criterion. At $D=0$ this recovers the accelerated order. The price of compression dominates for $DR/\varepsilon\gg T^{1/4}$. For fixed positive $D,L,R$, the resulting $\varepsilon^{-5/4}$ dependence holds when the dimension grows sufficiently with the accuracy demand. There is no corresponding fixed-dimension claim.

## Why timing does not remove the obstruction

The baseline geometric construction is the parallel lower bound of [Diakonikolas and Guzmán, v3, Eq. (2.1) and Theorem 3.8](https://arxiv.org/pdf/1811.01903v3). Their wall already handles queries outside the unit ball. Here the number and timing of transmissions are determined by the function and the optimizer together. Treating the device as a periodic delay would discard a source of information.

1. **Keep gradients small everywhere.** Choose an injection $\pi$ of $K$ labels into the $d$ coordinates. Put $a=R/(2\sqrt K)$, $\delta=a/(16K)$ and $c=8\varepsilon/a$. Form
   $$
   F(x)=c\max\left\{2\|x\|-2R,\ -a,\
     \max_{0\le j<K}(-x_{\pi(j)}-4\delta j)\right\},\qquad
   f(x)=\min_z\{F(z)+\tfrac L2\|x-z\|^2\}.
   $$
   This is a nonlinear, nonseparable family. The max couples the hidden coordinates, and the wall uses every coordinate. In the region where the wall alone determines the proximal point, its radial gradient also couples coordinates. The point with value $a$ on the hidden coordinates and zero elsewhere has norm $R/2$ and attains $-ca$. The [envelope](../Proofs/PooledFeedbackEnvelope.lean) has gradient norm at most $4c$ and Lipschitz constant $L$. The [chosen scale](../Proofs/PooledFeedbackScale.lean) gives $4c/L\le\delta/4$.
2. **Count packets while preserving the zeros.** Each nonzero reply resets the buffer. Since $(m-1)4c\le D$, it takes at least $m$ calls to get the first packet or another one after a reset. For every possible packet count $q<K$, simulate a run that stops emitting after packet $q$, continuing to update the algorithm with zeros. Before that cap, when $j$ packets have arrived, compute the gradient with just the first $j+1$ facets. This [simulation](../Proofs/PooledFeedbackPackets.lean) depends only on the first $q$ labels.
3. **Couple the exact transcript.** If all remaining coordinates of a query within $3R$ have magnitude at most $\delta$, the next facet dominates all later ones throughout the relevant proximal neighborhood. Farther away the wall suffices. The [gradient identity](../Proofs/PooledFeedbackGeometry.lean) and [timing induction](../Proofs/PooledFeedbackTiming.lean) show that while the real count is at most $q$, the capped simulation has the same algorithm state. Below the cap it also has the same residual. At the cap, any further silent reply still gives exactly the required state update. This accounts for threshold equality and fully adaptive queries.
4. **Fix a hard instance before sampling.** For each seed, count large hidden coordinates in the simulated queries and outputs over all caps and all times. At most $(3R/\delta)^2$ coordinates per bounded observation can exceed $\delta$. The [finite averaging proof](../Proofs/PooledFeedbackCounting.lean) leaves at least half the injections with all necessary small-coordinate conditions. With fewer than $Km$ calls at least one label remains hidden, and the objective gap is at least $ca/2=4\varepsilon$ on those injections. Integrating the finite average proves failure for a single injection independently of the realized seed. No probability distribution on arbitrary algorithm states is needed.

## Comparison and limitations

The exact-gradient parallel lower bound supplies the geometric idea. A two-instance silence argument alone would suggest a cost of order $DR/\varepsilon$. The additional factor $T^{1/4}$ comes from forcing repeated discovery at the gradient scale needed to sustain $K$ hidden facets. The novelty claim concerns the matching complexity for absolute error feedback, including a fixed threshold with observable transmission times. It does not concern a new general parallel lower bound.

[Thomsen, Taylor and Dieuleveut, NeurIPS 2025, Assumption 1](https://proceedings.neurips.cc/paper_files/paper/2025/hash/ea9f05e43ff75fc8d70ba9ff1d18cfa5-Abstract-Conference.html) and [ICML 2026, §3](https://proceedings.mlr.press/v306/thomsen26a.html) give tight analyses for feedback algorithms with relative contraction. For $D>0$ this device has unit relative error on every nonzero vector of norm at most $D$. The present lower bound covers arbitrary algorithms using the specified gradient interface. The [upper note](PooledErrorFeedback.md) compares the absolute-compression bounds of Danilova and Gorbunov and the accelerated framework of Gao et al.

The dimension condition is sufficient for coordinate counting and can be very large. The result neither proves that dimension necessary nor bounds transmitted bits, the number of nonzero messages or elapsed time. It gives no lower bound for each individual device in the pooled class. In particular a device that always returns exact gradients belongs to the class for every $D$.
