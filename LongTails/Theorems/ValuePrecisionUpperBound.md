# How accurately must a loss be reported to protect optimization from faulty gradients?

[Upper theorem](ValuePrecisionUpperBound.lean) · [Lower theorem](ValuePrecisionLowerBound.lean) · [Hard instances](ValuePrecisionLowerBound.md) · [Setup](../Setups/ValuePrecisionStationarity.lean) · [Algorithm](../Algorithms/PrecisionDescent.lean)

A loss measurement too coarse to certify one descent step can still save a polynomial number of gradient evaluations. Let \(L\) bound gradient Lipschitzness, \(\Delta\) bound the initial objective gap, \(\eta\) bound the absolute error of a clean loss report, and \(k\) bound the number of arbitrary joint reply replacements. Put
\[
 T=L\Delta/\varepsilon^2,\qquad s=\sqrt{L\min\{\eta,\Delta\}}/\varepsilon .
\]
The minimax call complexity for returning one \(\varepsilon\)-stationary point in the high-dimensional regime below is
\[
                  \Theta\big(T+k(1+s)\big).
\]
The upper theorem uses \(\lceil 16384(1+T+k(1+s))\rceil\) calls. The deterministic algorithm succeeds on every allowed history. The lower theorem allows randomization and even failure probability \(1/4\). There is no logarithmic gap.

For example, take \(k=T\) integral and \(\eta=\Delta/\sqrt T\). The cost is \(\Theta(T^{5/4})\), compared with \(\Theta(T^{3/2})\) without values and \(O(T^2)\) for replicating each gradient query. At \(\eta=O(\varepsilon^2/L)\) the cost is \(\Theta(T+k)\). Values cease to help in order at \(\eta\ge\Delta\). The gradient-only endpoint follows because in this regime all branching and output decisions ignore scalars, and any gradient-only algorithm can discard the scalar channel. The pair formally uses a joint oracle throughout. For \(k(1+s)=O(T)\), the clean term masks the cost of faults.

## Problem and motivation

A call at any point of \(\mathbb R^d\) returns a scalar and a vector. The differentiable function is bounded below, has globally \(L\)-Lipschitz gradient and satisfies \(f(x_0)-\inf f\le\Delta\). On clean calls the vector is a fixed map \(g(x)\) with \(\|g(x)-\nabla f(x)\|\le\varepsilon/8\), and the scalar may vary anywhere within \(\eta\) of \(f(x)\). Along each reachable history at most \(k\) calls violate either condition. An adaptive oracle may choose the timing and arbitrary magnitudes, including a burst of \(k\) failures. There is no stochastic independence, distributional assumption, or bound on the iterates. All calls count, including repeats. The solver knows \(x_0,d,L,\Delta,\eta,\varepsilon,k\) and the permitted failure probability, without knowing a lower bound on the loss or the failure locations.

Both theorems use \(L,\varepsilon>0,\ \eta\ge0,\ T\ge2^{26}\) and \(d\ge2^{32}(1+\lfloor T/2^{25}\rfloor)^4\), with any integer \(k\ge0\) and any failure tolerance in \([0,1/4]\). The upper proof needs only nonnegative gap and no dimension threshold. The shared restrictions serve the clean lower construction. Success bounds the outer probability of \(\|\nabla f(X)\|>\varepsilon\) under the product of algorithm and oracle laws. The algorithm returns the certified point, with remaining calls leaving it unchanged.

The model separates transient evaluation failures from persistent precision limits. For a repeatable full-batch computation one can round each exact gradient coordinate to a grid of spacing \(\varepsilon/(4\sqrt d)\), and independently round the scalar to spacing \(2\eta\) for positive \(\eta\), using exact reports at zero. The Euclidean and scalar errors satisfy the stated bounds. [Ma et al., ACL 2025](https://aclanthology.org/2025.acl-long.996/) and [Xia et al., TrainSDC, v1](https://arxiv.org/abs/2608.30769v1) motivate silent errors in training. The hard fault budget and intact optimizer memory are modeling assumptions. The theorem does not cover memory corruption or fresh minibatch gradients. Repeatability is used for the stationarity vote. Arbitrarily varying clean vectors can straddle the decision threshold and cancel votes indefinitely.

For a nonlinear family take
\[
 f(x)=\lambda\|x\|^2/2+\sum_j a_j(1-\cos\langle u_j,x\rangle)
\]
with positive weights, \(\lambda>0\) and dense nonorthogonal directions. One may take \(L=\lambda+\sum_j a_j\|u_j\|^2,\ \Delta=f(x_0)\). The minimum is zero, curvature can be negative when one term dominates, and gradients are unbounded. This family permits coordinate interactions in arbitrary dimension. No quadratic or linear-span restriction enters the proof.

## Recovering after a failed block

Set \(m=1+\lceil s\rceil,\ D=m^2\varepsilon^2/L\). First take the median of \(2k+1\) values at \(x_0\) and add \(2\eta\) to get \(a\). The solver keeps a stack with current point \(x\) at depth \(j\). A check uses \(2m+1\) values there. For \(\eta<\Delta\) pass if their median is at most \(a-jD\). For \(\eta\ge\Delta\) pass exactly at the root. Pop on rejection, staying at the root if already there. On a pass, save the current point and attempt \(512m^2\) moves. The new endpoint becomes the next depth.

A reply of norm at most \(3\varepsilon/4\) adds a vote at the current point. Return after \(k+1\) net votes. A larger vector cancels a pending vote if possible. Otherwise move by \(\varepsilon/(8L)\) along its negative unit direction. A vote never consumes a move. Every canceled pair contains a fault because the clean decision repeats. If the clean vector is large every positive vote there costs a fault, so a returned point has true gradient norm at most \(7\varepsilon/8\).

The [block estimate](../Proofs/PrecisionBlocks.lean) handles an arbitrarily large incoming gradient, including after a false pass. Write \(F=Lf/\varepsilon^2\) and \(G=\|\nabla f\|/\varepsilon\). A clean move decreases \(F\) by at least \(1/64+G/32\). A faulty one can increase it by \(G/8+1/128\). The gradient scale changes by at most \(1/8\) per move. In each window of \(16m\) moves let \(A=\max(0,G_{\rm start}-2m)\). Throughout the window \(A\le G\le A+4m\). With \(b\le m\) faults the change is at most
\[
 -16m(1/64+A/32)+b(m+5A/32)\le -16m/64+bm .
\]
Summing over \(32m\) windows with at most \(m\) faults in total gives a decrease of at least \(7D\) in objective units. This local control keeps the fault penalty independent of a potentially much larger global gradient scale.

For \(\eta<\Delta\), a depth is safe when \(f(x)+\eta\le a-jD\). With at most \(m\) faults in the check and moves, a rejected nonroot is unsafe, and a pass starts from \(f(x)\le a-jD+\eta\). Since \(D\ge\eta\), the child is safe. For \(\eta\ge\Delta\), a completed root block with at most \(m\) faults would decrease by more than the entire gap. Each nonroot is then treated as unsafe. The [stack accounting](../Proofs/PrecisionLedger.lean) assigns \(+515m^2\) to safe nonroot depths and \(-515m^2\) to unsafe ones. An ordinary completed check and block, or a rollback, earns enough to pay for itself. A failure to do so requires more than \(m\) faults and costs at most twice that credit including lost progress. An absolute depth threshold prevents value errors from accumulating across blocks. The [time bound](../Proofs/PrecisionBudget.lean) and [execution proof](../Proofs/PrecisionExecution.lean) include incomplete blocks, all checks, the initial anchor, voting and all actual calls.

## Comparison

The [earlier precise-value result](CorruptedFirstOrderDescent.md) uses a one-step stack, a repeatable approximate gradient and \(\eta=\varepsilon^2/(128L)\), giving \(O(T+k)\). Its per-step acceptance margin fails for coarser values. Substituting a tolerance of order \(\sqrt{L\eta}\) would generally return a point above the requested gradient tolerance. Replication of \(2k+1\) replies per step recovers the clean vector by majority, costing \(O((k+1)T)\) and leaving the scalar bias intact. Using a single global block with \(\Theta(\sqrt T)\) fault tolerance gives the gradient-only endpoint. The intermediate dependence requires local blocks, recovery and a converse that depends on precision.

[Scheinberg and Xie, v1, Theorem 2 and Assumption 3](https://arxiv.org/pdf/2511.19411v1) analyze a hitting time under probabilistic accuracy and value-error controls. Their decrease estimate charges accepted errors. A certain unbounded replacement can violate those hypotheses. [RANGE, v2, Theorem 2](https://arxiv.org/pdf/2106.14956v2) treats a distributed Markov fault model and bounds an expected average of gradient norms. [Zhang and Cutkosky, ICML 2025](https://proceedings.mlr.press/v267/zhang25o.html) study regret with corrupted convex feedback. None of these guarantees directly yields this precision law for a returned point with a hard temporal budget. The [companion note](ValuePrecisionLowerBound.md) details the clean complexity and search baselines. The substantive claim is the sharp interpolation over all precisions, including the gradient-only separation, under the same unrestricted optimization model.

## Why the separation matters

With reliable gradients, adding exact loss values leaves the worst-case high-dimensional complexity at order \(T\). Transient faults change the value of that information by as much as a factor of order \(\sqrt T\), even though most calls can still be reliable. For example, at \(k=T^{3/4}\) the optimal gradient-only cost is order \(T^{5/4}\), while loss errors as large as \(\Delta/\sqrt T\) still permit order \(T\). Those errors are \(\sqrt T\) times the scale of an ordinary descent step. This is the case for oral consideration. It gives a quantitative answer to a question raised by increasingly expensive repeated evaluations and silent hardware errors. How much precision should a separate loss report retain to make reliable optimization possible at the clean rate?

The key difficulty is that a single false direction can cost arbitrarily much at an intermediate point. Using a longer block to overcome loss error but paying for a whole block per fault would charge order \(m^2\) instead of \(m\) per fault. The window inequality makes each such failure require order \(m\) corruptions even far from the starting point. The matching construction shows why the resulting square root of the precision scale is unavoidable.
