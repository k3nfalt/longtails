This result is a lower bound for finding stationary points of nonconvex functions whose gradient is Hölder continuous, \(\|\nabla f(x)-\nabla f(y)\|\le H\|x-y\|^{\nu}\) with \(0<\nu\le1\). Write

\[
X=\frac{\Delta\,H^{1/\nu}}{\varepsilon^{(1+\nu)/\nu}},\qquad P=1+\log(1+X).
\]

The [main theorem](HolderSmoothNonconvexLowerBound.lean) proves that every randomized first-order method needs more than

\[
\left\lfloor \frac{X}{2^{72/\nu}\,P^{\,2(1+\nu)/\nu}}\right\rfloor
\]

exact value-and-gradient queries to reach \(\mathbb E\|\nabla f(\hat x)\|\le\varepsilon\), in dimension polynomial in this number. The companion [upper bound](HolderSmoothNonconvexUpperBound.md) shows that gradient descent with a fixed step uses at most \(\lfloor 2^{1+1/\nu}X\rfloor+1\) queries on the same class. For every fixed \(\nu\in(0,1]\) the two bounds differ by the factor \(2^{1+73/\nu}P^{2(1+\nu)/\nu}\), so the complexity of the class in high dimension is

\[
\widetilde\Theta_\nu\!\left(\frac{\Delta\,H^{1/\nu}}{\varepsilon^{(1+\nu)/\nu}}\right),
\]

where the tilde hides the factor \(\log^{2(1+\nu)/\nu}(1+X)\) and the constant depends on \(\nu\) as \(c^{1/\nu}\). In words: in high dimension no randomized first-order method improves the exponent \((1+\nu)/\nu\) of gradient descent, for any Hölder exponent. The upper bound is classical. The lower bound is new for \(\nu<1\); at \(\nu=1\) it is weaker by \(\log^{4}\) than the bound of Carmon, Duchi, Hinder and Sidford.

## Setup

The base setup is [HolderSmoothNonconvex](../Setups/HolderSmoothNonconvex.lean). The parameters are the dimension \(d\), the Hölder constant \(H\), the exponent \(\nu\), the gap \(\Delta\), the accuracy \(\varepsilon\) and the starting point \(x^0\). An instance is a function \(f:\mathbb R^d\to\mathbb R\) such that

- \(f\) has a gradient at every point;
- \(\|\nabla f(x)-\nabla f(y)\|\le H\|x-y\|^{\nu}\) for all \(x,y\) (Euclidean norm);
- \(f(x^0)-f(x)\le\Delta\) for all \(x\);
- the oracle answers a query \(x\) with the exact pair \((f(x),\nabla f(x))\).

Validity requires \(H>0\), \(0<\nu\le1\), \(\Delta\ge0\), \(\varepsilon>0\). Success means \(\mathbb E\|\nabla f(\hat x)\|\le\varepsilon\) for the output \(\hat x\), with the expectation over the algorithm's seed. All parameters are public. There is no restriction on the algorithm (`allowedAlgorithm` is not used): the lower bound holds for every randomized algorithm in the template, with any seed space, any state, and any use of the function values.

This is the standard class of functions with Hölder continuous gradient ("weakly smooth" functions), with no added assumption. It interpolates between Lipschitz-gradient functions (\(\nu=1\)) and the nonsmooth limit \(\nu\to0\). It is the class of Nesterov's universal gradient methods (*Universal gradient methods for convex optimization problems*, Math. Program. 152, 2015), of Yashtini's analysis of gradient descent (Optim. Lett. 10, 2016) and of Cartis, Gould and Toint (Optim. Methods Softw. 32, 2017). Typical members are objectives with terms \(|t|^{1+\nu}\), such as \(\ell_p\) regression \(\tfrac1p\|Ax-b\|_p^p\) and \(p\)-norm penalties with \(p=1+\nu\in(1,2]\): their gradient is \(\nu\)-Hölder and not Lipschitz, so the \(\nu=1\) theory does not apply. A nonconvex family with interacting coordinates is \(f(x)=\sum_j \phi_j(\langle a_j,x\rangle)+\tfrac1p\|Bx\|_p^p\), where each \(\phi_j'\) is bounded and Lipschitz (a bounded Lipschitz gradient is \(\nu\)-Hölder for every \(\nu\), see below) and \(p=1+\nu\); the hard instance below is another one.

**High-dimensional regime.** The lower bound is stated on [HighDimensionalHolderSmoothNonconvex](../Setups/HighDimensionalHolderSmoothNonconvex.lean), which has the same instances, oracle and success criterion and adds two validity conditions, with \(T\) the budget displayed above:

- \(T\ge1\);
- \(d\ge 2^{70}(T+1)^{8}\).

Both are required by this construction; the note does not claim that they are necessary. The regime is nonempty: `valid_nonempty` in [HolderLowerBound](../Proofs/HolderLowerBound.lean) checks \(\nu=H=\varepsilon=1\), \(\Delta=2^{100}\), \(d=2^{70}(2^{101})^{8}=2^{878}\). For \(\nu<1\) the regime is reached by increasing \(\Delta H^{1/\nu}\) or decreasing \(\varepsilon\), because \(X/P^{2(1+\nu)/\nu}\to\infty\) as \(X\to\infty\).

## Statement

The public budget is

\[
T=\left\lfloor \frac{X}{2^{72/\nu}\,\big(1+\log(1+X)\big)^{2(1+\nu)/\nu}}\right\rfloor,\qquad X=\frac{\Delta H^{1/\nu}}{\varepsilon^{(1+\nu)/\nu}} .
\]

For every valid parameter choice, every algorithm and every budget \(b\le T\), including \(0\), there is an admissible \(f\) with its exact oracle such that the output of the actual `execute` run does not satisfy \(\mathbb E\|\nabla f(\hat x)\|\le\varepsilon\). The instance depends on the algorithm and on \(b\), but not on the realized seed. The proof shows more: on the chosen instance \(\|\nabla f(\hat x)\|\ge4\varepsilon\) with probability greater than \(1/4\).

The logarithm cannot be removed from the formula without a different proof: the budget is what the construction below delivers, and its power \(2(1+\nu)/\nu\) is the price of a gradient range \([\,c/\log^{3/2},\,C\sqrt{\log}\,]\) and a curvature bound \(C\log\) in the unscaled instance.

## Why the known instances do not give this

A function with \(\|\nabla h\|\le G\) everywhere and an \(L\)-Lipschitz gradient is Hölder for every \(\nu\): \(\|\nabla h(x)-\nabla h(y)\|\le\min(2G,L\|x-y\|)\le(2G)^{1-\nu}L^{\nu}\|x-y\|^{\nu}\). So a Hölder lower bound follows from a zero-chain \(h\) on \(\mathbb R^{T}\) with value range \(O(T)\), gradient norm at least \(g\) at every point whose last coordinate is undiscovered, and good constants \(G\) and \(L\). Rescaling \(f(x)=a\,h(x/\lambda)\) with \(a/\lambda\approx\varepsilon/g\), \(aT\approx\Delta\) and \(a(2G)^{1-\nu}L^{\nu}/\lambda^{1+\nu}=H\) gives

\[
T\approx X\cdot\frac{g^{(1+\nu)/\nu}}{(2G)^{(1-\nu)/\nu}L}.
\]

The chain of Carmon, Duchi, Hinder, Sidford ([Lower bounds for finding stationary points I](https://arxiv.org/abs/1710.11606), Lemmas 2–3) has \(g=1\), \(L=O(1)\) and value range \(O(T)\), but its gradient is of size \(\sqrt T\) at points where all coordinates are half way: \(G\asymp\sqrt T\). Solving the displayed relation with \(G=\sqrt T\) gives \(T\approx X^{2\nu/(1+\nu)}\), that is \(\Delta^{2\nu/(1+\nu)}H^{2/(1+\nu)}\varepsilon^{-2}\). This is the bound that the standard reduction yields and, to our knowledge, the best high-dimensional lower bound for \(\nu<1\) before this result. It has exponent \(2\) in \(1/\varepsilon\) for every \(\nu\), while gradient descent has exponent \((1+\nu)/\nu>2\). The gap is polynomial.

The obstruction is geometric and not visible in one-dimensional or quadratic examples. A valley along which \(f\) decreases at slope \(\varepsilon\) and whose gradient is \((H,\nu)\)-Hölder can turn by a fixed angle only after a length \(\lambda=(\varepsilon/H)^{1/\nu}\) in each new direction, and the gradient must stay of size \(\varepsilon\) at all points of the space that have not seen the last direction, not only on the valley. In Carmon's chain a point that has moved half way in \(m\) coordinates sees \(m\) slopes at once, with total norm \(\sqrt m\). A bounded gradient forces old coordinates to stop contributing, and then nothing prevents an adversary from "refunding" them. The instance below resolves this conflict with polylogarithmic losses.

## The hard instance

All constants are exact rationals in the Lean files [AgingChainProfiles](../Proofs/AgingChainProfiles.lean), [AgingChainModes](../Proofs/AgingChainModes.lean), [AgingChainPenalty](../Proofs/AgingChainPenalty.lean) and [AgingChainHard](../Proofs/AgingChainHard.lean). On \(N\) coordinates \(u_0,\dots,u_{N-1}\) define

- the deficiency \(D(v)=\big((1-v)_+\big)^{3}\), a convex nonincreasing \(C^{2}\) function that vanishes for \(v\ge1\);
- the clamp \(\chi\), a nondecreasing \(C^{2}\) function with \(\chi(y)=y\) for \(y\ge-1/64\) and \(\chi\ge-3/128\);
- the aging scales \(s_m=\sqrt{(63+m)/64}\), \(m\ge1\);
- for each mode \(k=0,\dots,N\) the cost \(c_k(u)=\sum_{i<k}D\big(\chi(u_i)/s_{k-i}\big)\);
- the mode gates \(q_0=q_1=1\) and, for \(k\ge2\), \(q_k(u)=\psi(4u_{k-2})\) with a \(C^{2}\) step \(\psi\), so that \(q_k=0\) when \(u_{k-2}\le1/8\) and \(q_k=1\) when \(u_{k-2}\ge1/4\);
- the penalty \(\mathrm{pen}(u)=\sqrt{128^{-2}+\sum_i\big((-1/128-u_i)_+\big)^{2}}-1/128\).

The function is a gated soft-min over modes plus the penalty:

\[
h(u)=-8\log\sum_{k=0}^{N}q_k(u)\,\exp\!\Big(\frac k8-c_k(u)\Big)+\mathrm{pen}(u).
\]

Mode \(k\) is the function \(F_k=-k+8c_k\): "the first \(k\) coordinates have been switched on". Coordinate \(i\) has age \(k-i\) in mode \(k\), and it is fully paid in that mode when \(u_i\ge s_{k-i}\). Each piece answers one failure of simpler designs.

1. **Mode gates.** If \(|u_j|\le1/128\) for all \(j\ge K\), every mode \(k\ge K+2\) has weight exactly zero, and the modes \(k\le K+1\) involve only \(u_0,\dots,u_K\). So the value and the gradient of \(h\) depend only on \(u_0,\dots,u_{K}\), and the gradient components with index above \(K\) vanish (lemmas `fC_trunc`, `fgrad_trunc`, `fgrad_zero_beyond` in [AgingChainField](../Proofs/AgingChainField.lean)). This is an exact robust zero-chain with threshold \(1/128\): one query reveals at most one new coordinate. Gating the mode, not the coordinate inside a sum as in Carmon's \(\Psi(u_{i-1})\Phi(u_i)\), keeps every unpaid coordinate sensitive; coordinate gating admits tied configurations whose gradient decays polynomially in \(N\).
2. **Aging \(s_m\asymp\sqrt m\).** The gradient of \(c_k\) has squared norm at most \(\sum_m O(1/s_m^{2})=O(\log N)\). An old coordinate must keep growing like \(\sqrt{\text{age}}\) to stay paid, which costs \(\sum_m(s_{m+1}-s_m)^{2}=O(\log N)\) of movement per step, so a legitimate trajectory exists; without aging the gradient is \(\sqrt N\).
3. **Soft-min.** It selects the progress index. Its Hessian is bounded below by \(-\tfrac18\) times the Gibbs covariance of the mode gradients, which is \(O(\log N)\) because the mode gradients are.
4. **One sign.** Every \(F_k\) is nonincreasing in every coordinate, the gates are nondecreasing and the penalty is nonincreasing. All partial derivatives of \(h\) are nonpositive, so contributions of different modes never cancel.
5. **Clamp.** Without \(\chi\), a negative coordinate makes \(D\) large in the modes that contain it, and the weights of gated-out modes are then unbounded relative to the partition function, so the gate terms of the gradient and the Hessian are not controlled. With the clamp the total weight of gated-out modes is at most \(7\) times the partition function (`gate_invariant`, `lowSum_le_Zs` in [AgingChainModes](../Proofs/AgingChainModes.lean)), which bounds the gate terms in the gradient and the Hessian.
6. **Penalty.** It supplies gradient \(\ge1/\sqrt2\) as soon as some coordinate is below \(-1/64\), where the clamp is active.

Proved properties of \(h\) on \(N\) coordinates, with \(S_N=\sum_{m\le N}1/s_m^{2}\le64(1+\log N)\) and \(\Gamma=\tfrac{16}{5}\sqrt{S_N}\):

- (range) \(-9N\le h(u)\le\|u\|\), and \(h(0)\le0\) (`fC_ge`, `fC_le`);
- (bounded gradient) \(\|\nabla h\|\le8(140+\Gamma)+1\) (`fgrad_norm_le`);
- (Lipschitz gradient) constant \(48\big(4449+280\Gamma+\Gamma^{2}+(140+\Gamma)^{2}\big)+256=O(\log N)\) (`fgrad_lipschitz`);
- (large gradient) if \(u_{N-1}<1/4\) then \(\|\nabla h(u)\|^{2}\ge\min\{\tfrac12,\ \min(\tfrac1{256X_0^{2}},\tfrac7{4J^{2}})/S_N\}\) with \(X_0=16\lceil\log(4(N+1))\rceil+128\) and \(J=\lfloor\log_2N\rfloor+1\), which is at least \(1/(2^{29}(1+\log N)^{3})\) (`fgrad_lower`, `gsq_ge`).

The last property is the core of the proof and holds at every point of \(\mathbb R^{N}\), not only near a path.

## Proof of the gradient lower bound

Write \(p_k\propto q_k\exp(k/8-c_k)\) for the Gibbs weights and \(G_i=8\sum_{k>i}p_k\,|\partial_i c_k|\). All terms of \(-\partial_i h\) have one sign, so \(-\partial_ih_{\text{soft}}\ge G_i\), where \(h_{\text{soft}}\) is \(h\) without the penalty (`dsoft_delta_le` in [AgingChainSeq](../Proofs/AgingChainSeq.lean)), and it suffices to bound \(\sum_iG_i^{2}\) from below. If some coordinate is below \(-1/64\) the penalty gives the bound; otherwise the clamp is the identity. The argument has two parts.

*Heavy mode* ([AgingChainHeavy](../Proofs/AgingChainHeavy.lean), lemma `heavy`). If a mode \(k\) has weight \(p_k\ge\pi\), then \(\sum_iG_i^{2}\ge\pi^{2}/S_N\). Walk upward from \(k\). If the newest coordinate of the current mode is not paid at unit scale, its derivative is large. Otherwise the next gate is open and \(p_{k+1}/p_k=\exp(1/8-\text{increment})\); either the weight does not decrease, or the increment of the cost is at least \(1/8\). The increment consists of the newest coordinate's deficiency and of the aging of older coordinates; the lemma `acc` converts an aging increment into gradient mass through the convexity inequality \(D(v')-D(v)\le|D'(v')|\,|v-v'|\) and Cauchy–Schwarz with weights \(1/s_m^{2}\). The walk ends at mode \(N\), whose newest coordinate \(u_{N-1}<1/4\) is unpaid.

*Spread mass* ([AgingChainShell](../Proofs/AgingChainShell.lean), [AgingChainSpread](../Proofs/AgingChainSpread.lean)). Let \(a\) be the first mode with \(p_a\ge1/(4(N+1))\); the modes below \(a\) carry mass less than \(1/4\). For fully open modes (\(q_k=1\)) above \(a\) the cost gap satisfies \(c_k-c_a\ge(k-a)/8-\log(4(N+1))\) (`cost_gap`). Either the block of \(X_0\) modes above \(a\) carries mass \(\ge1/4\), so one mode is heavy with \(\pi\ge1/(4X_0)\) and the first part applies, or some dyadic shell \([a+2^{j}X_0,\,a+2^{j+1}X_0)\) carries mass at least \(1/(2J)\) (`exists_shell`). On such a shell the cost gap is at least half the distance, and it is paid either by coordinates younger than the shell width (case \(\gamma\)), or by aging of older ones, with a nonnegative (case \(\alpha\)) or slightly negative (case \(\beta\)) clamped value. In each case the derivative factors are comparable across the modes of the shell, because a coordinate's age changes by at most a factor \(3\) inside the shell, and `shell_bound` gives \(\sum_iG_i^{2}\ge7P_{\text{shell}}^{2}/S_N\).

The upper bounds on the gradient and the curvature are computed along lines \(t\mapsto u+tv\) ([AgingChainLine](../Proofs/AgingChainLine.lean), [AgingChainUpper](../Proofs/AgingChainUpper.lean)): first and second derivatives of the log-partition function are bounded using the gate invariant, and [AgingChainSmooth](../Proofs/AgingChainSmooth.lean) turns a two-sided second-order bound along every line into a Lipschitz bound for the gradient, without Fréchet Hessians.

## Randomization, embedding and scaling

The reduction to randomized algorithms follows the repository's chain lower bounds ([EllSmoothNonconvexLowerBound](EllSmoothNonconvexLowerBound.md)): the chain is embedded through a uniformly random injection \(\pi\) of its coordinates into \(\{1,\dots,d\}\), and a counting argument shows that, for at least \(7/8\) of the injections, no query of norm at most \(4R\) has a coordinate above \(1/128\) on a not yet revealed direction ([HolderLowerBound](../Proofs/HolderLowerBound.lean), `few_hits`). Queries of large norm are handled by a cut-off and a wall ([AgingChainHard](../Proofs/AgingChainHard.lean), [AgingChainHardLip](../Proofs/AgingChainHardLip.lean)):

\[
h_\pi(w)=\mathrm{cut}(\|w\|^{2})\,h(\mathrm{sel}_\pi w)+16R\,V(\|w\|^{2}/R^{2}),\qquad R=2^{24}N^{3},
\]

with \(\mathrm{cut}=1\) for \(\|w\|\le2R\) and \(0\) for \(\|w\|\ge4R\), and \(V(t)=\sqrt{1+W(t-1)}-1\) for a smooth ramp \(W\). The wall has radial slope at least \(8\) beyond \(2R\) and curvature \(O(1/R)\); because \(h\ge-9N\) and \(\langle\nabla h(u),u\rangle\ge-8(35+N)\), the cross terms are \(O(N/R)\) and \(R\) polynomial in \(N\) suffices. The result: \(\|\nabla h_\pi\|\ge\sqrt{g^2/2}\) with \(g^{2}\ge1/(2^{29}P^{3})\) at every point that does not expose the last coordinate, \(\|\nabla h_\pi\|\le2^{11}\sqrt P\), and \(\nabla h_\pi\) is \(2^{21}P\)-Lipschitz, for any \(P\ge1+\log N\) (`hgrad_lower`, `hgrad_bounds`, [AgingChainConstants](../Proofs/AgingChainConstants.lean)). The dimension requirement \(d\ge2^{21}N^{2}R^{2}+N\) becomes \(2^{70}(T+1)^{8}\).

The instance is \(f(x)=a\,h_\pi((x-x^0)/\lambda)\) with \(a/\lambda=2^{17}\varepsilon P^{3/2}\) and \(\lambda^{\nu}=(a/\lambda)\,2^{33}P^{(1+\nu)/2}/H\) ([HolderLowerScale](../Proofs/HolderLowerScale.lean)). Then unfinished points have \(\|\nabla f\|\ge4\varepsilon\), the Hölder condition holds with constant \(H\) by the interpolation inequality above, and \(f(x^0)-\inf f\le18\,a\,T\le\Delta\) (`gap_final`), which is where \(2^{72/\nu}P^{2(1+\nu)/\nu}\) comes from. Since \(N\le T+1\le1+X\), \(P=1+\log(1+X)\) is admissible. An algorithm with \(b\le T\) queries is run against a chain with \(b+1\) coordinates; for more than a quarter of the seed mass on some fixed \(\pi\) the last coordinate is never exposed, and Markov's inequality contradicts \(\mathbb E\|\nabla f(\hat x)\|\le\varepsilon\).

## Relation to prior work

- **Upper bounds.** \(O(\Delta H^{1/\nu}\varepsilon^{-(1+\nu)/\nu})\) for gradient descent is classical: Yashtini, *On the global convergence rate of the gradient descent method for functions with Hölder continuous gradients* (Optim. Lett. 10, 2016); Cartis, Gould, Toint, *Worst-case evaluation complexity of regularization methods for smooth unconstrained optimization using Hölder continuous gradients* (Optim. Methods Softw. 32, 2017), who also give a one-dimensional example (their Section 4) showing that this order is attained by their regularization methods; Gratton, Jerad, Toint ([arXiv:2104.02564](https://arxiv.org/abs/2104.02564)) extend the upper bound to Banach spaces. The example is for a class of methods, not an oracle lower bound for all algorithms.
- **\(\nu=1\).** Carmon, Duchi, Hinder, Sidford ([arXiv:1710.11606](https://arxiv.org/abs/1710.11606)) prove \(\Omega(L\Delta\varepsilon^{-2})\) for randomized methods without logarithms. Our theorem at \(\nu=1\) is weaker by the factor \(\log^{4}\) and by the constant, and is not a contribution there.
- **\(\nu<1\), high dimension.** We found no lower bound beyond the rescaled chain, \(\Delta^{2\nu/(1+\nu)}H^{2/(1+\nu)}\varepsilon^{-2}\), derived above. The improvement is polynomial for every \(\nu<1\): the ratio of the new bound to the old one is \(X^{(1-\nu)/(1+\nu)}\) up to the logarithmic factor.
- **Neighbouring recent lower bounds.** Zhou and Suzuki ([arXiv:2610.16295](https://arxiv.org/abs/2610.16295)) treat dimension one. Zhou, Sugiyama, Suzuki ([arXiv:2610.02791](https://arxiv.org/abs/2610.02791)), Zhou ([arXiv:2606.05438](https://arxiv.org/abs/2606.05438)) and Zhang, Wu, Zhang, Li, Zheng, Fang and co-authors ([arXiv:2610.00245](https://arxiv.org/abs/2610.00245), [arXiv:2610.17074](https://arxiv.org/abs/2610.17074)) prove high-dimensional first-order bounds under Lipschitz higher-order derivatives; they do not cover \(C^{1,\nu}\) with \(\nu<1\). Li and Pan ([arXiv:2608.03246](https://arxiv.org/abs/2608.03246)) prove a randomized \(\Omega(\rho G^{2}\Delta\varepsilon^{-4})\) bound for weakly convex Lipschitz functions with a Moreau-envelope criterion, and Kornowski ([arXiv:2609.17780](https://arxiv.org/abs/2609.17780)) a lower bound for Goldstein stationarity of Lipschitz functions; those classes and criteria are different and neither result implies ours or follows from it.
- **Convex case.** For convex functions with Hölder gradients, lower bounds by smoothed max-type instances are classical (Nemirovski and Yudin; Guzmán and Nemirovski, [arXiv:1307.5001](https://arxiv.org/abs/1307.5001)), and acceleration improves on gradient descent. Smoothing a maximum of chain functions is therefore an old idea. What is new here is the nonconvex construction with bounded gradient: mode gating, aging scales and the proof that the gradient is large everywhere off the end of the chain.

The literature check consisted of 15 arXiv keyword queries run on 2026-12-05, OpenReview searches for ICLR 2027, NeurIPS 2026 and ICML 2026, and web searches. It found no lower bound for \(\nu<1\) in high dimension beyond the rescaled chain. COLT 2026 was not covered, and a concurrent unposted result cannot be excluded.

## Limitations

- The bounds match up to \(2^{1+73/\nu}\log^{2(1+\nu)/\nu}(1+X)\). The constant is \(c^{1/\nu}\) and the logarithmic power grows as \(\nu\to0\); tightness is claimed for each fixed \(\nu\), not uniformly in \(\nu\). Removing the logarithm is open and would need an instance with gradient range and curvature bounded by absolute constants.
- The dimension must be at least \(2^{70}(T+1)^{8}\). The exponent \(8\) comes from the radius \(R\propto N^{3}\) of the cut-off and is not optimized. The theorem says nothing about fixed dimension; in dimension one the complexity is different.
- The constant \(2^{72/\nu}\) makes the regime \(T\ge1\) start at very large \(X\). The constants were chosen to keep the formal proof short and are not optimized.
- The oracle is exact and the criterion is the expected gradient norm. A lower bound for exact oracles applies to noisy ones, but a matching statement with noise is not addressed.

## Scope

The task asked for nearly tight upper and lower bounds that close a practical setup in the sense of `Template` and `TemplateLowerBound`. The setup is the standard Hölder-gradient class with an exact first-order oracle, with no added structural assumption; it was not in the repository, and no open pull request (checked through #295) treats it. The repository's other Hölder setups are different problems: [HolderNoiseNonconvex](../Setups/HolderNoiseNonconvex.lean) and [MeanSquaredHolderNonconvex](../Setups/MeanSquaredHolderNonconvex.lean) keep an \(L\)-Lipschitz gradient of the objective and put the Hölder condition on the stochastic gradients, and [UniformlyConvexHolder](../Setups/UniformlyConvexHolder.lean) and [HolderMonotone](../Setups/HolderMonotone.lean) are convex or monotone. The upper bound is a `Convergence` result and the lower bound a `NonConvergence` result on the same instances, oracle and criterion; the lower bound additionally restricts the parameters to the high-dimensional regime stated above. Together they determine the complexity up to the stated logarithmic factor for each fixed \(\nu\).

## Files

- Setups: [HolderSmoothNonconvex](../Setups/HolderSmoothNonconvex.lean), [HighDimensionalHolderSmoothNonconvex](../Setups/HighDimensionalHolderSmoothNonconvex.lean).
- Theorem: [HolderSmoothNonconvexLowerBound](HolderSmoothNonconvexLowerBound.lean); companion upper bound [HolderSmoothNonconvexUpperBound](HolderSmoothNonconvexUpperBound.lean).
- Hard instance and its analysis: `LongTails/Proofs/AgingChain*.lean` (profiles, modes, line derivatives, upper bounds, heavy mode, shells, spread, penalty, field, wall, embedding, constants, simulation).
- Scaling and the final argument: [HolderLowerScale](../Proofs/HolderLowerScale.lean), [HolderLowerBound](../Proofs/HolderLowerBound.lean).
