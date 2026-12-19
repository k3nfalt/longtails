# When local steps beat every simultaneous minibatch

Suppose that a worker can evaluate a fresh example at two points before discarding it. How many synchronizations can this save? Consider $m=K=N$, with $m$ workers, $K$ local sample draws per worker per round, and $L=V=D=1$. With noise at the optimum of RMS size at most $N^{-3/2}$, the [theorem](LocalAcceleration.lean) reaches expected excess $N^{-3}$ in $O(N)$ rounds. Even allowing the same order of total gradient evaluations, **every method using only simultaneous queries within each round needs $\Omega(N^{3/2})$ rounds** in sufficiently high dimension. The upper bound holds for general smooth convex objectives. The separation uses a published quadratic lower bound for parallel queries.

The additional structure is a bound on the variance of *differences* on a common sample. The method pools data at a shared point, then runs an accelerated local trajectory. It can retain the statistical benefit of all workers while using just one worker for that trajectory.

## Problem and oracle

In the [setup](../Setups/IntermittentPairedGradients.lean), $f$ is convex and differentiable with $L$-Lipschitz gradient, $L>0$. Some minimizer $r$ satisfies $\|x_0-r\|\le D$, with $D>0$. The space can be any finite-dimensional Euclidean space or a separable real Hilbert space with its Borel structure. There is one population, shared by all workers. For a jointly measurable oracle $G$ with finite second moments at each point, write $e(x,\xi)=G(x,\xi)-\nabla f(x)$ and $B_f(z,x)=f(z)-f(x)-\langle\nabla f(x),z-x\rangle$. For all $z,x$ assume
$$
\mathbb E e(x,\xi)=0,\qquad
\mathbb E\|e(r,\xi)\|^2\le\sigma^2,\qquad
\mathbb E\|e(x,\xi)-e(z,\xi)\|^2\le 2V B_f(z,x).
$$
Here $V,\sigma\ge0$. [Qian, Qu and Richtárik, Assumption 3.3](https://arxiv.org/pdf/1906.01481v1) use this centered inequality for finite-sum sampling. We use its population form. The solution noise condition appears in [Woodworth and Srebro, Theorem 5](https://arxiv.org/pdf/2106.02720v2). The constants, accuracy and starting point are public. The minimizer, gradients and sample law are private.

* For convex $H$-smooth sample losses with integrable gradients and square-integrable gradient at $r$, one can take $V=H$. Apply the smooth upper model to the sample loss minus its tangent at $x$, stepping from $z$ by minus the gradient difference divided by $H$. Nonnegativity of this remainder gives the inequality after averaging and centering. Variance may grow unboundedly away from $r$.
* For a concrete family, use losses $\phi_y(\langle a,x\rangle)+\mu\|x\|^2/2$ with $\mu>0$, convex $\phi_y$ and $0\le\phi_y''\le1$. Logistic regression with binary labels and correlated, unbounded features of finite fourth moment is an example. One can take $L=\mu+\mathbb E\|a\|^2$ and $V=\mathbb E\|a\|^4/\mu$. The deterministic ridge cancels from the centered difference, the remaining uncentered difference has norm at most $\|a\|^2\|x-z\|$, and $2B_f(z,x)\ge\mu\|x-z\|^2$. For logistic loss $\sigma^2=\mathbb E\|a\|^2$ suffices by centering. Nonorthogonal feature directions couple coordinates, and the Hessian changes with the point. For a nonlinear interpolating example with bounded features, drop the ridge and use $\log\cosh(\langle a,x\rangle-y)$ with $y=\langle a,r\rangle$. Then $\sigma=0$ and $V=L=\sup\|a\|^2$ suffices. Neither strong convexity nor interpolation is required.

One call of the round oracle either averages $mK$ fresh gradients at a common point or runs an independent local program on each worker for at most $K$ pairs. A program chooses both points before seeing that sample and branches only on its own replies. It returns two vectors. Samples are IID within and across rounds under abstract probability laws. There is no access to stored sample indices. A paired query costs two gradient evaluations. This is an intermittent communication oracle count with unrestricted local arithmetic. It makes no elapsed-time or finite-bit claim.

## Guarantee and algorithm

For $K,m\ge1$ and $\varepsilon>0$, set
$$
R=\left\lceil32\sqrt{\frac{(L/K+V)D^2+\sqrt K\,\sigma D}{K\varepsilon}}
       +\frac{2048(V+\sigma^2/\varepsilon)D^2}{mK\varepsilon}\right\rceil .
$$
After **$2R$ oracle rounds**, the output $z_R$ is measurable, the excess is integrable and $\mathbb E[f(z_R)-f(r)]\le\varepsilon$. The implementation spends $mKR$ single gradients and $KR$ fresh pairs, hence $(m+2)KR$ gradient evaluations. This includes the unused initial batch and the second reply of every first-epoch pair. The [execution proof](../Proofs/LocalAccelerationExecution.lean) identifies the output of `OracleTemplate.execute` under the product of algorithm and oracle laws.

The following describes the [updates](../Algorithms/LocalAcceleration.lean). Put $q=2D^2/(R^2\varepsilon)$ and $z=v=x_0$ initially. Epoch $t=0,\ldots,R-1$ first queries the pooled estimate $a$ at $z$. In the next round a single worker initializes $(w,u,p)=(z,v,v)$ and runs $K$ steps. At step $i=0,\dots,K-1$ let
$$
h=t+4,\quad s=i^2/K^2,\quad \ell=(2i+1)/K^2,\quad A=4qh,\quad
M(d)=\frac{h s w+\ell(tz+4d)}{h(s+\ell)}.
$$
Query the pair at $x=M(u)$ and $z$. Take $g=G(x,\xi)$ in epoch zero and $g=G(x,\xi)-G(z,\xi)+a$ thereafter. Update
$$
u^+=\frac{u+\ell v-\ell A g}{1+\ell},\qquad
w^+=M(u^+),\qquad p^+=\frac{sp+\ell u^+}{s+\ell}.
$$
The epoch returns $(z^+,v^+)=(w,(u+p)/2)$ using the final local state. The reported point is the last $z$.

## Why acceleration survives the noisy batch

Write $b=a-\nabla f(z)$ after initialization and $b=0$ in epoch zero. Conditional on the batch, *every* inner search direction has the same bias $b$. Even though the batch is unbiased, a later $u$ depends on it. Treating the batch error as fresh at each step would lose that dependence.

The [energy inequality](../Proofs/LocalAccelerationEnergy.lean) and [local step proof](../Proofs/LocalAccelerationStep.lean) use
$$
2qh^2s\,[f(w)-f(r)] + \|u-r\|^2+s\|p-r\|^2.
$$
The pull toward $v$ generates $\ell\|u^+-v\|^2$ of slack, paying for the interaction with $b$ at cost $\ell A^2\|b\|^2$. The remaining linear term involves only $v-r$, fixed before the batch. The weighted mean $p$ keeps the final momentum energy when the pull terms telescope. Since $\sum_i\ell=1$, the quadratic cost of reusing the batch over the entire trajectory is $A^2\|b\|^2$.

The fresh centered error instead costs twice its second moment times $(\ell A)^2$. The mixing rule contributes $2\ell qth B_f(z,x)$ to pay for it. In epoch zero the comparison to $r$ supplies $2\ell A B_f(r,x)$, leaving an additional cost for solution noise. The two orientations of the assumed inequality matter. The batch uses $B_f(z,r)=f(z)-f(r)$, whereas initialization uses $B_f(r,x)$. [Moment bounds](../Proofs/LocalAccelerationMoments.lean) and [weight inequalities](../Proofs/LocalAccelerationWeights.lean) separate the conditions $128Lq\le K^2$ and $320Vq\le K$.

Finally, $256qRV\le mK$ allows the gap-dependent batch variance to fit in the difference between $(t+3)^2$ and $t(t+4)$. Integrating over both stages and telescoping gives
$$
q(R+3)^2\,\mathbb E[f(z_R)-f(r)]\le
D^2+\frac{256q^2 R^3\sigma^2}{mK}+\frac{1024 q^2\sigma^2}{K}.
$$
The [sampling](../Proofs/LocalAccelerationSampling.lean), [epoch](../Proofs/LocalAccelerationEpoch.lean), [round](../Proofs/LocalAccelerationRounds.lean) and [budget](../Proofs/LocalAccelerationBudget.lean) proofs account for these terms including the zero-noise limit.

## Comparison and limitations

For any integer $N\ge1$, tuning the algorithm to a target on the following scale gives an $O(N)$-round budget.
$$
\frac{LD^2}{K^2N^2}+\frac{VD^2}{KN^2}+\frac{VD^2}{mKN}
+\frac{\sigma D}{\sqrt{mKN}}+\frac{\sigma D}{\sqrt K\,N^2}.
$$
The last term is controlled by the preceding one when $m\le N^3$. It can dominate beyond that range. Returning $x_0$ separately suffices above $LD^2/2$. For $V\gg KL$, minibatching can have a better optimization term.

**Simultaneous queries.** [Novoselov et al., Lemma A.9](https://arxiv.org/pdf/2610.38354v1) gives $LD^2/(288s^2)$ for $s$ adaptive batches of width $b$ even with exact values and gradients in dimension at most $768bs^2$ for the hard distribution. Take $b=2mK$ for a round with no local adaptivity. The paired oracle can be simulated within this width on deterministic instances, which satisfy our assumptions for every $V,\sigma$. This gives the opening separation for ordinary measurable randomized protocols. The same lower bound holds with fixed positive solution noise. Add an independent centered random sign times $\sigma$ times a fixed unit vector to each sample gradient, sharing the sign within a pair. The noise cancels from differences, and an exact batched oracle can simulate these replies with private coins. A lower bound for the simulating algorithm therefore applies to the noisy one. For $L=V=D=\sigma=1$ and $m=K=N^2$, our sufficient error is $O(N^{-5/2})$ against $\Omega(N^{-2})$ in $O(N)$ simultaneous batches. These are high-dimensional worst-case comparisons. The formal export proves the upper bound.

**Single-worker and pooled baselines.** On convex $H$-smooth samples, [Woodworth and Srebro, Theorem 5](https://arxiv.org/pdf/2106.02720v2) gives $O(HD^2/T^2+HD^2/(bT)+\sigma D/\sqrt{bT})$. Take $(T,b)=(KN,1)$ or $(N,mK)$. The former loses parallel variance reduction and the latter loses local depth. In the opening regime both give order $N^{-2}$. [Novoselov et al., Theorem 5.3](https://arxiv.org/pdf/2610.12641v1) give both alternatives in a composite model with fresh single gradients. Setting the exact monotone part to zero makes their gap the objective excess. The stronger paired access here is essential to our argument.

**Local variance reduction.** [Dahan et al., Local MixVR v2, equations (2)–(4), Theorem 2.2 and Section 4](https://arxiv.org/pdf/2606.01128v2) use paired queries on smooth convex samples with uniformly bounded noise $\sigma_u$ and Lipschitz noise scale $\sigma_L$. Their bound has terms $LD^2/(KN)$ and $(\sigma_u+\sigma_LD)(1/(\sqrt K N)+1/\sqrt{mKN})$. With fixed positive scales and $m=K=N^2$ it gives order $N^{-2}$. Our result applies with $V=L$ and $\sigma=\sigma_u$ and gives $O(N^{-5/2})$. The gain combines acceleration with the use of solution noise. Algorithm 3 of that preprint uses $mK$ paired draws across all workers per nominal round, with parameter and estimator all-reduces at lines 10 and 14. We compare one such round to one two-stage epoch, which uses $(m+1)K$ independent samples and also synchronizes twice. We do not establish this rate for vanilla Local SGD.

**Interpolation and sample access.** [Novoselov et al., Theorems 4.3 and 5.1](https://arxiv.org/pdf/2610.38354v1) leave a gap for one gradient per fresh sample. Their general convex upper bound with reuse solves regularized empirical subproblems using indexed gradients, paying a logarithmic overhead. Here two predetermined points per fresh sample suffice, without that logarithm. For $0<V\le KL$ their infinite-pool lower bound applies with sample smoothness $V$ and population smoothness $\min(L,V)$, since arbitrary reuse can simulate our oracle with $2K$ evaluations per local round. Below saturation it yields the $VD^2/(KN^2)$ term up to $\log^2(em)$ and Lemma A.4 gives the statistical $VD^2/(mKN)$ term. Lemma A.9 with depth $KN$ and width $2m$ supplies the deterministic term.

For the additive noise term let $n=mKN$, $p_0=1/(2n)$, $\lambda=\min(L,\sigma\sqrt{p_0}/D)$ and use the one-dimensional oracle $G(x,\xi)=\lambda x-\theta\lambda D\xi/p_0$ for a hidden uniform sign $\theta$ and fresh Bernoulli draws of mean $p_0$. Its mean is the gradient of $\lambda(x-\theta D)^2/2$, it has $V=0$ and variance at most $\sigma^2$. With probability at least $1/2$ all draws are zero. On that event the output is independent of the sign, costing at least $\lambda D^2/2$ on average. Thus, for $m\le N^3$ and $V\le KL$, these comparisons account for all leading terms up to logarithms in sufficiently high dimension, for the class allowing these sample laws. The fresh single-gradient question remains open here.

**Why standard reductions fall short.** [Woodworth et al., Sections 5.2–5.3](https://arxiv.org/pdf/2102.01583v2) distinguish the general unbiased oracle from sample-gradient and reuse models. Their distributed SVRG comparison uses repeated access. [VRADA, Algorithm 1 and Lemmas 2–5](https://arxiv.org/pdf/2006.10281v4) refreshes an exact finite-sum gradient and uses a fixed inner mixing weight. [L-Katyusha, Theorem 3.2](https://arxiv.org/pdf/1906.01481v1) separates smoothness and variance in a strongly convex finite sum with exact refreshes. A fresh batch of size $mK$ introduces the shared error above. Making an independent batch at every inner query would require $K$ synchronizations and $mK^2$ samples per epoch. [Kulunchakov and Mairal, Algorithm 2 and Theorem 4](https://arxiv.org/pdf/1905.02374v1) analyze noisy finite-sum components with a uniform perturbation term. These analyses do not supply the two-round bound with only solution noise and no reusable indices. The new part is the joint control of accelerated local progress, shared batch bias and fresh paired noise in this oracle model.
