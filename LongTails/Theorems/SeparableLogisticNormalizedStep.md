# Normalized-step GD reaches any logistic loss within $\lfloor\kappa\rfloor+1$ gradient calls

**Setup.** Signed examples $z_1,\ldots,z_n\in\mathbb R^d$, objective $F(w)=\frac1n\sum_i\log(1+e^{-\langle w,z_i\rangle})$, exact radius $R=\max_i\|z_i\|$ and exact margin $\gamma=\max_{\|u\|=1}\min_i\langle u,z_i\rangle>0$, $\kappa=(R/\gamma)^2$, $0<\varepsilon<\log2$. GD starts at $w_0=0$ and uses $w_{t+1}=w_t-\eta_t\nabla F(w_t)$. Here $\eta_t$ is any real function of $(n,d,R,\gamma,\varepsilon)$ and of the gradients and losses seen so far. Each call returns $(\nabla F(w),F(w))$ at the current iterate. The method stops at the first query with $F\le\varepsilon$ and outputs the current iterate. Success means $F(\text{output})\le\varepsilon$. [Theorem](SeparableLogisticNormalizedStep.lean) · [Setup](../Setups/SeparableLogisticStepPolicy.lean) · [Algorithm](../Algorithms/SeparableLogisticNormalizedStep.lean) · [Proof](../Proofs/SeparableLogisticNormalizedStep.lean)

**Policy and result.** Let $L=\log(2n/\varepsilon)$ and $\eta_t=\dfrac{2\kappa L/\gamma}{\|\nabla F(w_t)\|}$. Then $\lfloor\kappa\rfloor+1$ calls suffice for every $n,d,\varepsilon$. The count does not depend on $n$, $d$ or $\varepsilon$; the step does, through $L$.

**Proof sketch.** Let $q_i=\sigma(-\langle w,z_i\rangle)$ and $Q=\frac1n\sum_iq_i$, so that $-\nabla F=\frac1n\sum_iq_iz_i$.

1. $\langle-\nabla F,u\rangle\ge\gamma Q$ and $\|\nabla F\|\le RQ$. Write $u$ for the max-margin direction.
2. $\langle w,-\nabla F\rangle\le Q\log(1/Q)$. Indeed $q\,m\le-q\log q$ for $q=\sigma(-m)$, and $x\mapsto-x\log x$ is concave (Jensen).
3. If $F(w)>\varepsilon$ then $Q\ge\varepsilon/(2n)$, hence $\log(1/Q)\le L$.
4. With $v_t=-\nabla F(w_t)/\|\nabla F(w_t)\|$ we get $\langle w_T,u\rangle\ge T\eta\gamma/R$ and $\|w_T\|^2\le T(\eta^2+2\eta L R/\gamma)$, as long as no query succeeded.
5. Steps 1–4 and Cauchy–Schwarz give $T\le\kappa(1+2L/(\gamma\eta))$, which is $\le\kappa+1$ for $\eta=2\kappa L/\gamma$. Using $\gamma'<\gamma$ and taking the limit handles the exact margin.

**Relation to prior work.**
- Zhang, Wu, Lin and Bartlett ([arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105), Thm 2.1) claim an $\varepsilon$-free $O(\kappa)$ bound for an adaptive step on the logistic loss. Their Lemma A.3 restates [Ji–Telgarsky, Lemma 5.2](https://arxiv.org/abs/1906.04540) with a mean instead of a sum. The mean version of $\log(e^{F}-1)$ is not convex: for $z_i=e_i\in\mathbb R^3$ midpoint convexity fails at $w=(8.569,6.982,-0.841)$, $v=(-0.006,-0.437,1.413)$. The argument above avoids this lemma.
- It is a perceptron-style analysis close to Tyurin (AAAI 2025, Thm 6.1) and to Novikoff's bound. Its new element is the loss-level control in steps 2–3, which makes the count independent of $\varepsilon$.
- Musat and Boumal ([arXiv 2610.26748v1](https://arxiv.org/abs/2610.26748), Section 5) use a constant step that depends on the dataset through the minimum score gap $\delta$ of the batch perceptron trajectory. Their count is about $4n\kappa+1$. The policy here uses only $(n,R,\gamma,\varepsilon)$ and the oracle replies, and needs $\lfloor\kappa\rfloor+1$ calls.
- Normalized GD and exponential-loss analyses (Nacson et al. 2019; Ji–Telgarsky 2021) give fast margin or loss rates under different step rules. To our knowledge the explicit $\lfloor\kappa\rfloor+1$ call bound for reaching loss $\varepsilon$ is not stated there.

**Limitations.**
- The policy uses $\gamma$ and $R$. The scope allows this: steps may depend on $(n,d,R,\gamma,\varepsilon)$.
- At polynomial $n$, the two-sided matrix–vector complexity of finding a separator is $\tilde\Theta(\kappa^{1/3})$ (Kornowski–Shamir, COLT 2025; Karmarkar–O'Carroll–Sidford 2026). Whether any GD step policy beats $\kappa$ there is open.
- Paired lower bound: [SeparableLogisticStepPolicyLowerBound](SeparableLogisticStepPolicyLowerBound.md). It is $\Omega(\min(d,\kappa,(\kappa\log^2M)^{1/3}))$ with $M=\min(n,\lfloor1/(4\varepsilon)\rfloor)$, so the two bounds agree up to logarithms only when $d$ and $\log M$ are at least $\kappa/\mathrm{polylog}\,\kappa$.
