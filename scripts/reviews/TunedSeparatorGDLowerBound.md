# Novelty review: TunedSeparatorGDLowerBound

For every $d\ge3$, $n\ge128$ and $R\ge8\gamma>0$, there is one dataset with $n$ rows, radius exactly $R$ and margin exactly $\gamma$ on which full-batch logistic GD from $0$ fails to reach a strict separator within $\lfloor nR^2/(2^{21}\gamma^2)\rfloor$ calls, for **every** constant step $\eta>0$ and every smaller budget. The algorithm freezes at its first separator. See [theorem](../../LongTails/Theorems/TunedSeparatorGDLowerBound.lean), [setup](../../LongTails/Setups/TunedSeparatorGD.lean) (`gd`, `allowedAlgorithm`) and [witness](../../LongTails/Proofs/TunedSeparatorWitness.lean) (`hard_instance`).

**Necessary complexity.** Here $n$ is the sample count, $R$ is the maximum row norm, $\gamma$ is the maximum unit margin and $\eta$ is the step. Each call returns the exact full gradient and a separation bit.
$$T_{\rm GD}(\eta)\;>\;\Big\lfloor \tfrac{nR^2}{2^{21}\gamma^2}\Big\rfloor=\Omega\!\big(nR^2/\gamma^2\big)\quad\text{for every }\eta>0.$$
The bound is vacuous when $nR^2/\gamma^2<2^{21}$, but valid parameters with a positive budget exist, for example $n=128$ and $R/\gamma=128$. The witness also gives $nR^2\gamma^{-2}\log(n/32)/(16\eta R^2)$, but this term is not part of the public budget. The hard dataset is chosen before $\eta$, and the execution is deterministic.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Crawshaw–Liu, [COLT 2026](https://proceedings.mlr.press/v336/crawshaw26a.html), Lemma 3.1 ([arXiv 2602.12471](https://arxiv.org/abs/2602.12471), Feb 2026). This is the prior lower bound for constant-step GD's first separation. | $\Omega(nR/\gamma)$ for $\eta R^2\ge\max\{n,\,32(R/\gamma)^2\log(3R/\gamma)\}$ → $\Omega(nR^2/\gamma^2)$ for all $\eta>0$ | The necessary count grows by a factor $R/\gamma$ in the large-step range, and the bound now holds for every step size. | Large steps only → all $\eta>0$, so tuned and small steps are now covered. One dataset works for all $\eta$. | None (same frozen first-separator output) | Requires $d\ge3$ and $n\ge128$, whereas the prior bound needs only $d\ge2$. When $n\gg\log(R/\gamma)$ the bound cannot hold in $d=2$, where Crawshaw–Liu Thm 2.1 gives $O(nR/\gamma+(R/\gamma)^2\log(R/\gamma))$. |
| Tyurin, [arXiv 2412.08424](https://arxiv.org/abs/2412.08424), Thm 5.1 (Dec 2024). This applies to batch perceptron, i.e. the limit $\eta\to\infty$. | $\Omega(n)$ at $R/\gamma=\Theta(1)$ → $\Omega(nR^2/\gamma^2)$ | Adds the factor $(R/\gamma)^2$. | Limit $\eta\to\infty$ → every finite $\eta$ | None | Requires $d\ge3$ and $R\ge8\gamma$. |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105](https://arxiv.org/abs/2504.04105), Thm 3.2. This bounds every batch first-order method, not only GD. | $\Omega(\min\{R^2/\gamma^2,\log n\})$ → $\Omega(nR^2/\gamma^2)$ (GD only) | Not comparable: the algorithm classes differ. | None | None | Applies only to constant-step GD. Adaptive GD (their Thm 2.1) and normalized batch perceptron (Tyurin Thm 5.3) reach $O(R^2/\gamma^2)$. |

**Upper side and mechanism.** A matching upper bound predates this result. Wu–Bartlett–Telgarsky–Yu ([COLT 2024](https://proceedings.mlr.press/v247/wu24b/wu24b.pdf), Thm 1) prove a transition time $\tau=\tfrac{60}{\gamma^2}\max\{\eta,n,e,\tfrac{\eta+n}{\eta}\ln\tfrac{\eta+n}{\eta}\}$ for unit-radius data. Rescaling to radius $R$ and taking $\eta R^2=2n$ gives a point with loss at most $1/(2n)<\ln2/n$, hence a separator, within $120nR^2/\gamma^2$ steps. Ji–Telgarsky 2018 (cited in Zhang et al., Table 2) give $\tilde O(nR^2/\gamma^2)$.

This lower bound therefore makes tuned constant-step GD tight at $\Theta(nR^2/\gamma^2)$ for $d\ge3$. No standard reduction yields it: the planar datasets of Crawshaw–Liu and Tyurin top out at $nR/\gamma$, and step-independent lower bounds for every first-order method are far smaller. The new ingredient is a three-direction dataset. In it, sustained motion of the common rows keeps the rare row misclassified for every $\eta$, and the proof controls the sign directly, not only the loss. The geometry and the oscillation estimate are credited to repository PR 294 and PR 303. Those PRs are not in local history and I could not access them, so internal priority is unverified.

**Search coverage.** I searched on 2026-12-08 (UTC) across arXiv, PMLR and the citations of Wu 2024, Zhang 2025, Tyurin, Crawshaw–Liu, and later work. The later work comprises Wen–Wen–Teng [2610.01459](https://arxiv.org/abs/2610.01459), which treats fixed $n,\gamma$ as $\eta\to\infty$ and is not a competitor, and Gong–Li [2610.06675](https://arxiv.org/abs/2610.06675), which states that it proves no lower bounds. I found no prior $\Omega(nR^2/\gamma^2)$ bound for constant-step GD. Kornowski–Shamir 2024 was checked only through secondary descriptions.

There is a mismatch with the companion notes. They attribute the dimension-free upper argument to PR 303 and omit Wu et al. 2024 Thm 1, which already gives $O(nR^2/\gamma^2)$. The novelty of the pair lies in this lower bound.

**Conclusion**

**Yes: it proves a stronger lower bound for constant-step GD, and that bound is tight.** The strongest prior lower bound for this method is Crawshaw–Liu's Lemma 3.1, which holds only for large steps:

| | necessary calls to first separator | steps covered | dimension |
|---|---|---|---|
| Crawshaw–Liu 2026 | $\Omega(nR/\gamma)$ | $\eta R^2\gtrsim\max\{n,(R/\gamma)^2\log(R/\gamma)\}$ | $d\ge2$ |
| this result | $\Omega(nR^2/\gamma^2)$ | all $\eta>0$ | $d\ge3$ |

Combined with the known upper bound $120\,nR^2/\gamma^2$ of Wu et al. (2024), this settles the worst-case complexity of optimally tuned constant-step GD at $\Theta(nR^2/\gamma^2)$ for $d\ge3$. In the plane the same method needs only $O(nR/\gamma+(R/\gamma)^2\log(R/\gamma))$ at large steps, so the third dimension provably costs a factor of order $\min\{R/\gamma,\;n/\log(R/\gamma)\}$.

The result gives no better algorithm. Adaptive-step GD and normalized batch perceptron find a separator in $O(R^2/\gamma^2)$ calls, so the theorem instead shows that a constant step is a factor of $n$ slower in the worst case. It concerns only the first separator, not small loss.

The comparison establishes the improvement over the checked lower bounds. Priority relative to the inaccessible internal PRs 294 and 303, and completeness of the search, remain uncertain. The claimable contribution is the first tight, step-uniform lower bound $\Omega(nR^2/\gamma^2)$ for first separation by constant-step logistic GD in dimension at least three.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
