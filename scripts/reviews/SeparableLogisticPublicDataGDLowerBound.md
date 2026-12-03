# Novelty assessment: `SeparableLogisticPublicDataGDLowerBound`

The [theorem](../../LongTails/Theorems/SeparableLogisticPublicDataGDLowerBound.lean) proves the following under the [setup](../../LongTails/Setups/SeparableLogisticLossGDPublicData.lean). Fix a separable dataset with $n\ge512$, $0<10\gamma\le7R$ and $n^{-2}\le\varepsilon\le1/512$. Constant-step GD from $0$ with exact full gradients, using any step $\eta>0$ and stopping once $F\le\varepsilon$, then fails to reach empirical logistic loss $\le\varepsilon$ within any $b\le K-1$ calls. Here $K$ is the certificate count `count p` in the [algorithm module](../../LongTails/Algorithms/SeparableLogisticPublicCertificate.lean).

**Budget in original parameters.** Let $D=(x_i,y_i)_{i\le n}$ be the dataset and let $w_t^\eta$ be the GD iterates. Define the hitting time $T_\eta(D,\varepsilon)=\min\{t: F(w^\eta_t)\le\varepsilon\}$. Then the necessary budget is
$$K(D,\varepsilon)-1,\qquad K(D,\varepsilon)=\min_{\eta>0}T_\eta(D,\varepsilon).$$
For the lower bound, `count_le_of_hit` (soundness, `miss_of_excluded`) gives $K\le\min_\eta T_\eta$. For the paired [upper theorem](../../LongTails/Theorems/SeparableLogisticPublicDataGD.lean), completeness (`excluded_of_miss`) gives equality. $K$ has no closed form in $(n,R,\gamma,\varepsilon)$. The instance type is `Unit`, so the "hard instance" is the given dataset itself.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105), Thm 3.2 (Apr 2025; JMLR v27): worst-case lower bound for **any** batch first-order method | Ω(min{log n, 1/γ²}) calls on some dataset, to find a separator → for **each** dataset, $\min_{\eta>0}T_\eta(D,\varepsilon)$ GD calls are necessary, with loss target ε | Not comparable. One is a worst-case bound over all first-order methods. The other is an instance-wise identity for constant-step GD only, and the theorem yields no explicit dependence on γ, n or ε. | Problem class → a single fixed dataset. This is narrower, not broader. | None | Only constant-step GD with an exact oracle and a loss target. It gives no lower bound for other methods: as the note concedes, with public data a separator is directly computable. |
| Same paper, Thm 2.2 (fixed two-point dataset, stable-regime GD); also reports Wu et al. 2024 for constant steps | Ω(log(1/ε)) for η in the monotone regime only → all η>0, including large unstable steps | Not comparable. Thm 2.2 is quantitative but restricted to monotone steps. The new bound covers every η but has no closed form. | Monotone-step regime → every positive constant step | None | Constant steps only. Zhang et al.'s adaptive steps are excluded. |

**Reduction check.** The lower bound follows directly from the definition of a minimum. Every $\eta$ satisfies $T_\eta\ge\min_{\eta'}T_{\eta'}$. The only nontrivial ingredient is that the certificate-defined $K$ does not exceed this minimum. That is the routine soundness direction of a barrier-function sequence: a positive quadratic value propagates along the iterates and is negative on the target set, and concavity along the step segment interpolates the two endpoint steps. The harder completeness direction and the "o-minimal" obstruction ([`estimator_oscillation`](../../LongTails/Proofs/SeparableLogisticPublicObstruction.lean)) are not used by `result`. The perceptron-limit dynamics behind the obstruction come from Tyurin's analysis ([AAAI 2025](https://arxiv.org/abs/2412.08424)), and the barrier certificates come from discrete-time safety certificates. Both are proof ancestry, not competing bounds.

**Search coverage (2026-12-03).** I checked Zhang et al. v2 for the theorem statements, using a fetched summary; Thms 3.2 and C.1 were seen only in that summary. I identified Tyurin (AAAI 2025) and arXiv 2610.26748, the multiclass fixed-number-of-large-steps result. I did not read Musat–Boumal, Crawshaw–Liu (COLT 2026), Wu et al.'s constant-step lower bound, or repository PR 295 myself. The companion note's citations to them are unverified, but none of them affects the verdict. The note correctly disclaims any uniform improvement. However, it calls the theorem a "lower bound" with hard instances, while the formal statement contains no hardness over a class. The note's arithmetic obstruction is an interesting separate claim that this theorem does not state.

**Conclusion**

**No: this is an exactness statement for tuned constant-step GD on one fixed dataset, not a new lower bound on complexity.**

The proved content is
$$\text{for all }\eta>0:\quad T_\eta(D,\varepsilon)\;\ge\;\min_{\eta'>0}T_{\eta'}(D,\varepsilon),$$
written with a certificate-defined count in place of the right-hand minimum. Once the upper theorem identifies that count with the minimum, the lower bound is true by definition. Its own proof uses only the elementary soundness of the certificates.

The strongest relevant baseline is Zhang–Wu–Lin–Bartlett (Thm 3.2). It gives an explicit worst-case Ω(min{log n, 1/γ²}) bound for every batch first-order method. The selected theorem says nothing about any method other than constant-step GD, and nothing about the worst case over datasets. It also yields no explicit dependence on γ, n or ε, so it neither strengthens nor matches that bound.

What may be new is the certificate characterization of the optimal hitting time and the rank-two resonance obstruction. Both live in the upper theorem and in proof modules, not in this statement. The supportable claim is that this file records the trivial half of a per-dataset exactness pair for tuned constant-step GD.

**Verdict: NO IMPROVEMENT**
**Confidence: high**
