# How much can fixed relative error cost in monotone root finding?

For every valid [setup](../../LongTails/Setups/ParallelRelativeMonotone.lean), every randomized [algorithm and output rule](../../LongTails/Template.lean) and every integer budget below, [ParallelRelativeMonotoneLowerBound.result](../../LongTails/Theorems/ParallelRelativeMonotoneLowerBound.lean) gives a [seed-independent hard pair](../../LongTails/Proofs/RelativeParallelExecution.lean) defeating integrability or $\mathbb E\|F(\hat x)\|\le\varepsilon$ under the execution law.

$$
0\le b\le\left\lfloor\tfrac12(LRp/(40\varepsilon))^{1/p}\right\rfloor
\quad\text{adaptive rounds, costing }bP\text{ point evaluations.}
$$

All parameters are public. Monotone $L$-Lipschitz $F$ on $\mathbb R^{2dm}$ has a zero within $R$ of zero. Each round observes only one fixed $10L$-Lipschitz map $G$ at $P\ge1$ simultaneous arbitrary points, with $\|G-F\|\le\alpha\|F\|$ pointwise. For positive $L,R,\varepsilon$, the bound selector $0<p\le1$ requires $\cos(p\pi/2)<\alpha<1$, $LRp\ge80\varepsilon$ and

$$
2d\ge4+\lceil(LRp/(40\varepsilon))^{1/p}\rceil,\qquad
m[\alpha^2-\cos^2(p\pi/2)]\ge1024\log(32d^2P).
$$

## Necessary rounds for expected true residual

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| [Censor–Shehu, preprint v1, Dec 6 2026, Lemma 6.2, Thm 8.5](https://arxiv.org/pdf/2612.09460v1), exact subclass | $\Omega(LR/\varepsilon)\to\Omega((LRp/(40\varepsilon))^{1/p})$ | Factor of order $(LR/\varepsilon)^{1/p-1}$ for fixed $2\arccos(\alpha)/\pi<p<1$ as $LR/\varepsilon\to\infty$ | None for the reduction. Exact replies already qualify. | None for measurable strategies after projection | Stronger obstruction needs biased replies. Their (35) suffices with $2dm\gtrsim(LR/\varepsilon)^3\log(2+P(LR/\varepsilon)^2)$. |
| [Vasin–Gasnikov, preprint v1, Nov 28 2026, Thm 4.1](https://arxiv.org/pdf/2611.38643v1), sequential gradient span only | $\Omega(((1+\alpha)LR/[4(1-\alpha)\varepsilon])^{\pi/(2\pi-2\arcsin\alpha)})\to\Omega((LRp/(40\varepsilon))^{1/p})$ | Fixed $0<\alpha<1$, $P=1$, admissible fixed $p$, large $LR/\varepsilon$ gives exponent below one → at least one on the encompassing problem | Gradient-span queries and output → arbitrary randomized strategies | Even adaptive batches and off-span outputs fail | Quadratic gradients and affine replies → rotational operators and nonlinear replies. No stronger bound on quadratics follows. |

**Reductions.** For positive budgets with lag $P$, issue each batch over $P$ slots then wait $P$, giving horizon $2bP$ and expected residual at least $LR/[64(b+1)]$. In (21), $F(x)=(L/2)(x-T(\Pi x))$ with $T$ mapping the radius-$R$ ball into itself, so projection $\Pi$ cannot increase residual. [Rudomanov et al., Nov 2026 preprint, Prop. 4.11](https://arxiv.org/pdf/2611.20296v1) alone gives only $\Omega(LR/(P\varepsilon))$ by serialization and Markov at $3\varepsilon$ in sufficiently large dimension.

Translate the quadratic start to zero and take $\mu=4\varepsilon/R$. Distance above $R/4$ forces failure since $\|F\|\ge\mu\|x-x_*\|$, and $G$ is at most $2L$-Lipschitz. Their geometric bound stays above this threshold for a small constant times the displayed budget, requiring two dimensions per step plus two. As $\alpha\to1$ their bound can exceed the $p=1$ certificate for span methods.

**Proof ancestry.** [Azizian et al., AISTATS 2020, Prop. 3](https://proceedings.mlr.press/v108/azizian20a/azizian20a.pdf) and Vasin–Gasnikov §3 supply spectral polynomial arguments. Neither substitution nor repeating identical replies supplies the [obtuse spectrum compatible with monotonicity](../../LongTails/Proofs/RelativeSector.lean) and [blockwise threshold proportional to orthogonal probe size](../../LongTails/Proofs/RelativeMask.lean) that hides directions even under unbounded probes. [Finite sign averaging](../../LongTails/Proofs/RelativeParallelHiding.lean) gives at least $3\varepsilon/2$ per seed before integration.

**Coverage.** On 2026-12-13 UTC I searched repository history (introduction `6033ef25`, same day), arXiv, ICML, ICLR, NeurIPS and AISTATS for relative bias, spectral and parallel lower bounds. No material note mismatch or later equivalent found. [Vasin et al., Dec 2025 preprint v3, Thm 16](https://arxiv.org/pdf/2503.06628v3) require quasi-strong monotonicity and tolerance shrinking like $\sqrt{\varepsilon/(LR)}$ at the hard family's modulus $8\varepsilon/R$.

## Conclusion

**Fixed relative error can provably raise the number of rounds by a polynomial factor.** Censor–Shehu already imply linear parallel hardness with exact replies. With exact replies, linear rounds suffice by [Tran-Dinh, Oct 2023 preprint v2, Thm 3.1](https://arxiv.org/pdf/2302.04099v2) with zero inclusion term, $\rho=0$, $\gamma=1/(2L)$ and at most $2k+1$ calls from zero, or [OracleTemplate.WarmAnchoredMonotone.result](../../LongTails/Theorems/RadiusGeneralizedMonotone.lean) (Oct 29 2026) with $L_1=0,L_0=L$.

At $\alpha=1/2$, choose $p=2/3+1/\log(LR/\varepsilon)$ for sufficiently large $LR/\varepsilon$ and grow the dimension to meet both bounds in the comparison. The exponent shift costs only a constant factor, while the shrinking angular margin adds a logarithm to block size.

$$
\text{Exact }\Theta(LR/\varepsilon)\quad\longrightarrow\quad
\text{relative }\Omega((LR/\varepsilon)^{3/2}).
$$

At $p=1$ the gain disappears. Neither comparison establishes fixed-dimension asymptotics. A ball net of mesh $\varepsilon(1-\alpha)/(L(1+\alpha))$ minimizing observed norm suffices in at most $\lceil(1+2LR(1+\alpha)/(\varepsilon(1-\alpha)))^{2dm}/P\rceil$ rounds, leaving a large gap.

The evidence supports a new separation for unrestricted randomized algorithms under persistent bias. Priority remains subject to the search, and I found no matching relative-error upper bound.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**

**Confidence: medium**
