# FractionalMonotone — how much does relative error cost?

[FractionalMonotone.result](../../LongTails/Theorems/FractionalMonotone.lean) constructs a [deterministic algorithm](../../LongTails/Algorithms/FractionalMonotone.lean) returning $\hat x$ (minimum reply norm, or zero without calls) with $\|F(\hat x)\|\le\varepsilon$ for every realization under the [unrestricted setup](../../LongTails/Setups/RelativeMonotoneEquations.lean).

In any finite $\mathbb R^d$, $F$ is monotone and globally $L$-Lipschitz with an unknown zero $z$, $\|z\|\le R$. Public inputs are $d\ge0$, $L>0$, $R\ge0$, $\varepsilon>0$, $0\le\alpha<1$ and the redundant $\gamma=\pi/(2\arccos\alpha)$. Only vectors $\|r-F(x)\|\le\alpha\|F(x)\|$ are available, for every history and seed. If $LR\le\varepsilon$, return zero for free. Otherwise [execution](../../LongTails/Proofs/FractionalExecution.lean) uses exactly one call per step from zero, totaling

$$
\left\lceil
\left[\frac{64LR}{(1-\alpha)^2\varepsilon}
\left(1+\log\frac{64LR}{(1-\alpha)^2\varepsilon}\right)^2\right]^{
\frac{\pi}{2\arccos\alpha}
\left(1+\frac{1}{\log\frac{64LR}{(1-\alpha)^2\varepsilon}}\right)}
\right\rceil .
$$

Indeed $s=1+\log(64LR/((1-\alpha)^2\varepsilon))$, $p=(1-1/s)/\gamma$, step $(1-\alpha)/(2Ls)$ and replies $r/(1-\alpha^2)$ fix the entire schedule. Since $\log s\le s-1$, the exponent correction costs at most $e^{3\gamma}$, nonuniform near $\alpha=1$.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| [Ball net, final paragraph](../../LongTails/Theorems/RelativeErrorMonotoneLowerBound.md), [12 Dec 2026](https://github.com/k3nfalt/longtails/commit/7dcfedd71ebcfd0c5f2731d12839afb6598b2c06), full model at $\alpha=1/2$ | $(1+6LR/\varepsilon)^d\to O((LR/\varepsilon)^{3/2}\log^3(2LR/\varepsilon))$ | Power $d\to1.5$ for fixed $d\ge2$, $LR/\varepsilon\to\infty$ | None | None | Worse for $d=1$. Mesh $\varepsilon/(3L)$ gives a reply $\le\varepsilon/2$ by Lipschitzness. Pack disjoint half-mesh balls. |
| [Chen et al., preprint v1, 24 Nov 2026, Lemma 7.2, Thm 7.4](https://arxiv.org/pdf/2611.31955v1#page=28), fixed normal affine replies, $\alpha=1/2$ | $O((LR/\varepsilon)^{3/2})\to O((LR/\varepsilon)^{3/2}\log^3(2LR/\varepsilon))$ | Worse by three logs | Normal affine replies → arbitrary admissible replies | None | Polynomial output → selected query. Reduction below. |
| [Vasin et al., preprint v4, 28 Dec 2026, Algorithm 5, Thms 4.3–4.4](https://arxiv.org/pdf/2503.06628v4#page=18), monotone overlap with $\langle F(x),x-z\rangle\ge\mu\lVert x-z\rVert^2$, $\alpha<1/(\sqrt{2L/\mu}+5)$ | $O(\frac{(L/\mu)\log(2LR/\varepsilon)}{1-\alpha^2(\sqrt{2L/\mu}+5)^2})\to O([(LR/\varepsilon)\log^2(2LR/\varepsilon)]^{\pi/(2\arccos\alpha)})$ | Worse for fixed admissible $\mu/L,\alpha$. For $\mu/L=(\varepsilon/LR)^2,\ \alpha=\varepsilon/(10LR)$, quadratic times one log → linear times two as $\varepsilon\downarrow0$ | Positive growth → none, small error → any $\alpha<1$. Incomparable overall since they allow nonmonotone maps. | No $\mu$ needed for horizon. Neither update needs $\mu$. | Two calls per step at $(\sqrt2-1)/L$, last distance $\varepsilon/L$ implies residual. Residual alone need not control distance. |
| [Lee–Kim, NeurIPS 2021, Thm 4.1](https://proceedings.neurips.cc/paper_files/paper/2021/file/be767243ca8f574c740fb4c26cc6dceb-Paper.pdf#page=5), $\rho=\alpha=0$ | $2\lceil2LR/\varepsilon\rceil\to O((LR/\varepsilon)\log^2(2LR/\varepsilon))$ | Worse by two logs | None | None | Exact → relative access outside overlap. Last iterate → selected query. |

[OracleTemplate.GeneralizedMonotone.result](../../LongTails/Theorems/AnchoredGeneralizedMonotone.lean) also gives $O(LR/\varepsilon)$ exact calls here with $L_0=L,L_1=0,G=LR,x_0=0$.

**Chen reduction.** Write $r(x)=B(x-z)$, $A=B/(1.5L)$. Then $\|A\|\le1$ and nonzero eigenvalue arguments are at most $2\pi/3$ in magnitude. On each real normal block, $F$ makes at most a right angle with displacement and the reply deviates by at most $\pi/6$. On this unit sector use $w=-\varepsilon/(6LR)$ and $v=0$ in (7.1). Theorem 7.4 with gap $2\pi/3$ gives degree $O((LR/\varepsilon)^{3/2})$ and
$\lvert u(1-up(u))\rvert\le(10/9)\lvert wu/(u-w)\rvert\le 2\lvert w\rvert$.
Thus $p(A)Az$ (take real parts) has reply norm at most $\varepsilon/2$. One origin call supplies $Az$, then each product costs one reply by subtraction.

For a planar quarter-turn $K$, $F=L K(x-z)$ is monotone with zero radial pairing, yet $r=F-\alpha L(x-z)$ is strictly antimonotone for $\alpha>0$ even after batching or positive rescaling. Regularization can leave bias at the shifted root, and [Jiang–Yoon, v2, (11)–(12), Thm 3.3](https://arxiv.org/pdf/2609.30212v2#page=6) require a true graph certificate. [Mancera–Safonov, 2005, Lemma 4](https://www.academia.edu/25313590/All_stability_multipliers_for_repeated_MIMO_nonlinearities) supply multiplier positivity. The distinctive step pairs a [causal fractional matrix](../../LongTails/Algorithms/FractionalKernel.lean) with its [polar angle](../../LongTails/Proofs/FractionalMixing.lean) and [weights](../../LongTails/Proofs/FractionalWeights.lean) of norm at least $n^{p+1/2}/4$, giving [true residual](../../LongTails/Proofs/FractionalAccuracy.lean) $\le64LRs^2/((1-\alpha)^2 n^p)$ after $n$ calls.

[RelativeErrorMonotoneLowerBound.result](../../LongTails/Theorems/RelativeErrorMonotoneLowerBound.lean) (12 Dec) requires $m=1+\lfloor(\sqrt{1-\alpha^2}LR/(64\varepsilon))^\gamma\rfloor$ calls for $\alpha>0$, $64\varepsilon\le\sqrt{1-\alpha^2}LR$, $d\ge m(4m+2)\lceil2^{26}m^8/(\alpha^2(1-\alpha^2))\rceil$. Its seed-independent fixed maps defeat even randomized expected-residual guarantees below $m$. Deterministic execution there is constant across seeds.

At $\alpha=1/2$ the [companion’s recursive comparison](../../LongTails/Theorems/FractionalMonotone.md) doubles calls per scale factor $(1+t)/(1-t)$, $t=(1-a^2-c)/4<3/16$. Thus its fixed-tuning powers approach $\log 2/\log(19/13)$ from above.

The 2026-12-31 UTC search covered Git, arXiv, ICML, ICLR, NeurIPS and journal follow-ups on inexact extragradient and spectral methods. [Krivchenko’s full text](https://journals.rcsi.science/0132-3474/article/view/466350) was gated. The note agrees with Lean but omits Chen. Shallow HEAD `22dccc7` (30 Dec) leaves this untracked theorem undated.

## Conclusion

**Yes, the method matches the high-dimensional lower bound’s accuracy exponent even with changing bias.** Chen et al.’s polynomial estimate already gives that power without logs for fixed normal affine replies. It needs repeated products with one matrix, which arbitrary relative errors cannot supply.

At half relative error, the earlier repository net and this guarantee compare as follows.

$$
(1+6LR/\varepsilon)^d
\quad\longrightarrow\quad
O((LR/\varepsilon)^{3/2}\log^3(2LR/\varepsilon)).
$$

The gain survives the logs for fixed $d\ge2$ as accuracy tightens. At $LR/\varepsilon=100$, however, the net’s $601^d$ beats 51.9 billion calls through dimension three. The companion’s separate recursive alternative also loses asymptotically at this error level, with limiting power $1.83$ versus $1.5$.

The lower bound leaves logarithms and varying-error dependence unresolved, and requires growing dimension. I found no earlier general match, though priority remains uncertain. The method achieves the sharp power for every fixed $0<\alpha<1$ without assuming a linear reply map or positive growth.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**

**Confidence: medium**
