# What does a corrupted subgradient cost under weak sharpness?

[CorruptedSharpRestart.result](../../LongTails/Theorems/CorruptedSharpRestart.lean) proves that, for every admissible objective and oracle in every finite dimension, the [restart algorithm](../../LongTails/Algorithms/CorruptedSharpRestart.lean) returns a final accepted center with objective gap at most $\varepsilon$ on **every execution**, even with $k$ arbitrary, query-dependent false replies. [Setup](../../LongTails/Setups/CorruptedSharpConvex.lean)

The public inputs are $d,x_0,0<\mu\le L$, $D,\varepsilon>0$ and integer $k\ge0$. The convex objective on $\mathbb R^d$ is globally $L$-Lipschitz, has a minimizer within $D$ of $x_0$, and satisfies $f(x)-f_\star\ge\mu\,\mathrm{dist}(x,\arg\min f)$. Only vectors are returned. Valid subgradients may vary on repeat queries. Every reachable history has at most $k$ violations of the subgradient inequality. The pathwise guarantee supplies the constant integrable risk $\varepsilon$ under the product seed law.

The public allowance in individual vector queries is
$$
\left\lceil 2^{19}\left[(L/\mu)^2\{1+\log(1+\mu D/\varepsilon)\}+(L/\mu)k\right]\right\rceil .
$$
With $m=\lceil64L/\mu\rceil$, initialization averages $m^2$ projected, clipped steps in the radius-$D$ ball. Each of $\lceil20\log(1+\mu D/\varepsilon)+40k\mu/L\rceil$ epochs spends $m^2$ calls training at step $r/(Lm)$ and $m^2$ testing the candidate along a chord. Estimated decrease at least $\mu r/4$ accepts the average and doubles $r$; rejection halves $r$. Terminal calls preserve the output. [Execution and count](../../LongTails/Proofs/CorruptedSharpRate.lean)

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Full setup: robust radius-halving reduction from [Zhang–Cutkosky, ICML 2025, §3](https://arxiv.org/html/2506.12781v1#S3) and [Yang–Lin, JMLR 2018, Cor. 7](https://arxiv.org/html/1512.03107v14#S5.SS1), derived below | $O(((L/\mu)^2+(L/\mu)k)(1+\log(1+\mu D/\varepsilon)))$ → $O((L/\mu)^2(1+\log(1+\mu D/\varepsilon))+(L/\mu)k)$ | Factor of order $\log(1+\mu D/\varepsilon)$ when $\varepsilon\ll\mu D$ and $k\ge(L/\mu)(1+\log(1+\mu D/\varepsilon))$. | None | $k$ needed for phase length → only for stopping. Both certify a returned point pathwise. | Validation doubles the queries per fixed-length epoch. |
| Full setup: one clipped projected run, [Zinkevich, ICML 2003, Thm. 1 proof](https://www.cs.cmu.edu/~maz/publications/ICML03.pdf) with [Zhang–Cutkosky’s bounded-domain error estimate](https://arxiv.org/html/2506.12781v1#S3) | $O(1+(LD/\varepsilon)^2+LDk/\varepsilon)$ → $O((L/\mu)^2(1+\log(1+\mu D/\varepsilon))+(L/\mu)k)$ | For $\varepsilon\ll\mu D$, quadratic accuracy dependence becomes logarithmic and the fault term loses a factor $\mu D/\varepsilon$. | None | None in accuracy. The accepted center is itself a training average. | One run needs no sharpness. It wins for $\mu D\ll\varepsilon<LD$. |
| Clean overlap $k=0$: [SharpLipschitzConvexRestartedSubgradient.result](../../LongTails/Theorems/SharpLipschitzConvexRestartedSubgradient.lean), Nov. 20, 2026 | $O((L/\mu)^2(1+\log(1+\mu D/\varepsilon)))$ → $O((L/\mu)^2(1+\log(1+\mu D/\varepsilon)))$ | None: same order. | Fixed truthful selection → history-dependent selection with up to $k$ false replies. Objective class identical. | None on overlap. | Prior oracle supplies values, but its [update](../../LongTails/Algorithms/RestartedSubgradient.lean) ignores them. Neither needs values on the overlap. |

**Reduction check.** On a radius-$r$ ball containing a minimizer, projection with step $r/(L\sqrt N)$ gives average gap $\le Lr/\sqrt N+4Lrk/N$: clipping preserves truthful vectors, each replacement costs at most $2L\cdot2r$ in regret. Taking $r=D$ gives row two; taking $N=\lceil16((L/\mu)^2+(L/\mu)k)\rceil$ gives gap $\le\mu r/2$, so sharpness permits halving the radius for row one. What removes repeated payment is the chord test and a potential whose logarithm changes by at most $2s\mu/L-1/20$ in an epoch with $s$ faults. [Chord accuracy](../../LongTails/Proofs/CorruptedSharpChord.lean) · [Epoch bound](../../LongTails/Proofs/CorruptedSharpEpoch.lean)

**Search, 2026-12-10 UTC.** I checked repository history, arXiv, journal and ICML/ICLR/NeurIPS sources against the Dec. 1 introduction (commit `b6acfc85`); I found no earlier or subsequent full-model match. [Turan et al., ACC 2021, Thm. 2](https://arxiv.org/pdf/2009.13725) assumes randomly located faults; [Gösgens–Van Parys, Lemma 2](https://arxiv.org/pdf/2510.03072) controls squared error energy, which clipping bounds by $4L^2k$. The [companion note](../../LongTails/Theorems/CorruptedSharpRestart.md) matches Lean; its robust restart comparison is a derived guarantee, not Zhang–Cutkosky’s stated Corollary D.1.

## Conclusion

**Yes. The method pays for a burst of faulty replies once across all accuracy scales.** The closest general comparison is clipped projected descent restarted on shrinking balls. Fix $L/\mu\ge96$, take $\varepsilon=\mu D e^{-n}$ and $k=\lceil (L/\mu)n\rceil$; the total guarantees then separate as
$$
O((L/\mu)^2 n^2)\quad\longrightarrow\quad O((L/\mu)^2 n).
$$

For $k\le L/\mu$ the restart bounds have the same order, and for $\varepsilon\ge LD$ the initial point already suffices without a query. The simultaneous [CorruptedSharpConvexLowerBound.result](../../LongTails/Theorems/CorruptedSharpConvexLowerBound.lean) matches the selected order for unrestricted randomized algorithms when $L\ge96\mu$, $\varepsilon\le\mu D$ and $d\ge2^{10}[1+(L/\mu)^2(1+\log(\mu D/\varepsilon))]^6(LD/\varepsilon)^2$. Its hard instance can depend on the algorithm and budget but is fixed before the seed is drawn.

The comparison establishes a rate gain; the literature search supports priority without settling it exhaustively. The contribution is a dimension-independent, value-free guarantee that tolerates strategically timed faults at an additive cost proportional to $(L/\mu)k$.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED** · **Confidence: medium**
