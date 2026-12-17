# The cost of finding a stationary point at high confidence

For every valid public input, every [randomized adaptive algorithm](../../LongTails/Template.lean) and every integer budget from zero through the floor below, [SharpConfidenceStationarityLowerBound.result](../../LongTails/Theorems/SharpConfidenceStationarityLowerBound.lean) gives a [valid instance](../../LongTails/Setups/HighDimensionalHighProbabilityStationarity.lean) chosen independently of the realized seed defeating measurable output $X$ with $\Pr(\|\nabla f(X)\|\le\varepsilon)\ge1-\delta$ over both sources of randomness.

$$
\left\lfloor\max\left\{
\frac{L\Delta(1+\sigma^2/\varepsilon^2)+\sigma^2\log(1/(4\delta))}{2^{54}\varepsilon^2},
\frac{\sqrt{L\Delta}\log(1/(4\delta))}
{128\varepsilon\log(1+L\Delta/\sigma^2)}
\right\}\right\rfloor .
$$

On $\mathbb R^d$, $f$ has $L$-Lipschitz gradient and $f(x_0)-\inf f\le\Delta$ with finite infimum. Each [call](../../LongTails/Setups/HighProbabilityStationarity.lean) anywhere returns one jointly measurable unbiased gradient with mean squared error at most $\sigma^2$ using a fresh IID real draw. No values or sample reuse. All parameters including $x_0$ are known.

Require $L,\varepsilon>0$, $\sigma\ge0$, $0<\delta\le1/4$, $L\Delta/\varepsilon^2\ge2^{54}$ and $d\ge2^{40}[1+(L\Delta/\varepsilon^2)(1+\sigma^2/\varepsilon^2)]^4$. The second term vanishes at $\sigma=0$ or $\delta=1/4$.

## Necessary gradient calls, up to constants

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| [HighProbabilityStationarityLowerBound.result](../../LongTails/Theorems/HighProbabilityStationarityLowerBound.lean), 2026-11-20, 0da5e0ce | $\frac{L\Delta}{\varepsilon^2}(1+\frac{\sigma^2}{\varepsilon^2})+\frac{\sigma^2}{\varepsilon^2}\log\frac1{4\delta}$ → $\frac{L\Delta}{\varepsilon^2}(1+\frac{\sigma^2}{\varepsilon^2})+(\frac{\sigma^2}{\varepsilon^2}+\frac{\sqrt{L\Delta}}{\varepsilon\log(1+L\Delta/\sigma^2)})\log\frac1{4\delta}$ | Factor $\sqrt{L\Delta}/[\varepsilon\log(1+L\Delta/\varepsilon^2)]$ when $\sigma=\varepsilon$, $\log(1/\delta)\ge L\Delta/\varepsilon^2$ | None | None | None |
| [Arjevani et al., Thm 3, Lemmas 6–7, App. B.4](https://arxiv.org/pdf/1912.02365v2), Math. Programming 2023, v2 Feb 2022. Shown at $\sigma=\varepsilon$ | $L\Delta/\varepsilon^2$ → $L\Delta/\varepsilon^2+\frac{\sqrt{L\Delta}\log(1/(4\delta))}{\varepsilon\log(1+L\Delta/\varepsilon^2)}$ | At least the factor above in that regime | Measurable query rules → only final measurability required for success | None after reduction | Earlier obstruction survives exact values too. New search argument needs gradients alone. |

For Arjevani et al., translate to $x_0$, take one query per round, reveal probability one at $\sigma=\varepsilon$, and chain length $\lfloor L\Delta/(16\cdot155\cdot12\varepsilon^2)\rfloor$. The stated dimension suffices for Lemma 6 at failure parameter $1/2$. Append the output as one query. With probability at least half all queried norms exceed $\varepsilon$ after scaling, so averaging fixes a hard rotation. The expectation statement alone would not imply this.

[HeavyTailedHighProbabilityStationarityLowerBound.result](../../LongTails/Theorems/HeavyTailedHighProbabilityStationarityLowerBound.lean) (Nov 25) at moment two reproduces the first row's earlier order with dimension prefactor $2^{130}$.

**Reduction check.** [Chewi–Bubeck–Salim, ALT 2023, §2.1, Thm 2](https://proceedings.mlr.press/v201/chewi23a/chewi23a.pdf) supply disjoint exact-gradient intervals. Rescaling gives only $\Omega(\sqrt{L\Delta}/\varepsilon)$, while the [old two-point test](../../LongTails/Proofs/HighProbabilityTwoPointFailure.lean) charges for one location. The [construction](../../LongTails/Proofs/StationarityCornerLower.lean) uses $M=\lfloor\sqrt{L\Delta}/(16\varepsilon)\rfloor$ phases, period $\Delta/(16\varepsilon)$ and pulse height $8M\varepsilon$. [Masking only the pulse](../../LongTails/Proofs/StationarityPulseOracle.lean) with probability $r=\sigma^2/(L\Delta+\sigma^2)$ and dividing revealed pulses by $1-r$ costs variance at most $(8M\varepsilon)^2r/(1-r)\le\sigma^2$. On the common transcript, $k_i$ visits miss phase $i$ with probability $r^{k_i}$. The output can cover only one phase, so [summing failures before averaging seeds](../../LongTails/Proofs/StationaritySearch.lean) forces repeated search.

**Coverage.** Through 2026-12-12 UTC (introduction 4e657446), I searched Git, arXiv, ICML, ICLR, NeurIPS, ALT, AISTATS and noisy search. No material [note](../../LongTails/Theorems/SharpConfidenceStationarityLowerBound.md) mismatch surfaced. [Hübler et al., AISTATS 2025, v3 §3.2 Cor. 5](https://arxiv.org/pdf/2410.13849v3) bound average norms. [Fradin et al., AISTATS 2026, v2 Thms 3.1, 6.1](https://arxiv.org/pdf/2512.18713v2) use weak average smoothness, zero-respecting lower bounds and paired evaluations for their upper bound. I found no earlier equivalent stationarity result. Unindexed work remains unverified.

## Conclusion

**Yes, high confidence can require polynomially more calls than the previous lower bound showed.**

The November `HighProbabilityStationarityLowerBound.result` already combined optimization and testing a candidate. The December theorem shows why that sum can be insufficient even for unrestricted algorithms with known parameters. Take $L=\sigma=\varepsilon=1$, $\Delta\to\infty$, $\delta=e^{-\Delta}$ and round the dimension threshold up.

$$
\text{Necessary calls}\quad \Omega(\Delta)\quad\longrightarrow\quad
\Omega(\Delta^{3/2}/\log\Delta).
$$

On this same class, [SharpConfidenceStationarityUpperBound.result](../../LongTails/Theorems/SharpConfidenceStationarityUpperBound.lean) achieves the latter order. Its [candidate selection](../../LongTails/Algorithms/ConfidenceStationarity.lean) overhead of order $\Delta\log^3\Delta$ is smaller here. The [HighProbabilityStationarityUpperBound.result](../../LongTails/Theorems/HighProbabilityStationarityUpperBound.lean) gave order $\Delta^{3/2}$ here.

The lower bound never loses the previous guarantee. Fixed confidence gives no order gain, and at $\sigma=\varepsilon$ with fixed valid $L,\Delta,\varepsilon$, selection leaves a $\log^3(2+\log(16/\delta))$ gap as $\delta\to0$. The defensible contribution is identifying a necessary search cost and closing the gap in a concrete high-confidence regime.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
