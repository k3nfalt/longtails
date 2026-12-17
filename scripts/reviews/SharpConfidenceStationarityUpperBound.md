# What does high confidence cost for nonconvex stationarity?

[SharpConfidenceStationarityUpperBound.result](../../LongTails/Theorems/SharpConfidenceStationarityUpperBound.lean) constructs a [solver](../../LongTails/Algorithms/ConfidenceStationarity.lean) for the [unrestricted setup](../../LongTails/Setups/HighProbabilityStationarity.lean) returning one measurable selected iterate $X$ with $\Pr(\|\nabla f(X)\|\le\varepsilon)\ge1-\delta$ over IID samples and an independent seed.

On any separable real Hilbert space with its Borel structure, $f$ has $L$-Lipschitz gradient and finite infimum with $f(x_0)-\inf f\le\Delta$. Each call gives only a fresh jointly measurable unbiased gradient estimate with integrable squared error of mean at most $\sigma^2$. The solver knows $x_0,L,\varepsilon,\Delta,\sigma,\delta$, with $L,\varepsilon>0$, $\Delta,\sigma\ge0$, $0<\delta\le1/4$. Its call budget is

$$
O\!\left[
(1+\sigma^2/\varepsilon^2)\left(\frac{L\Delta}{\varepsilon^2}+\log(16/\delta)\log^3(2+\log(16/\delta))\right)
+\frac{(\sqrt{L\Delta}+\varepsilon)\log(16/\delta)}
{\varepsilon\log(1+(\sqrt{L\Delta}+\varepsilon)/\sigma)}
\right].
$$

The fraction vanishes at zero noise. [StationarityBudget.plan_cost](../../LongTails/Proofs/StationarityBudget.lean) charges both batches at every normalized step plus $8r2^a(a+1)$ validation calls, including empty slots. The [inherited selector](../../LongTails/Algorithms/HighProbabilityStationarity.lean) samples $2^a$ pre-step indices uniformly with replacement, halves slots while doubling blocks of size $r$, and returns the first final passer or $x_0$.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| [HighProbabilityStationarityUpperBound.result](../../LongTails/Theorems/HighProbabilityStationarityUpperBound.lean) (2026-11-20, 0da5e0ce), also [HeavyTailedHighProbabilityStationarityUpperBound.result](../../LongTails/Theorems/HeavyTailedHighProbabilityStationarityUpperBound.lean) at $p=2$ (2026-11-25, 3f8d16ff) | $(1+\sigma^2/\varepsilon^2)(L\Delta/\varepsilon^2+\log(16/\delta)\log^3(2+\log(16/\delta)))+\sqrt{L\Delta}\log(16/\delta)/\varepsilon$ → $(1+\sigma^2/\varepsilon^2)(L\Delta/\varepsilon^2+\log(16/\delta)\log^3(2+\log(16/\delta)))+(\sqrt{L\Delta}+\varepsilon)\log(16/\delta)/(\varepsilon\log(1+(\sqrt{L\Delta}+\varepsilon)/\sigma))$ | Factor $\Theta(\log(L\Delta/\varepsilon^2))$ for $\sigma=\varepsilon$, $\sqrt{L\Delta}/\varepsilon\cdot\log(L\Delta/\varepsilon^2)\le\log(1/\delta)\le L\Delta/\varepsilon^2$ as $L\Delta/\varepsilon^2\to\infty$ | None | None | Prefactor $2^{71}\to2^{73}$ versus November 20. The November 25 result also allows infinite variance for $p<2$. |
| Ghadimi–Lan, [SIAM J. Optim. 2013](https://doi.org/10.1137/120880811), [Cor. 2.2 and Thm. 2.4](https://arxiv.org/pdf/1309.5549), robust validation modification below, Euclidean overlap $\sigma=\varepsilon$, $\delta=e^{-L\Delta/\varepsilon^2}$ | $(L\Delta/\varepsilon^2)^2$ → $(L\Delta/\varepsilon^2)^{3/2}/\log(L\Delta/\varepsilon^2)$ | Factor $\Theta(\sqrt{L\Delta}\log(L\Delta/\varepsilon^2)/\varepsilon)$ as $L\Delta/\varepsilon^2\to\infty$ | Euclidean → separable Hilbert, though the same reduction extends by inner-product identities | None | Same single gradients and selected output. Original (2.26) validation costs order $(L\Delta/\varepsilon^2)^2/\delta$ here. |

For the second row, set $\tilde D=\sqrt{2\Delta/L}\ge D_f$ in (2.13–14). A sufficiently large constant times $L\Delta/\varepsilon^2$ steps gives expected squared norm below $\varepsilon^2/8$, hence half-success at $\varepsilon/2$. Repeat independently $O(\log(1/\delta))$ times. Validate each to $\varepsilon/4$ using as many independent constant-size batches and pick the smallest estimated norm. Chebyshev gives each mean error $\le\varepsilon/12$ with probability $7/8$, so a majority within $\varepsilon/6$ of a chosen mean suffices by Chernoff and a union bound.

Batching the November theorem multiplies its noise-independent search cost, whereas [scale weighting](../../LongTails/Proofs/StationarityScale.lean) retains [noise-dependent pilot tails](../../LongTails/Proofs/StationarityTailGain.lean) across error sizes, allowing smaller pilots under the [same stopped descent and selection proof](../../LongTails/Proofs/StationarityCornerUpper.lean). The [November note](../../LongTails/Theorems/HighProbabilityStationarityUpperBound.md) anticipated the logarithm without proving it.

[Hübler et al., AISTATS 2025, v3 July 9, Thm. 4](https://arxiv.org/pdf/2410.13849v3) and [An et al., NeurIPS 2025, Thm. 1](https://proceedings.neurips.cc/paper_files/paper/2025/file/20037a80f7bfa75a83147424827e4ed9-Paper-Conference.pdf) control averages without identifying a successful point. [Fradin et al., AISTATS 2026, v2 March 31, Alg. 3 and Thm. 6.1](https://arxiv.org/pdf/2512.18713v2) require weak average smoothness and paired calls.

The 2026-12-12 UTC search covered Git, arXiv, SIAM, AISTATS, ICML, ICLR and NeurIPS, including follow-ups and corrections. One [OpenReview PDF](https://openreview.net/pdf?id=XMQTNzlgTJ) was blocked, but its minimax topic was identifiable. I found no material [companion](../../LongTails/Theorems/SharpConfidenceStationarityUpperBound.md) discrepancy or earlier matching guarantee by introduction (4e657446, same day).

## Conclusion

**Yes, the proved total cost falls logarithmically at very high confidence.** Against November’s HighProbabilityStationarityUpperBound, take noise equal to tolerance and $\delta=\exp(-L\Delta/\varepsilon^2)$. Even including selection, the bounds change as follows for large $L\Delta/\varepsilon^2$.

$$
O((L\Delta/\varepsilon^2)^{3/2})
\quad\longrightarrow\quad
O\!\left(\frac{(L\Delta/\varepsilon^2)^{3/2}}{\log(L\Delta/\varepsilon^2)}\right).
$$

The simultaneous [SharpConfidenceStationarityLowerBound.result](../../LongTails/Theorems/SharpConfidenceStationarityLowerBound.lean) matches this order for $L\Delta/\varepsilon^2\ge2^{54}$ and Euclidean $d\ge2^{40}(1+2L\Delta/\varepsilon^2)^4$ with real sample space. For the search term, [averaging over hidden pulse locations](../../LongTails/Proofs/StationarityCornerLower.lean) defeats every randomized algorithm at every budget through the threshold with an instance independent of its realized seed.

At fixed confidence the November bound already matches in order. Even when the denominator is small, $1/\log(1+x)\le1+1/x$ absorbs the extra noise cost into selection, so there is no reverse asymptotic loss against November. Exact gradients need only $O(1+L\Delta/\varepsilon^2)$ calls by smooth descent, and $2L\Delta\le\varepsilon^2$ needs none.

The search supports priority without settling it. The defensible contribution is a sharp confidence guarantee in this regime with unchanged information and output requirements.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**

**Confidence: medium**
