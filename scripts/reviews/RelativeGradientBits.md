# Novelty assessment: `RelativeGradientBits`

The [theorem](../../LongTails/Theorems/RelativeGradientBits.lean) proves that, for every \(L\)-smooth \(f:\mathbb R^d\to\mathbb R\) with \(f(x_0)-\inf f\le\Delta\) and a local gradient field \(g=\nabla H\) with \(\|g-\nabla f\|^2\le(1-\rho)\|\nabla f\|^2\), \(0<\rho\le1\), a deterministic [algorithm](../../LongTails/Algorithms/RelativeGradientBits.lean) returns its final point with \(\|\nabla f(\hat x)\|\le\varepsilon\). Each call of the [setup](../../LongTails/Setups/RelativeGradientBits.lean)'s oracle returns \((g(x),H(x))\) exactly plus \(B\ge1\) bits of an arbitrary encoder of \((f(x),\nabla f(x))\).

**Complexity (paired calls).** The Lean budget is \(\min\{\lceil 3L\Delta/(\rho\varepsilon^2)\rceil,\ \lceil5d/B\rceil\lceil6L\Delta/\varepsilon^2\rceil\}\), that is

\[
O\Big(\min\Big\{1+\frac{L\Delta}{\rho\varepsilon^2},\ \Big(1+\frac dB\Big)\Big(1+\frac{L\Delta}{\varepsilon^2}\Big)\Big\}\Big),
\]

with \(d\) the dimension, \(B\) the bits per reply, \(\rho\) the relative-accuracy margin of the local gradient. There are no logarithms. `solver` picks the cheaper branch in advance. Branch 1 is the step \(x-g(x)/L\) with a one-bit test \([\|\nabla f(x)\|\le\varepsilon]\). Branch 2 ignores the local reply and runs the repository's `quantizedGd` unchanged. The proof uses only the relative-error inequality; smoothness and lower-boundedness of \(H\) and \(2f-H\), and the value \(H(x)\), are unused.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Ajalloeian–Stich, [arXiv:2008.00051v2](https://arxiv.org/abs/2008.00051v2) (v1 Jul 2020, v2 May 2021; ICML 2020 workshop), Lemma 3 / Theorem 4 with \(\sigma=\zeta=M=0\), \(m=1-\rho\), \(\gamma=1/L\). Applies to the full setup: it uses only the local reply. | \(\lceil 2L\Delta/(\rho\varepsilon^2)\rceil\) → \(\min\{\lceil3L\Delta/(\rho\varepsilon^2)\rceil,\lceil5d/B\rceil\lceil6L\Delta/\varepsilon^2\rceil\}\) | None when \(1/\rho\le 1+d/B\): same order. Otherwise the gain \(\Theta(B/(\rho(B+d)))\) comes entirely from row 2. | None | Uniformly sampled iterate with \(E\|\nabla f\|^2\le\varepsilon^2\) → deterministic final point. The setup only asks for \(E\|\nabla f\|\le\varepsilon\), which the prior output meets by Jensen; the upgrade costs one uplink bit per call. | None |
| Repository `LongTails.Theorems.BitBudgetedSmoothNonconvexUpperBound.result` ([file](../../LongTails/Theorems/BitBudgetedSmoothNonconvexUpperBound.lean), commit 31c54746, 2026‑12‑02; [reviewed](BitBudgetedSmoothNonconvexUpperBound.md) as a sphere-net normalized-GD corollary). Applies to the full setup: the encoder sees the same \((f,\nabla f)\). | \(\lceil5d/B\rceil\lceil6L\Delta/\varepsilon^2\rceil\) → same \(\min\) | None when \(1+d/B\le1/\rho\): identical. Otherwise the gain \(\Theta(\rho(1+d/B))\) comes entirely from row 1. | None | None: same deterministic final point | None |
| Ortega–Huang–Li–Jafarkhani, CAFe‑S, [arXiv:2512.22623v2](https://arxiv.org/abs/2512.22623v2) (Feb 2026, preprint), Theorem 3, eq. (10), specialized to one client \(f\) and server loss \(H\) (\(B^2=1\), \(G^2=1-\rho\)). **Stronger oracle:** real-valued contractive compressor with parameter \(\omega\); no bit length. | \(2L\Delta/(\varepsilon^2(1-\omega(1-\rho)))\) rounds; no \(B\)-bit bound can be derived, since no fixed-length code is contractive at all scales. With the heuristic \(1-\omega=c\asymp\min\{1,B/d\}\), \(1-\omega(1-\rho)\in[\max(c,\rho),c+\rho]\), i.e. the same order as this result. | Not comparable as stated; the predicted order is the same. | Real-valued compressor → genuine \(B\)-bit messages | Average expected squared norm → deterministic final point | CAFe‑S handles \(N\) clients with dissimilarity \(B^2\); this theorem is the single-uplink case. |

**Reduction check.** The budget is literally the minimum of rows 1 and 2, with the method chosen beforehand; branch 1 is the one-line descent \(f(x^+)\le f(x)-\rho\|\nabla f\|^2/(2L)\), and the stop bit is the device already used in `quantizedGd`. No new mechanism appears, and the two information sources are never combined. Proof ancestry: Ajalloeian–Stich Lemma 2 (descent under relative bias) and the repository's packing argument.

**Search coverage.** On 2026‑12‑25 (UTC) I searched arXiv and the web for relative-error and biased gradient descent, bit-limited first-order oracles, Wyner–Ziv and side-information gradient coding (Mayekar–Jha–Tyagi, ISIT 2022, convex), and server-predictor compression. I read Ajalloeian–Stich Assumptions 3–4, Lemmas 2–3 and Theorem 4, and CAFe‑S Assumptions 1–3, Definition 1, Algorithm 3 and Theorem 3 through HTML renderings. Not read: appendices of both, He et al. (arXiv:2305.07612), Kim (arXiv:2606.00703), and the SCAFFOLD citation. The companion note agrees with this assessment ("the underlying descent rates are known"). Its \(\Theta\) claim relies on the companion `RelativeGradientBitsLowerBound`, valid only for \(L\Delta\ge2^{120}\varepsilon^2\) and \(d\gtrsim\min\{1/\rho,1+d/B\}(L\Delta/\varepsilon^2)\log d\). I did not verify that lower bound. The theorem was introduced in commit 9f4c436c (2026‑12‑25); every row predates it.

## Conclusion

**No: this upper bound is the better of two already-known guarantees, not a new complexity result.**

The decisive comparison, for \(T=L\Delta/\varepsilon^2\ge1\):

| Method | Paired calls |
|---|---|
| Gradient descent on the local gradient (Ajalloeian–Stich 2020, Theorem 4) | \(O(T/\rho)\) |
| Repository quantized GD on the \(B\)-bit channel (2026‑12‑02) | \(O((1+d/B)\,T)\) |
| This theorem | \(O(\min\{1/\rho,\ 1+d/B\}\,T)\) |

The algorithm computes both budgets and runs whichever method is cheaper, so in every parameter regime it equals one of the two baselines up to a constant. It never uses the local gradient and the message together. The only addition is a one-bit stopping test that returns a deterministic final point instead of a randomly sampled iterate. The setup's success criterion, expected gradient norm, does not require that upgrade.

The comparison shows that no better rate is proved. Separately, the search found no paper stating this minimum for this exact oracle, but that is immaterial because the composition is immediate. CAFe‑S (Ortega et al., 2026) predicts the same crossover for idealized real-valued compressors, so the shape of the bound is not new either.

What is uncertain is optimality outside the high-dimensional regime of the companion lower bound; there, a method that mixes the two sources is not ruled out. The claimable contribution is a formal, log-free achievability half for that lower bound. Any substantive novelty of the pair rests on the lower bound and its oracle model, which this report does not assess.

**Verdict: ALREADY KNOWN OR STANDARD COROLLARY**
**Confidence: high**
