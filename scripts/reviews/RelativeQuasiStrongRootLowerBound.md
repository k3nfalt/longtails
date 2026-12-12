# When fixed relative error makes dimension matter

[RelativeQuasiStrongRootLowerBound.result](../../LongTails/Theorems/RelativeQuasiStrongRootLowerBound.lean) (f4392d2d, 12 December 2026) defeats every [randomized adaptive algorithm](../../LongTails/Template.lean) at every budget from zero through the cutoff below, on a [valid instance](../../LongTails/Setups/RelativeQuasiStrongRoot.lean) chosen for that algorithm and budget before drawing its seed, where output distance fails integrability or exceeds $\varepsilon$ in expectation.

All parameters are public. On $\mathbb R^d$, $F$ is globally $L$-Lipschitz with $F(z)=0$, $\|x_0-z\|\le R$ and $\langle F(x),x-z\rangle\ge\mu\|x-z\|^2$. Only fixed replies $\|G(x)-F(x)\|\le\alpha\|F(x)\|$ are available at unrestricted points. For $\mu>0$, $0<\alpha<1$, $0<\varepsilon\le R/4$, $L/\mu\ge2^{31}/\alpha^2$, $d\ge2^{39}/\alpha^2$, failure extends through

$$
\left\lfloor\min\left\{\alpha\sqrt{d/2^{37}},(d/2^{19})^{1/3}\right\}\right\rfloor-2
$$

calls, including just zero at the dimension boundary.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Reduction below from [DimensionAdaptiveMintyLowerBound.result](../../LongTails/Theorems/DimensionAdaptiveMintyLowerBound.lean), dbb83b0d, 21 Nov 2026 | $\Omega(\min\{d,(\alpha L/\mu)^2\})$ → $\Omega(\min\{\alpha\sqrt d,d^{1/3}\})$ | Stronger for $d\gg(\alpha L/\mu)^6$ | None after reduction | None | Weaker for $d\ll(\alpha L/\mu)^6$ |
| Special case only, [Vasin–Gasnikov, Thm 4.1, (8)](https://arxiv.org/pdf/2611.38643v1), preprint 28 Nov 2026 | $\Omega(\min\{d,[(1+\alpha)L/((1-\alpha)\mu)]^{\pi/(2(\pi-\arcsin\alpha))}\log(R/\varepsilon)\})$ → $\Omega(\min\{\alpha\sqrt d,d^{1/3}\})$ | Not comparable on quadratics | Span methods → unrestricted algorithms | Span output → arbitrary output | Affinely distorted quadratic gradients suffice there. Lean uses nonlinear fields and loses accuracy dependence. |

The second row inverts the geometric distance factor, padding $2(N+1)$ dimensions for $N$ calls. Its polynomial representation fails for unrestricted probes.

**Reduction check.** The first row is my derivation from the earlier exact-residual construction. Center at $x_0=0$ and translate the [MintyPrefixField](../../LongTails/Proofs/MintyPrefixField.lean) binary roots to independent signs $\pm R/\sqrt m$ in $m=\min\{d,\lfloor(\alpha L/(8\mu))^2\rfloor\}$ coordinates, with scale $s=R/(2\sqrt m)$ and amplitude $a=\mu R/\alpha$. Its Minty field $H$ gives $F=H+\mu(x-z)$ with Lipschitz constant at most $2a/s+\mu\le L$. Return $H+\mu x$ whenever an angle saturates and exact $F$ otherwise. Saturation gives $\|F\|\ge\|H\|=a$ by Minty, covering the omitted $\mu z$. Exposing signs through the first saturation suffices to simulate each reply and costs at most two new signs on average since only one sign can avoid clipping. Pairing opposite unseen tails after $j$ exposures forces conditional mean distance at least $R(1-j/m)$ for each fixed seed, so averaging over seeds proves the bound.

[Lean’s chain](../../LongTails/Proofs/RelativeRootChain.lean) maintains constant displacement while a [separate root direction](../../LongTails/Proofs/RelativeRootField.lean) stays [hidden even for distant probes](../../LongTails/Proofs/RelativeRootOracle.lean), avoiding the prefix construction’s dimension cap. [Finite averaging](../../LongTails/Proofs/RelativeRootHiding.lean) over coordinate injections leaves at least three quarters at distance $R/2$ or more per seed after [rescaling](../../LongTails/Proofs/RelativeRootLowerBound.lean). [Rubinstein, FOCS 2016, §2, Cor. 4.4](https://arxiv.org/pdf/1606.04550v2) gives exponential normalized cube residual hardness but supplies neither this secant embedding nor relative masking.

Search on 12 December 2026 UTC covered Git, arXiv, ICML, ICLR and NeurIPS, including follow-ups and corrections. I found no material companion discrepancy or verified stronger transfer from Brouwer hardness.

## Conclusion

**Yes, the lower bound rules out dimension-free guarantees at large relative errors.**

[Vasin et al., Theorem 16 and Appendix C](https://arxiv.org/pdf/2503.06628v3) (preprint revised 9 December 2025) give two-call extragradient steps with last-iterate distance control. The comparison across error regimes is

$$
\alpha\le c\sqrt{\mu/L}:\ O((L/\mu)\log(R/\varepsilon))
\qquad
\alpha\ge 2^{31/2}\sqrt{\mu/L}:\ \Omega(\min\{\alpha\sqrt d,d^{1/3}\}).
$$

Fix $\alpha=1/2$, $L/\mu=2^{33}$ and $\varepsilon=R/4$. The regularized Minty comparison eventually stops growing, while Lean forces order $d^{1/3}$ calls even for randomized methods. Conversely, taking $d=L/\mu\to\infty$ at that error and accuracy gives a linear lower bound from the comparison against only a cube root here.

The constants leave a wide transition interval. In the hard regime, minimizing reply norm on a radius-$r$ net of the initial ball costs at most $(1+2R/r)^d$ calls by packing, with $r=\varepsilon(1-\alpha)\mu/((1+\alpha)L)$ by the two relative norm bounds. The defensible contribution is the converse at the square-root error scale, with priority supported by the search and sharp dimension dependence still open.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**

**Confidence: medium**
