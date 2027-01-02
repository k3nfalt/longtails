# SampleDependentAsyncLowerBound: novelty assessment

[`result : NonConvergence spec budget`](../../LongTails/Theorems/SampleDependentAsyncLowerBound.lean) says that with $W$ workers whose reply order may depend on the issued samples ([setup](../../LongTails/Setups/SampleDependentAsync.lean)), every measurable randomized server fails to return $X$ with $\mathbb E\|\nabla f(X)\|^2\le\varepsilon^2$ on some admissible instance at every reply count strictly below the budget; no solving algorithm is claimed ([`SampleAsyncBatch`](../../LongTails/Algorithms/SampleAsyncBatch.lean) is only an illustration).

**Setup.** $f:\mathbb R^d\to\mathbb R$ has $L$-Lipschitz gradient and $f(x_0)-\inf f\le\Delta$. The vector oracle is unbiased under fresh IID draws, has variance at most $\sigma^2$ and norm at most $G$ everywhere; it need not be a sample-loss gradient. The cost is the number of completed replies, not elapsed time. A measurable scheduler, which is part of the hard instance, picks the next replying worker after seeing all issued samples, including pending ones. The server may query and output any point.

**Proved necessary budget** (derived from the Lean `budget`; constants $2^{-20}$–$2^{-26}$ suppressed):

$$
N=\Omega\!\left(\frac{\min(L\Delta,G^2)}{\varepsilon^2}\left[W\Bigl(1+\min\Bigl(\frac{\sigma^2}{\varepsilon^2},\frac G\varepsilon\Bigr)\Bigr)+\frac{\min(\sigma^2,G^2)}{\varepsilon^2}\right]\right).
$$

This holds only if $\min(L\Delta,G^2)\ge2^{26}\varepsilon^2$ and $d\ge M(K+2^{31}(B+1)K^3)$, which is polynomial in $N$ and very large. Otherwise the budget is $0$ and nothing is claimed. At $\sigma=0$ it reduces to $\Omega(W\min(L\Delta,G^2)/\varepsilon^2)$.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Serial lower bound: [Arjevani et al., Thm 3](https://arxiv.org/abs/1912.02365) (Math. Program. 2023); bounded-noise version [Jin, arXiv 2608.09004](https://arxiv.org/abs/2608.09004) (Aug 2026 preprint; abstract and Table 1 read only). Special case: it transfers to every $W$ through a first-in-first-out scheduler | $\Omega\bigl(\frac{L\Delta}{\varepsilon^2}(1+\frac{\sigma^2}{\varepsilon^2})\bigr)$ → $N$ | For $G^2\ge L\Delta$: larger by the factor $[W(1+\min(\sigma^2/\varepsilon^2,G/\varepsilon))+\sigma^2/\varepsilon^2]/(1+\sigma^2/\varepsilon^2)$. None at $W=1$ | Serial oracle → $W$ workers with sample-dependent reply order | None (both cover all randomized algorithms, expected criterion) | Norm cap $G$; for $G^2<L\Delta$ ours has $G^2$ in place of $L\Delta$ and can be smaller; much larger dimension |
| Sample-independent order: [Tyurin–Richtárik, Thm 6.4](https://arxiv.org/abs/2305.12387) (NeurIPS 2023), equal fixed times, zero-respecting methods; my conversion at $W$ replies per time unit. Special case: round-robin is one admissible scheduler | $\Omega\bigl(\frac{L\Delta}{\varepsilon^2}(W+\frac{\sigma^2}{\varepsilon^2})\bigr)$ → $N$ | For $G^2\ge L\Delta$: factor $\approx\min(\sigma^2/\varepsilon^2,G/\varepsilon)$ when $W\min(\sigma^2/\varepsilon^2,G/\varepsilon)\ge\sigma^2/\varepsilon^2$. None if $\sigma^2\le\varepsilon^2$ or $\sigma^2/\varepsilon^2\ge WG/\varepsilon$ | Sample-independent times → reply order may depend on samples (listed as future work in their §9) | Zero-respecting → arbitrary measurable randomized servers | Replies, not time; cap $G$; huge $d$ |
| Upper bound (gap check, not a competitor): [Mishchenko et al., Thm 2](https://arxiv.org/abs/2206.07638) (NeurIPS 2022); same order in [Koloskova et al., Eq. (9)](https://arxiv.org/abs/2206.08307) and [Dahan et al., Thm 3.2](https://arxiv.org/abs/2605.02043) (v3, Oct 2026) | $O\bigl(\frac{L\Delta}{\varepsilon^2}[W+\frac{\sigma^2}{\varepsilon^2}+\frac{WG}{\varepsilon}]\bigr)$ versus $N$ | Matches up to constants when $G^2\ge L\Delta$ and $\sigma^2\ge G\varepsilon$. Otherwise a gap remains: $WG/\varepsilon$ versus $W\sigma^2/\varepsilon^2$, and $L\Delta$ versus $G^2$ | None | Upper bound is for a uniformly random iterate with $L,\Delta,\sigma,G$-tuned step | Their statements use sample-loss gradients; the proof of Thm 2 uses only the norm bound and fresh-sample unbiasedness (my reading) |

**Reduction check.** Taking the maximum of the serial and round-robin bounds gives only $\frac{L\Delta}{\varepsilon^2}(W+\frac{\sigma^2}{\varepsilon^2})$. The product $W\cdot\min(\sigma^2/\varepsilon^2,G/\varepsilon)$ needs a new ingredient: rare informative draws (probability $1/H$, magnitude $\propto H\varepsilon\le G$) are also the slow ones, so each new chain link costs about $WH$ replies. Proof ancestry: the probabilistic zero-chain of Arjevani et al. and the repository's hiding machinery ([`AbcNoiseLowerBound`](../../LongTails/Theorems/AbcNoiseLowerBound.lean)); neither supplies the clock accounting or the capped multi-copy construction. Example: $L\Delta=G^2$, $\sigma^2=G\varepsilon$, $W=G/\varepsilon=g$ gives $N\asymp g^4$ against $g^3$ for sample-independent order.

**Search coverage (2027-01-02 UTC).** I read the theorem statements, and the proof of Mishchenko Thm 2, in the arXiv PDFs above, plus [Zhu–Wu, arXiv 2612.47628](https://arxiv.org/abs/2612.47628) (30 Dec 2026; Assumption 2.2 is conditional unbiasedness, so it excludes this scheduler) and Attia et al. 2408.07503 (oblivious delays). Web searches for lower bounds under data-dependent delays found none, and no earlier repository theorem treats asynchronous lower bounds. The theorem entered the repository in commit 555d3c65 (2027-01-02); all cited work predates it. I did not re-derive Jin's or Dahan's proofs, and I did not build the Lean proof or run the axiom audit. The companion note agrees with the Lean budget, but it omits Mishchenko et al. Thm 2, the earliest matching upper bound.

## Conclusion

**Yes: this is a larger necessary budget, showing that sample-dependent reply order is strictly harder than sample-independent order.**

The strongest earlier lower bounds that apply are the serial bound of Arjevani et al. and the round-robin bound of Tyurin–Richtárik. Together they give the first line below; the theorem gives the second (for $G^2\ge L\Delta\ge2^{26}\varepsilon^2$):

$$
\frac{L\Delta}{\varepsilon^2}\Bigl(W+\frac{\sigma^2}{\varepsilon^2}\Bigr)\;\longrightarrow\;\frac{L\Delta}{\varepsilon^2}\Bigl(W+W\min\Bigl(\frac{\sigma^2}{\varepsilon^2},\frac G\varepsilon\Bigr)+\frac{\sigma^2}{\varepsilon^2}\Bigr).
$$

The gain is the middle term. It is a polynomial factor $\min(\sigma^2/\varepsilon^2,G/\varepsilon)$ whenever that quantity is large and $W\min(\sigma^2/\varepsilon^2,G/\varepsilon)\ge\sigma^2/\varepsilon^2$. There is no gain at $W=1$, at $\sigma\le\varepsilon$, or when the variance term dominates.

The term is not an artifact. Asynchronous SGD analyses for data-dependent delays since Mishchenko et al. (2022) carry a penalty $L\Delta WG/\varepsilon^3$, which Dahan et al. (2026) still call only "best-known". For $\sigma^2\ge G\varepsilon$ and $G^2\ge L\Delta$ the new lower bound equals that upper bound up to constants, so the penalty cannot be removed there.

What remains open: for $\sigma^2<G\varepsilon$ the bounds differ ($W\sigma^2/\varepsilon^2$ against $WG/\varepsilon$), and for $G^2<L\Delta$ the lower bound degrades to $G^2/\varepsilon^2$. The result needs a very large dimension, counts replies rather than time, and uses unbiased vectors that are not shown to be sample-loss gradients. I found no earlier lower bound for this model, but the literature is recent and fast-moving, and the upper-bound match rests on my reading of one proof.

The claim that can be made is a first reply-count lower bound for sample-dependent asynchrony, tight in the large-cap, noise-dominated regime.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**. **Confidence: medium**
