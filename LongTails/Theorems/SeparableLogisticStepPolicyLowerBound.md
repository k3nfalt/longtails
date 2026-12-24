# No GD step policy reaches logistic loss $\varepsilon$ before about $\min\big(d,\kappa,(\kappa\log^2M)^{1/3}\big)$ calls

**Setup.** Same as the [upper bound](SeparableLogisticNormalizedStep.md). GD starts at zero and follows $w_{t+1}=w_t-\eta_t\nabla F(w_t)$, where $\eta_t$ is an arbitrary real function of the parameters and of the gradient and loss history. Negative steps and decoding policies are allowed. [Theorem](SeparableLogisticStepPolicyLowerBound.lean) · [Setup](../Setups/SeparableLogisticStepPolicy.lean) · [Hard instance](../Proofs/SeparableLogisticTelescopingChain.lean)

**Result.** Let $\kappa=(R/\gamma)^2$, $M=\min(n,\lfloor1/(4\varepsilon)\rfloor)$ and $q=\max\big(1,\lfloor(\kappa/(2\log M))^{1/3}\rfloor\big)$. For every valid parameter and every step policy, every call count below

$$\min\Big(d,\ \max\Big(\min\big(\big\lfloor\tfrac{\kappa}{5q^2}\big\rfloor,\ \big\lceil q\log(1+\tfrac Mq)\big\rceil-1\big),\ \min\big(\lfloor\kappa\rfloor-2,\ \log_{\lceil\kappa\rceil+1}M\big)\Big)\Big)$$

fails on some dataset with exactly these $(n,d,R,\gamma)$. The last logarithm is an integer logarithm. The dataset depends on the policy only through the call count.

**Reading the first branch.**

| regime | $q$ | first branch |
|---|---|---|
| $\log M>\kappa/16$ | $1$ | $=\min(\lfloor\kappa/5\rfloor,\lceil\log(1+M)\rceil-1)$ |
| $\log M\le\kappa/16$ and $M\ge\kappa^{2/3}$ | between $\tfrac12(\kappa/(2\log M))^{1/3}$ and $(\kappa/(2\log M))^{1/3}$ | $\ge(\kappa\log^2M)^{1/3}/6-1$ |
| $M<\kappa^{2/3}$ | as defined | $\ge\min\big(\lfloor\kappa/(5q^2)\rfloor,\ \min(M,q)\log2-1\big)$ |

At polynomial $M=\kappa^{a}$, $a\ge2/3$, this is $\Omega(\kappa^{1/3}\log^{2/3}\kappa)$.

**Second branch.** When $d\ge\kappa$ and $M\ge(\kappa+2)^{\kappa}$ it gives $\lfloor\kappa\rfloor-2\le T^\star\le\lfloor\kappa\rfloor+1$ with the [upper bound](SeparableLogisticNormalizedStep.md): the constant is exact and the additive gap is 3 calls.

**Hard instance.** Fix integers $S_0>S_1>\cdots>S_k>S_{k+1}=0$, put $m_j=S_j-S_{j+1}$ and $g=\gamma\sqrt{k+1}$, and use coordinates $e_0,\ldots,e_k$.
- Chain rows $z_j=\dfrac{g}{m_j}\big(S_je_j-S_{j+1}e_{j+1}\big)$ for $0\le j\le k$, with multiplicity $c\,m_j$.
- Padding rows $Re_0$ fill the remaining $n-cS_0\in[1,S_0]$ indices.

Its properties:
1. **Telescoping.** $\sum_{j\ge t}c\,m_jz_j=c\,g\,S_te_t$. So every column $m\ge1$ of the rows sums to zero. If $w\in V_t=\mathrm{span}(e_0,\ldots,e_{t-1})$, the rows outside $V_t$ have margin $0$ and weight $\sigma(0)=1/2$, and $\nabla F(w)\in V_{t+1}$. Every step policy keeps $w_t\in V_t$.
2. **Loss.** On $V_k$ the $c\,m_k\ge c$ rows of level $k$ have margin $0$, so $F\ge c\log2/n\ge\log2/(2S_0)$.
3. **Exact margin.** $u=\mathbf 1/\sqrt{k+1}$ gives every chain row margin $g/\sqrt{k+1}=\gamma$. The weights $p_j=m_j\sum_{i\le j}1/S_i$ give $\sum_jp_jz_j=g\mathbf 1$, which certifies that no direction does better.
4. **Radius.** $\|z_j\|\le R$ is $(k+1)(S_j^2+S_{j+1}^2)\le\kappa\,m_j^2$.

Two choices of $(S_j)$ are used with $k=b$:
- **Greedy.** $m_k=1$ and $m_j=\lceil S_{j+1}/q\rceil$. Then $S_j^2+S_{j+1}^2\le5q^2m_j^2$ and $S_0+q\le q(1+1/q)^{k+1}\le qe^{(k+1)/q}$. This needs $5q^2(b+1)\le\kappa$ and $b+1<q\log(1+M/q)$: the first branch.
- **Geometric.** $S_j=r^{k-j}$ with $r=\lceil\kappa\rceil+1$: the second branch.

**The family cannot give more.** For any such chain, the radius condition gives $m_j/S_j\ge\sqrt{(k+1)/\kappa}$, and $\sum_jm_j/S_j\le1+\log S_0\le1+\log n$. Hence $k+1\le(\kappa(1+\log n)^2)^{1/3}$. This remark is not formalized.

**Relation to prior work.**
- Zhang–Wu–Lin–Bartlett ([arXiv 2504.04105v2](https://arxiv.org/abs/2504.04105), Thm 3.2/Thm 8) prove $\Omega(\min(\kappa,\log n))$ with the ratio-2 chain, the case $q=1$. The greedy multiplicities improve this to $(\kappa\log^2M)^{1/3}$ whenever $\log M<\kappa$.
- Kornowski–Shamir ([COLT 2025, arXiv 2412.06990](https://arxiv.org/abs/2412.06990), Thm 5.1) prove $\tilde\Omega(\kappa^{1/3})$ for all two-sided matrix–vector algorithms when $n\gtrsim T^2\log T$. It covers GD. The bound here is larger by a logarithmic factor at polynomial $n$ and grows with $n$, but it holds only for GD step policies. Their Thm 4.1 ($\kappa-1$ for one-sided algorithms) does not apply to GD.

**Limitations.**
- With the upper bound $\lfloor\kappa\rfloor+1$, the two bounds agree up to logarithmic factors only when $d\ge\kappa/\mathrm{polylog}\,\kappa$ and $\log M\ge\kappa/\mathrm{polylog}\,\kappa$.
- At polynomial $M$ the gap is $\kappa^{2/3}$ up to logarithms. Whether a GD step policy beats $\kappa$ there, or a different hard instance reaches $\kappa$, is open. By the remark above, no chain of this kind can close it.
- The bound uses $M=\min(n,\lfloor1/(4\varepsilon)\rfloor)$: for $\varepsilon\gg1/n$ it is limited by $1/\varepsilon$.
