# Novelty assessment: BitBudgetedSmoothNonconvexUpperBound

The [theorem](../../LongTails/Theorems/BitBudgetedSmoothNonconvexUpperBound.lean) proves the following. Take any differentiable \(L\)-smooth \(f:\mathbb R^d\to\mathbb R\) with \(f(x^0)-\inf f\le\Delta\), accessed through the [setup](../../LongTails/Setups/BitBudgetedSmoothNonconvex.lean)'s oracle. Each query names a point \(x\) and an arbitrary encoder, and the reply is \(B\) bits of \((f(x),\nabla f(x))\). The deterministic [quantized GD](../../LongTails/Algorithms/QuantizedGd.lean) then returns a last iterate with \(\|\nabla f(\hat x)\|\le\varepsilon\) after \(\lceil 5d/B\rceil\lceil 6L\Delta/\varepsilon^2\rceil\) queries.

**Complexity.** For every \(d,B\ge1\) and \(L,\Delta,\varepsilon>0\):
\[
O\!\Big(\big(1+\tfrac dB\big)\big(1+\tfrac{L\Delta}{\varepsilon^2}\big)\Big)\ \text{$B$-bit queries.}
\]
Here \(d\) is the dimension, \(B\) the bits per reply, \(L\) the gradient-Lipschitz constant, \(\Delta\) the initial gap, and \(\varepsilon\) the target gradient norm. The bound has no logarithmic factor.

**Mechanism.** Each step sends a constant-angle direction code (\(\le 5d\) bits) plus a stop bit \([\|\nabla f\|\le\varepsilon]\). The step is fixed at \(\eta=6\varepsilon/(25L\sqrt d)\) along an integer vector of norm \(\le\tfrac52\sqrt d\), so it is a normalized step of length \(\Theta(\varepsilon/L)\).

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Standard reduction (folklore; no single source): normalized GD whose direction comes from a ½-net of \(S^{d-1}\) of size \(5^d\) ([Vershynin, *HDP*, Cor. 4.2.13](https://www.math.uci.edu/~rvershyn/papers/HDP-book/HDP-book.pdf)), plus one stop bit. Derived below; same oracle and same criterion. | \(\lceil(d\log_2 5+1)/B\rceil\lceil 128L\Delta/(49\varepsilon^2)\rceil\) → \(\lceil5d/B\rceil\lceil6L\Delta/\varepsilon^2\rceil\) | None: same order. The constants are slightly worse here. | None | None. Both are deterministic, last-iterate, and need \(L,\varepsilon,\Delta\). | The theorem uses an explicit lattice code. Its packing is chosen by `Classical.epsilon`, which matters only for formalization. |
| Deterministic signGD ([Bernstein et al., ICML 2018](https://arxiv.org/abs/1802.04434), Thm. 1 mechanism with σ=0) plus a stop bit. Same oracle. Euclidean \(L\)-smoothness gives \(\vec L=L\mathbf 1\), so \(\|\vec L\|_1=dL\). | \(\lceil(d+1)/B\rceil\lceil 2dL\Delta/\varepsilon^2\rceil\) → \(\lceil5d/B\rceil\lceil6L\Delta/\varepsilon^2\rceil\) | Factor \(\Theta(d)\) when \(L\Delta\ge\varepsilon^2\). | None | None | None. signGD uses \(d\) rather than \(5d\) bits per step but needs \(d\) times more steps. |
| Comparison-NGD ([Zhang–Li, arXiv:2405.11454 v1](https://arxiv.org/abs/2405.11454v1), Thm. 4; v3 retitled, to appear at ICML 2026). **Not comparable:** different oracle. | \(O(nL\Delta\log n/\varepsilon^2)\) 1-bit comparisons of \(f\) at two points → \(O((1+d/B)(1+L\Delta/\varepsilon^2))\) single-point \(B\)-bit replies | Not comparable. Neither oracle simulates the other. | Not comparable | Zhang–Li output a random iterate with probability ≥ 2/3; this theorem gives a deterministic last iterate. | Zhang–Li use a weaker, zeroth-order oracle. |

**Standard-reduction check.** Let \(u\) be a net point with \(\|u-\nabla f/\|\nabla f\|\|\le\tfrac12\). Then \(\langle u,\nabla f\rangle\ge\tfrac78\|\nabla f\|\). Take \(x^+=x-\tfrac{7\varepsilon}{8L}u\). The descent lemma gives \(f(x^+)\le f(x)-\tfrac{49}{128}\varepsilon^2/L\) whenever \(\|\nabla f\|>\varepsilon\). A stop bit freezes the iterate at the first point with \(\|\nabla f\|\le\varepsilon\).

This is the row-1 bound. It uses only the descent lemma and a sphere-covering count. The theorem's integer code with \(\sum_i|k_i|\le\tfrac52 d\) replaces the net with an explicit lattice code. No new mechanism is needed.

**Proof ancestry.** Comparison-NGD uses the same pattern: estimate the normalized gradient to constant angle, then take normalized steps of length \(\Theta(\varepsilon/L)\). In that paper the hard part is estimating the direction from comparisons. Here the direction is sent directly.

**Repository context.** The companion [lower bound](../../LongTails/Theorems/BitBudgetedSmoothNonconvexLowerBound.lean) gives \(\Omega((1+d/B)L\Delta/\varepsilon^2)\) for \(d\gtrsim(L\Delta/\varepsilon^2)\log d\) and \(L\Delta\ge2^{72}\varepsilon^2\). In that regime this upper bound is optimal up to a universal constant, though the budget ratio is at most \(31\cdot2^{73}\). In lower dimension, optimality is open.

**Search coverage.** The search was run on 2026‑12‑02. It covered:
- arXiv and the web, for bit-limited and quantized first-order methods (nonconvex), comparison oracles, and sphere-quantized GD;
- the companion note's citations (Basu et al. 2308.11153; Mayekar–Tyagi; Acharya et al.; Kim 2606.00703; Huang et al. 2022).

Gaps:
- [Lin–Kostina–Hassibi](https://arxiv.org/abs/2002.02508) (IEEE T‑IT 2022) was only partly read. Its main theorems are strongly convex, and no nonconvex result was seen.
- Zhang–Li Thm. 4 was checked through a partial read and a summary of the full text, not verbatim.
- No source states this exact theorem for the \(B\)-bit first-order oracle.

The companion note itself calls the result elementary. That is consistent with this assessment. The note's claim of a new, tight setup belongs to the lower-bound pair, not to this theorem.

**Conclusion**

**No: this is a routine upper bound in a newly posed oracle model, not a complexity or scope improvement over standard methods.**

The direct baseline is normalized gradient descent, with directions taken from a constant-angle sphere net and one stop bit. Under the same \(B\)-bit oracle it gives the same order:

| Method | \(B\)-bit queries |
|---|---|
| Sphere-net normalized GD (standard reduction) | \(\lceil(2.33d+1)/B\rceil\lceil2.62L\Delta/\varepsilon^2\rceil\) |
| This theorem | \(\lceil5d/B\rceil\lceil6L\Delta/\varepsilon^2\rceil\) |

Deterministic signGD is a factor \(d\) worse, so the theorem does beat that naive bit-efficient method. That gain comes from the well-known angle argument, not from new analysis.

The comparison establishes that no better rate is proved. Separately, the literature search found no paper stating this bound for this exact oracle. Priority is therefore uncheckable but immaterial, because the bound follows in a few lines from the descent lemma and a covering count.

The contribution that can be claimed is a formal, log-free, deterministic last-iterate upper bound. It serves as the matching half of the repository's lower bound, and any substantive novelty of the pair rests on that lower bound.

**Verdict: ALREADY KNOWN OR STANDARD COROLLARY**
**Confidence: high**
