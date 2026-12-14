This result is an upper bound for finding stationary points of smooth nonconvex functions when every oracle call returns only \(B\) bits of the local first-order information. The [main theorem](BitBudgetedSmoothNonconvexUpperBound.lean) proves that a deterministic quantized gradient descent returns a point with \(\|\nabla f(\hat x)\|\le\varepsilon\) after at most

\[
\left\lceil\frac{5d}{B}\right\rceil\left\lceil\frac{6L\Delta}{\varepsilon^{2}}\right\rceil
\]

queries, for every dimension \(d\ge1\), every \(B\ge1\) and every \(L\)-smooth \(f\) with \(f(x^0)-\inf f\le\Delta\). Each query names a point \(x\) and a map \(e\) from \((f(x),\nabla f(x))\) to \(B\) bits, and receives \(e(f(x),\nabla f(x))\). The companion [lower bound](BitBudgetedSmoothNonconvexLowerBound.md) shows that every randomized algorithm needs \(\lfloor(1+d/B)L\Delta/(2^{72}\varepsilon^{2})\rfloor\) queries when \(d\gtrsim(L\Delta/\varepsilon^{2})\log d\). In that regime the complexity is

\[
\Theta\!\left(\Big(1+\frac dB\Big)\frac{L\Delta}{\varepsilon^{2}}\right)\ \text{queries}.
\]

The upper bound is elementary; it is included to close the problem. The substantive part of the pair is the lower bound. The point of the algorithm is that it sends only a direction, with \(5d\) bits, and never a magnitude, so there is no logarithmic term in \(1/\varepsilon\) or in the range of the gradient.

## Setup

The setup is [BitBudgetedSmoothNonconvex](../Setups/BitBudgetedSmoothNonconvex.lean). The parameters \(d\), \(B\), \(L\), \(\Delta\), \(\varepsilon\), \(x^0\) are public. An instance is a function \(f:\mathbb R^d\to\mathbb R\) such that

- \(f\) is differentiable and \(\|\nabla f(x)-\nabla f(y)\|\le L\|x-y\|\) for all \(x,y\);
- \(f(x^0)-f(x)\le\Delta\) for all \(x\).

A query is a pair \((x,e)\) with \(x\in\mathbb R^d\) and \(e:\mathbb R\times\mathbb R^d\to\{0,\dots,2^{B}-1\}\) any function; the reply is \(e(f(x),\nabla f(x))\). The cost is the number of queries. Success means that the output map is measurable and \(\mathbb E\|\nabla f(\hat x)\|\le\varepsilon\). Validity requires \(d\ge1\), \(B\ge1\), \(L>0\), \(\Delta>0\), \(\varepsilon>0\). The algorithm is not restricted (`allowedAlgorithm` is not used).

This is the \((L,\Delta)\) class of Carmon, Duchi, Hinder, Sidford ([Lower bounds for finding stationary points I](https://arxiv.org/abs/1710.11606)) with the general binary first-order oracle of Basu, Jiang, Kerger, Molinaro ([arXiv:2308.11153](https://arxiv.org/abs/2308.11153), Definitions 4 and 5), grouped into \(B\)-bit replies. The lower-bound note discusses the provenance of the oracle in detail.

## Algorithm

The algorithm is `quantizedGd` in [QuantizedGd](../Algorithms/QuantizedGd.lean). It is deterministic. One iteration at a point \(x\) with \(g=\nabla f(x)\) uses \(m=\lceil5d/B\rceil\) queries at the same point \(x\).

**Direction code.** The encoder computes \(w=2\sqrt d\,g/\|g\|\) (and \(w=0\) if \(g=0\)), and rounds every coordinate: \(a_i=\lfloor|w_i|+\tfrac12\rfloor\) with the sign of \(g_i\). The integer vector \(k_i=\pm a_i\) satisfies \(|k_i-w_i|\le\tfrac12\), hence

\[
\langle g,k\rangle\ \ge\ \tfrac32\sqrt d\,\|g\|,\qquad \|k\|\le\tfrac52\sqrt d,\qquad \sum_i a_i\le\tfrac52 d .
\]

So \(k\) makes an angle with \(g\) of cosine at least \(3/5\), in every dimension.

**Packing.** The pair (code, flag), where the flag is the bit \([\|g\|\le\varepsilon]\), is one of at most \(2^{5d}\) values: the number of sign-and-magnitude vectors with \(\sum_i a_i\le\lfloor5d/2\rfloor\) is at most \(2^{2d+\lfloor5d/2\rfloor}\) (`small_card`; a weight count with \(\sum_{a\ge0}2^{-a}\le2\)). Since \(2^{5d}\le(2^{B})^{m}\), there is an injection of these values into words of \(m\) symbols of \(B\) bits. The algorithm fixes one such injection and its inverse (`packing`, chosen by `Classical.epsilon`; a unary code for the magnitudes would be an explicit choice). The \(j\)-th query at \(x\) asks for the \(j\)-th symbol of the word.

**Step.** The flag bit is part of the packed word, so it costs no extra query. After \(m\) replies the algorithm decodes \(k\) and the flag. If the flag is set it keeps \(x\). Otherwise

\[
x^{+}=x-\eta\,k,\qquad \eta=\frac{6\varepsilon}{25\,L\sqrt d}.
\]

**Output.** The current point after \(\lceil6L\Delta/\varepsilon^{2}\rceil\) iterations. Because a point with \(\|\nabla f(x)\|\le\varepsilon\) is never left, no output selection or randomization is needed.

The algorithm uses the gradient part of the local information only, and the same family of encoders at every step. It knows \(L\), \(\varepsilon\), \(d\), \(B\), \(\Delta\) and \(x^0\).

## Guarantee and proof

The proof is in [BitBudgetQuantizedGd](../Proofs/BitBudgetQuantizedGd.lean).

1. `quantize_facts` proves the three displayed properties of the code.
2. `block_run` and `outer_run` show that the actual execution, with every one of the \(m\lceil6L\Delta/\varepsilon^{2}\rceil\) oracle calls counted, computes the iteration \(x\mapsto x^{+}\) exactly \(\lceil6L\Delta/\varepsilon^{2}\rceil\) times. This uses the decoding identity for the packing (`packing_spec`).
3. `step_descent`: if \(\|\nabla f(x)\|>\varepsilon\), the \(L\)-smoothness inequality gives
\[
f(x^{+})\le f(x)-\eta\langle g,k\rangle+\tfrac L2\eta^{2}\|k\|^{2}\le f(x)-\frac{9}{25}\frac{\varepsilon\|g\|}{L}+\frac{9}{50}\frac{\varepsilon^{2}}{L}\le f(x)-\frac{9}{50}\frac{\varepsilon^{2}}{L}.
\]
4. `final_small`: if the output had \(\|\nabla f\|>\varepsilon\), then no iterate was frozen, every step decreased \(f\) by \(\tfrac{9}{50}\varepsilon^{2}/L\), and \(K\ge6L\Delta/\varepsilon^{2}\) steps would decrease \(f\) by \(\tfrac{27}{25}\Delta>\Delta\).

The output does not depend on any randomness, so the expected-accuracy criterion of the setup holds with \(\|\nabla f(\hat x)\|\le\varepsilon\) pointwise.

## What is new and what is known

Quantized and compressed gradient methods are classical; see for example Mayekar and Tyagi ([RATQ](https://arxiv.org/abs/1908.08200)) for adaptive quantizers of stochastic gradients and Lin, Kostina, Hassibi ([Differentially quantized gradient methods](https://arxiv.org/abs/2002.02508)) for rate-limited gradient descent on strongly convex functions. The statement here is not claimed as a new technique. Its role is to match the lower bound:

- the bit cost per iteration is \(5d\) with no dependence on \(\varepsilon\), \(L\), \(\Delta\) or the size of the gradient, because only a direction with constant angle is sent and the step length is fixed in advance;
- the stopping test costs one bit per iteration, which makes the method deterministic with a last-iterate guarantee;
- the count is in oracle calls of the template, for every \(B\ge1\): \(\lceil5d/B\rceil\) calls per iteration.

For \(B\ge5d\) the budget is \(\lceil6L\Delta/\varepsilon^{2}\rceil\), the rate of gradient descent with full gradients. For \(B=1\) it is \(5d\lceil6L\Delta/\varepsilon^{2}\rceil\) binary queries.

## Limitations

- The matching lower bound holds only for \(d\ge1024\,T(\lfloor\log_2d\rfloor+2)\) with \(T=\lfloor L\Delta/(2^{65}\varepsilon^{2})\rfloor\), and \(L\Delta\ge2^{72}\varepsilon^{2}\). Outside this regime the upper bound still holds, but its optimality is not known.
- The constants of the two bounds are far apart (\(30\) against \(2^{-72}\)).
- Exact gradients, a single oracle, and free transmission of the query point. Noise and downlink cost are not covered.
- The packing is defined by a choice principle and is not an explicit code. An explicit code with the same length exists (sign bit and unary magnitude per coordinate), but is not formalized.
- The algorithm needs \(L\) and \(\varepsilon\) for the step size, and \(\Delta\) only for the number of iterations.

## Scope requirements

- *Almost tight upper and lower bounds in terms of `Template` and `TemplateLowerBound`.* This theorem is `Convergence` on the base spec; the [lower bound](BitBudgetedSmoothNonconvexLowerBound.lean) is `NonConvergence` on the high-dimensional restriction of the same spec. On that restriction the ratio of the budgets is at most \(31\cdot2^{73}\).
- *Practical and new setup.* Bit-limited access to exact gradients; an established oracle model on a problem class where it had not been studied.
- *Level of the result.* This theorem is the elementary half of the pair and is not claimed as a new technique. Its contribution is that it matches the lower bound up to a universal constant, with no logarithmic factor, for every \(B\ge1\). The significance of the pair, and what is not claimed, is stated in the [lower-bound note](BitBudgetedSmoothNonconvexLowerBound.md).

## Files

- Setup: [BitBudgetedSmoothNonconvex](../Setups/BitBudgetedSmoothNonconvex.lean).
- Algorithm: [QuantizedGd](../Algorithms/QuantizedGd.lean).
- Proofs: [BitBudgetQuantizedGd](../Proofs/BitBudgetQuantizedGd.lean).
- Theorem: [BitBudgetedSmoothNonconvexUpperBound](BitBudgetedSmoothNonconvexUpperBound.lean).
