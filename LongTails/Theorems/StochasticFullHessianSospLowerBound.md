# The dimension cost of finding a second-order stationary point

Even an oracle that returns an entire stochastic Hessian together with the value and gradient needs **logarithmically many calls in the dimension**. This cost can recur at every saddle. In a regime where gradient and Hessian noise are balanced, the resulting lower bound matches the full cost of finding a second-order stationary point up to universal constants.

[Lean theorem](StochasticFullHessianSospLowerBound.lean) · [Single setup](../Setups/StochasticFullHessianSosp.lean) · [Hard family](../Proofs/CurvatureFamily.lean) · [Oracle and execution](../Proofs/CurvatureExecution.lean)

## Problem and lower bound

Let \(f\colon\mathbb R^d\to\mathbb R\) be twice continuously differentiable with \(L\)-Lipschitz gradient, \(\rho\)-Lipschitz Hessian in operator norm and \(f(0)-\inf f\le\Delta\). A query at any \(x\) costs one call and returns
\[
  (F(x,\xi),\nabla F(x,\xi),\nabla^2 F(x,\xi))
\]
for a fresh IID draw. Each sample is a single twice continuously differentiable scalar loss. The jointly measurable reply is integrable with mean equal to the corresponding triple for \(f\). At every point,
\[
 \mathbb E\|\nabla F-\nabla f\|^2\le\sigma^2,\qquad
 \mathbb E\|\nabla^2 F-\nabla^2 f\|_{\rm op}^2\le\tau^2.
\]
The seed stays private to the oracle. There is no reuse, sample index selection, uniform sample smoothness bound, or prescribed value variance. The algorithm sees all numerical parameters, may randomize, and may return any point. For a measurable output \(X\), success requires
\[
 \Pr\{\|\nabla f(X)\|\le\varepsilon,\quad
       \nabla^2 f(X)\succeq-\gamma I\}\ge 1-\delta,
 \quad
 \gamma=\sqrt{\rho\varepsilon}.
\]
Probability includes both the algorithm's seed and the fresh draws. All calls count, including calls in failed runs and individual samples in batches.

Write
\[
 D=\frac{\Delta\gamma}{\varepsilon^2},\qquad
 A=\frac{\sigma}{\varepsilon},\qquad H=\frac{\tau}{\gamma},\qquad b=\min\{A,H\}.
\]
For positive \(\rho,\varepsilon,\Delta\), \(0<\delta\le1/2\), \(L\ge2^{130}\gamma\), \(D\ge2^{389}\), \(b\ge2^{191}\) and integer \(d\ge D^5 b^3\), the necessary call budget is at least
\[
  \left\lfloor\frac{D b^2\log d}{2^{780}}\right\rfloor+1.
\]
For every smaller cap, including zero, every algorithm fails on some admissible fixed instance. It may depend on the algorithm and cap and is chosen before either source of randomness is realized. The proof uses the actual template execution. The finite-support witnesses suffice for the general IID setup.

These are sufficient high-dimensional and large-scale conditions. The constants come from conservative derivative and localization estimates and are extremely large. The regime is nonempty even along sequences with \(A=H\). For example, set \(\rho=\varepsilon=1\), choose any allowed \(D,b\), take \(\Delta=D,\sigma=\tau=b,L=2^{130}\), and round the dimension requirement upward. With fixed positive smoothness, gap and noise parameters the size conditions also hold at sufficiently small accuracy tolerance with polynomially growing dimension. The proof gives no sharp dimension threshold.

The common-loss requirement is natural when automatic differentiation is applied to a randomly drawn training example. For example, a random bounded feature \(z\) and response \(y\) can give a periodic loss \(1-\cos(z^\top x-y)\) plus a deterministic quadratic regularizer \(\lambda\|x\|^2/2\). With \(\|z\|\le R\) and \(\lambda\ge0\), one can take \(L=R^2+\lambda,\rho=R^3,\Delta=2,\sigma=2R,\tau=2R^2\). Nonorthogonal features couple coordinates. The lower bound uses a different nonlinear family, with interacting consecutive coordinates and a radial cutoff.

## What was known

* [Arjevani et al., COLT 2020](https://proceedings.mlr.press/v125/arjevani20a.html), [§2, Theorems 5 and 6, Appendix F.2](https://arxiv.org/pdf/2006.13476v1), use unbiased derivative estimators with the same operator-norm second moment for Hessians. Their oracle permits separately specified estimators. Their curvature lower bound \(\Omega(DH^2)\) for order two addresses the weaker task of small negative curvature, but assumes zero-respecting algorithms. It gives no growing dimension factor. The upper analysis already pays a logarithm in dimension. In (65)–(67), substituting \(\gamma^2=\rho\varepsilon\) gives expected work of order at most \(D(H^2\log d+AH\sqrt{\log d})\) in the present large-noise range. One joint reply can simulate either derivative call. That cost comparison alone does not provide a fixed-cap, tunable-confidence guarantee.
* [Wu et al., September 2026 preprint, v2](https://arxiv.org/pdf/2609.28238v2), Definition 3.2 and Theorem 3.4, study a common random loss, arbitrary randomized queries, and joint full replies. They also require an almost-sure Hessian error bound, samplewise Lipschitz Hessians and bounded value variance. They establish the polynomial tolerance exponents up to logarithms at fixed scales and with a polynomial dimension envelope. Theorem F.2, (F.9)–(F.11), gives a curvature cost proportional to \(D H^2\) divided by a squared logarithmic block width when their effective Hessian scale is identified with \(\tau\). Writing their block width as \(w\), condition (F.10) includes \(\tau\gamma\sqrt{w}\le c\rho\sigma\) under this identification. It requires \(H\sqrt w\le c A\), which fails for bounded \(A/H\) and growing \(w\). Padding a valid instance preserves its cost. Lemma F.1 already accounts for sequential information acquisition. The question here is how much the cost must rise as the ambient dimension grows with the other scales fixed.
* The [variance-only gradient lower bound](VarianceOnlySospLowerBound.md) in this library supplies the deterministic saddle geometry. Its dimension-linear hardness uses the absence of Hessian queries. Returning the true Hessian at a frontier saddle would expose the escape direction immediately. Results for [reusable samples](https://arxiv.org/pdf/2610.16832v2) also involve a different oracle.

The new claim is the **product** \(D b^2\log d\) for unrestricted randomized full second-order queries from one common random loss. Neither a single difficult eigenvector estimate nor a dimension-free sequential lower bound implies this product. A single matrix-estimation example also has to contend with arbitrarily large queries, off-center gradients and the scalar values. The construction below hides the entire reply simultaneously.

## How the hard instance works

In normalized coordinates, take \(K=\lfloor D/2^{388}\rfloor\) stages and \(m=\lfloor\log_2(d)/20\rfloor\). At each stage choose an independent uniform secret label from \(M=2^{16m}\) possibilities. The label selects one progress axis and one escape axis in two disjoint blocks. The population objective is the [escape chain](../Proofs/EscapeChainFunction.lean). A link vanishes near zero escape projection. The gate for the next stage depends on the current progress projection. Each saddle term has the form
\[
   G_j(x) W_j(x) S(x_{j,a_j}).
\]
Here \(G_j\) depends on the preceding progress coordinate, \(W_j\) cuts off the squared norm remaining after the preceding axes are removed, and \(S\) is a smooth compactly supported negative quadratic near zero. The whole chain is cut off outside a ball of radius proportional to \(\sqrt K\), with a public quadratic regularizer. The [geometric certificate](../Proofs/EscapeChainCertificate.lean) rules out success with a clean last stage. The [scaling proof](../Proofs/CurvatureInstance.lean) transfers this fact and the global regularity and gap bounds to the stated parameters.

For each call draw independent fair signs \(s_i\), and independently draw \(Z\) equal to \(B=\lfloor b^2/2^{380}\rfloor\) with probability \(1/B\) and zero otherwise. Use the same signs and multiplier at all stages of that sample. Replace the scalar profile at stage \(j\) by
\[
  Z s_{a_j}\sum_{i=1}^{M}s_i S(x_{j,i}).
\]
Sign orthogonality gives the original profile in expectation. This identity holds for functions, so differentiation of the finite average recovers both derivatives. The Lean definition adds the difference between this random profile and the original profile to the population loss. On the window's support, the squared coordinates in the entire escape block sum to at most 16. The estimates \(|S(t)|\le2t^2\), \(|S'(t)|\le36|t|\) and bounded \(S''\) control the signed sum, its gradient norm, and its **operator** Hessian norm without an \(M\) factor. At most 45 windows with open preceding gates can contribute. Since \(\mathbb E(Z+1)^2\le4B\), the [block estimates](../Proofs/CurvatureBlock.lean) and [moment proof](../Proofs/CurvatureModel.lean) meet both variance budgets. This explains the minimum in \(b\). A sample Hessian deviation can scale as \(B\gamma\), so a uniform bound of order \(\tau\) is not claimed.

Fix the private seed and the whole draw sequence for counting. Call a stage premature until the number of earlier nonzero multipliers reaches \((j+1)m\), indexing stages from zero. A hit is a query or output with normalized norm at most \(2\,\mathrm{radius}(K)=2^{131}\sqrt{K+1}\) and absolute projection above \(1/128\) on either selected axis. Compare two labelings differing at just one premature stage. Suppose both runs have avoided premature hits so far and their current probes coincide and also avoid premature hits. Inside the cutoff ball all later gates are closed, and the link at the differing stage vanishes. The sample profile there can depend on that label through only one sign, and only on nonzero draws after the preceding stage ceases to be premature. Outside the ball both replies come from the same public quadratic. These identities hold on a neighborhood, so [the same concealment](../Proofs/CurvatureExposure.lean) holds for exact real values and both derivatives.

For any fixed other labels, there are at most \(2^m\) possible states before that hit at a given time. Each state can hit only \(O(K)\) labels by the norm bound. The [counting lemma](../Proofs/CurvatureBits.lean) sums over label positions and times, including the returned point. At the allowed cap the fraction of successful labels is at most \(1/8\) whenever fewer than \(Km\) nonzero draws occur. The expected number of such draws is at most \(Km/8\). [Integrating](../Proofs/CurvatureProbability.lean) gives average success at most \(1/4\), contradicting uniform success at least \(1/2\). The [tuning inequalities](../Proofs/CurvatureTuning.lean) count every draw.

## Matching regime and limitations

Here is a fixed-cap upper comparison in the same setup. This argument is for context. Only the lower bound is formalized. A robust batched cubic method needs
\[
 O\!\left(D\left[A^2\log(D/\delta)+H^2\log(dD/\delta)\right]\right)
\]
joint calls in the stated range. To see this, allow \(T=\lfloor256D\rfloor+1\) steps. At each step estimate the gradient and Hessian to errors \(\varepsilon/512\) and \(\gamma/512\) with conditional failure probability at most \(\delta/T\) in total.

* For the gradient, average independent groups of \(O(A^2)\) samples and take \(O(\log(T/\delta))\) groups. Each average falls within one third of the target radius with probability at least \(7/8\) by the second moment bound with sufficiently large constants. Choose a center with more than half its neighbors within twice that radius. A majority of good groups ensures such a center exists and has the requested accuracy. The binomial tail controls failure.
* For the Hessian, the same majority rule on \(O(\log(T/\delta))\) single samples gives a pilot within \(12\tau\) in operator norm, using radius \(4\tau\). Conditional on a good pilot, the fresh Hessian minus the pilot has second moment at most \(290\tau^2\). Clip this difference radially in operator norm at \(R_c=2^{20}\tau^2/\gamma\), average and add the pilot back. Clipping bias is at most \(290\tau^2/R_c\). Centered clipped matrices have norm at most \(2R_c\) and matrix variance per draw at most \(290\tau^2\). Applying [Tropp, Theorem 1.4](https://arxiv.org/pdf/1004.4389) to both signs gives error around the clipped mean at most \(\gamma/1024\) with \(O(H^2\log(dT/\delta))\) calls. Allocate failure probability \(\delta/(3T)\) to each of the three estimates. Use a fixed fallback on failed majority tests.

With estimates \(g,J\), globally minimize \(g^\top s+s^\top Js/2+\rho\|s\|^3/3\). For \(t=\|s\|\), optimality gives \(g+Js+\rho t s=0\) and \(J+\rho t I\succeq0\). Indeed, reflecting \(s\) across any unit normal \(u\) changes the model by \(2(u^\top s)^2 u^\top(J+\rho tI)u\). Use continuity for orthogonal normals and the second-order condition for \(s=0\). The model value is thus at most \(-\rho t^3/6\). A measurable minimizer can be chosen by the compact-valued measurable selection theorem since the continuous coercive model has a closed minimizer graph with compact sections.

If \(t\le\gamma/(4\rho)\), return the new point. Taylor bounds give gradient norm at most \(\varepsilon/512+\gamma t/512+3\rho t^2/2\) and minimum Hessian eigenvalue at least \(-\gamma/512-2\rho t\). Otherwise the objective decreases by at least \(\rho t^3/3-\varepsilon t/512-\gamma t^2/1024\ge\rho t^3/4>\varepsilon^2/(256\gamma)\). Thus on the joint good event a small step occurs within the cap. On exhaustion return the final point. The total cost includes the pilots and all batches, and a union bound gives confidence \(1-\delta\).

Consequently, when \(A\) and \(H\) are within constant factors and \(\log(1/\delta)=O(\log d)\), both bounds have order \(DH^2\log d\). At fixed admissible scales the logarithmic dimension dependence is unavoidable. For fixed positive noise and smoothness scales with \(\varepsilon\to0\) and polynomial dimension, the new curvature term is of order \(\varepsilon^{-5/2}\log d\), and the known first-order term of order \(\varepsilon^{-3}\) up to logarithms can dominate. This theorem does not settle the full noise tradeoff, the small-dimensional regime, separate accuracy tolerances, or optimal confidence dependence.
