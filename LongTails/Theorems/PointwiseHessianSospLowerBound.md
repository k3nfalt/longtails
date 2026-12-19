# Why relative smoothness forces a separate saddle-escape cost

[Lower theorem](PointwiseHessianSospLowerBound.lean) · [Shared setup](../Setups/PointwiseHessianSosp.lean) · [Hard instance](../Proofs/PointwiseSospInstance.lean) · [Matching upper theorem](PointwiseHessianSosp.lean) · [Algorithm](../Algorithms/PointwiseHessianSosp.lean)

The curvature term \(\Delta L_1/\delta\) in the pointwise third-derivative model is necessary. The construction works even at \(L_0=0\), where a nonzero third derivative at **any** stationary point would invalidate the instance. The central step is to build a chain with hidden negative curvature and simultaneous cancellation of the whole third derivative near every critical point, including those with inactive links surrounded by active coordinates.

## Exact claim

A call at \(x\in\mathbb R^d\) gives \((f(x),\nabla f(x),\nabla^2 f(x))\) exactly. The public parameters have \(L_0,L_1\ge0\), \(L_0+L_1>0\), \(\Delta,\varepsilon,\delta>0\). We require \(f\in C^3\) and, for all \(x\),
\[
 f(0)-f(x)\le\Delta,\qquad
 \|D^2\nabla f(x)\|_{\rm op}\le L_0+L_1\|\nabla f(x)\|.
\]
There is no uniform gradient or Hessian bound. The two expected errors for a single output \(X\) are \(\mathbb E\|\nabla f(X)\|\) and \(\mathbb E[(-\lambda_{\min}(\nabla^2 f(X)))_+]\), with targets \(\varepsilon,\delta\) respectively. Success includes measurability of the output and integrability of both errors under the product seed law. The class includes general nonlinear interacting objectives. For example, a dense invertible linear change of variables applied to sums of cosines and hyperbolic cosines gives the pure relative family in the [upper note](PointwiseHessianSosp.md).

Let
\[
 B=L_0+\sqrt{L_1}\delta,\qquad
 S=\Delta\max\left\{\frac{\sqrt{L_0+L_1\varepsilon}}{\varepsilon^{3/2}},
                         \frac{B^2}{\delta^3}\right\}.
\]
For every \(d\ge2^{400}(1+\lceil S+\varepsilon B/\delta^2\rceil)^4\), every randomized adaptive algorithm and every integer budget
\(T<\lfloor 2^{-500}S\rfloor+1\), there exists a fixed admissible objective and exact oracle on which the algorithm fails. These may depend on the algorithm and budget, never on the realized seed. Queries and outputs may have arbitrary norm and support. The [upper budget](PointwiseHessianSosp.lean) is \(\lfloor 8\,000\,000 S\rfloor+2\) in the identical setup. Thus the minimax complexity is \(\Theta(1+S)\) up to universal factors. This is a deterministic cap on the number of calls. The proof gives neither sharp numerical constants nor a tight dimension threshold. The curvature tolerance drives the rate in part of the joint problem. A curvature-only task with no gradient requirement is outside this lower bound, since a distant output can have positive curvature and a large gradient.

## Where the gap was

[Fang, Marumo and Takeda, arXiv:2607.10741v1](https://arxiv.org/pdf/2607.10741v1), Assumption 1, Corollary 1 and §7, obtain these leading terms by parameter-free cubic regularization for \(L_0>0\), plus initialization costs. They explicitly ask whether the relative terms are necessary. Here the gap is a public upper bound, and \(L_0=0\) is included. Giving the lower-bound algorithm the parameters makes the obstruction apply also to algorithms that ignore them. No necessity claim is made for the initialization logarithms.

The [existing gradient lower bound](PointwiseHessianStationarityLowerBound.md) gives the first term. It cannot give the second by substituting a smaller gradient target. A solver with loose gradient tolerance and strict curvature tolerance is allowed to return a point whose gradient exceeds that substituted target. For \(L_1>0\), \(L_0\ll\delta\sqrt{L_1}\) and \(\delta\ll\varepsilon\sqrt{L_1}\), the relative curvature term exceeds the first term by order \(\varepsilon\sqrt{L_1}/\delta\) and, for \(L_0>0\), the classical curvature term by order \(L_1\delta^2/L_0^2\). The separation concerns regimes where \(\Delta L_1/\delta\) also grows beyond the unit cost. With \(L_0>0\) fixed and \(\delta\) tending to zero the classical term eventually dominates the relative curvature cost.

[Arjevani et al., COLT 2020](https://proceedings.mlr.press/v125/arjevani20a.html), [arXiv version, Theorem 6 and (11)–(13)](https://arxiv.org/pdf/2006.13476v1), give the classical noiseless \(\Delta L_0^2/\delta^3\) scale for second-order access in their zero-respecting analysis. [Chen et al., arXiv:2610.16832v2](https://arxiv.org/pdf/2610.16832v2), Theorem 4.2 and §6.1, include a deterministic curvature construction for unrestricted queries within their reusable-sample model with global Lipschitz bounds. Their Lemma 3 supplies a robust revelation argument for a smooth chain. The curvature exponent under a uniform Hessian Lipschitz bound is established. The stochastic lower bounds of [Wu et al., arXiv:2609.28238v2, Theorem 3.4](https://arxiv.org/pdf/2609.28238v2) involve noisy responses and cannot be transferred by setting noise to zero.

A direct rescaling of either classical chain misses the relative case. At \((0,1,0)\) in the three-coordinate chain of (11), the gradient vanishes, yet the mixed derivative \(\partial_{233}\) equals \(\Psi'(1)\Lambda''(0)\ne0\). The chain in Chen et al. §6.1.1 has the same defect \(a'(1)b''(0)\ne0\). Finite positive rescaling preserves this obstruction. A small quadratic guard can move the cancellation problem to other points. One needs quantitative control wherever the **total** gradient becomes small.

## Construction

Use \(n=2T+2\) distinct ordered coordinate axes \(v_i\), \(t_i=\langle v_i,z\rangle\), indexed from zero. The [unscaled objective](../Proofs/PointwiseSospLocalized.lean) is
\[
 F(z)=\tfrac12\|z\|^2+
   \chi_R(z)\sum_{i=0}^{n-1}\left[W(t_i)-a_i\phi(t_i)\right],
 \qquad a_0=1,\quad a_i=A(t_{i-1})\quad(i>0).
\]
The radial cutoff equals one up to radius \(R\), zero beyond \(2R\). Here are the [scalar profiles](../Proofs/PointwiseSospProfiles.lean), all even. On \(t\ge0\), \(U(t)=t^2/2+W(t)\) blends successively between
\[
 t^2/2,\quad 1-(t-0.3)^2/2,\quad (t-1)^2/2,\quad t^2/2
\]
over \([0.1,0.2],[0.4,0.5],[1.1,1.2]\) with a monotone \(C^3\) spline. The trigger \(A\) rises from zero to one over \([0.6,0.7]\), reaching half at \(0.65\). The reward \(\phi\) blends \(2^{40}t^2\) into \(2^{40}\) over \([0.7,0.8]\).

* **Curvature.** In the inner ball take the earliest coordinate with \(|t_i|\le0.65\). Its incoming coefficient is at least \(1/2\), so the reward contributes at most \(-2^{40}\) to the diagonal Hessian entry. The outgoing contribution is nonpositive by convexity of the trigger on this interval. The bounded well curvature leaves a Rayleigh quotient at most \(-1\). See the [chain identities](../Proofs/PointwiseSospChain.lean).
* **Cancellation.** In the trigger transition the slope \(U'(t)=t-1\) for positive \(t\) has the same sign as both link contributions. Thus gradient norm at most \(1/20\) forces every trigger to be binary with its first three derivatives zero. In each remaining scalar term \(U-a_i\phi\), the [well](../Proofs/PointwiseSospWells.lean) and [reward](../Proofs/PointwiseSospLinks.lean) estimates force zero third derivative at small slope. The [product-rule proof](../Proofs/PointwiseSospCancellation.lean) kills the mixed derivatives as well. This handles arbitrary patterns of active coordinates.
* **Global control.** The [tensor estimates](../Proofs/PointwiseSospJetBounds.lean) use orthogonality and the bounded overlap of adjacent links. With \(R=2^{170}(n+\varepsilon B/\delta^2)\), the perturbation cannot cancel the quadratic gradient beyond \(R\). There \(\|\nabla F\|\ge R/2\). Including derivatives of the cutoff gives
  \[
   F(0)-F(z)\le 2^{77}n,\qquad
   \|D^3 F(z)\|\le\min\{2^{154},\,2^{160}\|\nabla F(z)\|\}.
  \]
  This enforces the pointwise condition globally, including points never queried.

Set \(\beta=B/(2^{200}\delta)\), \(\alpha=4\delta/\beta^2\), \(f(x)=\alpha F(\beta x)\). [Scaling](../Proofs/PointwiseSospTuning.lean) uses the absolute derivative estimate if \(L_0\ge\sqrt{L_1}\delta\) and the relative estimate otherwise. When the curvature term determines \(S\) and \(1\le T\le 2^{-500}S\), the gap is at most \(\Delta\) since \(n\le4T\) and \(\alpha S=2^{402}\Delta\).

## From a hidden coordinate to failure

For a fixed algorithm seed, [simulate](../Proofs/PointwiseSospSimulation.lean) call \(j\) using only the first \(j+2\) axes. Its query depends on at most the first \(j+1\). If all later coordinates of the scaled query have magnitude at most \(1/20\), the omitted links vanish in a neighborhood, so even the full Hessian agrees. Outside \(2R\) the jet is independent of the axes. Include the final output as observation \(T\).

Inside \(2R\), at most \((2R)^2/(1/20)^2\) coordinate labels can exceed the threshold. [Counting ordered injections](../Proofs/PointwiseSospInformation.lean) bounds the fraction of orders with any such hit in the unseen suffix by
\[
 \frac{(T+1)n}{d/2}\frac{(2R)^2}{(1/20)^2}\le\tfrac14.
\]
On all remaining orders the actual scaled output either lies outside \(R\), with gradient norm at least \(4\varepsilon\) in original units, or has a hidden coordinate inside and curvature defect at least \(4\delta\). The sum of normalized errors therefore averages at least three over orders for every seed. If all instances succeeded, integrating this finite sum would give at most two per order. The contradiction selects a single instance without assuming measurable intermediate queries.

Finally, [the combined proof](../Proofs/PointwiseSospHardness.lean) invokes the previous gradient construction when the first term dominates. Its extra bound \(16\varepsilon\) on the initial gradient holds for that family alone. For zero calls [opposite quadratic centers](../Proofs/PointwiseSospZero.lean) force the sum of the two gradient norms to be at least \(8\varepsilon\) everywhere with both gaps at most \(\Delta\). This covers even \(S<1\) and completes the common regime.

The comparison uses the versions linked above, checked against the 2025 and 2026 ICML, ICLR and NeurIPS programs or proceedings, recent arXiv papers and earlier cited work through 19 December 2026 UTC. The 2026 arXiv sources are cited as preprints. The search found no prior relative-curvature lower bound in this model. It cannot certify exhaustive priority.
