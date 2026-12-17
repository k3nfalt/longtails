# Relative error can make the complexity exponent of monotone root finding arbitrarily large

The [theorem](RelativeErrorMonotoneLowerBound.lean) gives a lower bound for **every randomized algorithm** with access to a fixed, relatively inaccurate operator. For any fixed relative error strictly between zero and one, the exponent of inverse accuracy is strictly larger than the exact-oracle exponent of one. It exceeds two when the relative error exceeds \(1/\sqrt 2\), and tends to infinity as the error tends to one. In particular, no dimension-independent bound polynomial in inverse accuracy with a common finite degree works for all fixed tolerances, even allowing the prefactor to depend arbitrarily on the tolerance.

## Problem and guarantee

The [setup](../Setups/RelativeErrorMonotone.lean) takes a monotone, \(L\)-Lipschitz map \(F:\mathbb R^d\to\mathbb R^d\) with an unknown zero of norm at most \(R\). The origin is the reference point. Each call at any point \(x\) returns the full vector \(G(x)\), where one fixed function satisfies
\[
\|G(x)-F(x)\|\le\alpha\|F(x)\|,\qquad 0<\alpha<1.
\]
The algorithm knows all parameters. It gets no exact evaluations, derivatives, or function values. It can query outside the radius ball, choose queries adaptively, and output any point. Success requires integrable true residual norm and \(\mathbb E\|F(\widehat x)\|\le\varepsilon\) under the execution law. This also obstructs a root-mean-square guarantee at the same scale.

Write
\[
c=\sqrt{1-\alpha^2},\qquad \gamma=\frac{\pi}{2\arccos\alpha},\qquad
N=\left\lfloor\left(\frac{cLR}{64\varepsilon}\right)^\gamma\right\rfloor.
\]
The specification fixes the public field \(\gamma\) by equality, so it carries no extra information. For \(L,R,\varepsilon>0\), \(64\varepsilon\le cLR\), set \(n=N+1\) and
\[
M=\left\lceil\frac{2^{26}n^8}{(\alpha c)^2}\right\rceil,\qquad d\ge nM(4n+2).
\]
At every integer budget from zero through \(N\), for each algorithm there exists an admissible instance on which its actual execution fails. The instance is independent of the realized random seed. For example, one may take \(L=R=1\), \(\alpha=1/2\), any positive \(\varepsilon\le\sqrt3/128\), and round the dimension up as specified. Then \(\gamma=3/2\). The large dimension is a sufficient condition for the construction. No fixed-dimensional asymptotic lower bound is claimed.

Relative error models deterministic approximation. For instance, rounding each nonzero coordinate with relative error at most \(\alpha\) and preserving zeros gives the norm inequality by summing squares, provided the range avoids overflow and underflow. The bound concerns the entire relative-error class. It does not imply hardness for a particular rounding scheme. Repeating a query returns the same vector.

The problem includes nonlinear convex-concave saddle operators. With \(z=(x,y)\), take
\[
F(z)=(By,-B^\top x)+C^\top\tanh(Cz),
\]
where \(C\) is block diagonal across the two players with dense blocks. The skew term contributes zero to the monotonicity pairing, the second term is the gradient of a convex sum of log coshes, and the Lipschitz constant is at most \(\|B\|+\|C\|^2\). Translation moves the zero anywhere in the ball. The hard true maps below are affine. The theorem needs neither a potential nor a restriction to linear maps, saddle structure, or span-based methods.

## Why the lower bound holds

**From a sector to a finite obstruction.** Put \(p=1/\gamma\), \(\theta=\arcsin\alpha\), \(r=1-1/(2N)\), and \(\mu=(1-r)^p/r\). On the unit circle set
\[
B(z)=-(1-z)^p/z,\qquad
H(z)=B(z)\exp(i\,\mathrm{sign}(\arg(1-z))\theta)/c,
\]
using the positive sign at zero. The [sector calculation](../Proofs/RelativeMonotoneSector.lean) gives \(\Re H\ge0\), \(|B-H|=\alpha |H|\), and \(|B|\le2\). The wider angle available to a perturbed monotone map is crucial. A gradient of a convex quadratic would have real nonnegative spectrum before perturbation.

The [moment argument](../Proofs/RelativeMonotoneMoments.lean) applies the maximum principle and convex separation to the vector of analytic functions
\[
z^{N-j}(\mu z-(1-z)^p)^j,\qquad 0\le j\le N.
\]
At \(r\) its value is \((r^N,0,\ldots,0)\). A convex combination of at most \(2N+3\) boundary values reproduces it. On the resulting complex coordinates viewed as real planes, take diagonal \(A=\mu I+B\) and root \(u\) with coordinates \(R\sqrt{w_i}\) for those weights. The unit vector with coordinates \(\overline{z_i^N}\sqrt{w_i}\) annihilates \(Au,\ldots,A^Nu\) and pairs with \(u\) to give \(Rr^N\ge R/2\). Thus the [Krylov space](../Proofs/RelativeMonotoneSpectrum.lean) stays far from the root.

**From span queries to unrestricted queries.** The construction hides successive orthogonal [layers](../Proofs/RelativeMonotoneLayers.lean) of these spaces, including the final complement, in independent uniform slots of an [isometric embedding](../Proofs/RelativeMonotoneEmbedding.lean) \(U\). Before scaling by \(cL/4\), the true map is \((\mu I+UHU^*)(x-Uu)\). The positive shift supplies [extra error tolerance](../Proofs/RelativeMonotoneGeometry.lean) of at least \(\alpha c\mu^2\|x-Uu\|/8\) beyond the error of replacing \(H\) by \(B\).

The [fixed oracle](../Proofs/RelativeMonotoneOracle.lean) returns the true answer if the final selected slot is large. Otherwise it drops small selected slots from the input to the embedded \(B\) term, leaving the shift and constant term intact. The threshold is \(\alpha c(R+\|x\|)/(4096 n^3)\). When the final slot is small, the distance to the root is at least both \(R/3\) and \((R+\|x\|)/10\). This pays for masking even on unbounded queries, without shrinking the angle and losing accuracy in the exponent.

A simulated transcript after \(k\) calls depends only on the first \(k\) slots. [Swapping one unrevealed slot](../Proofs/RelativeMonotoneExposure.lean) with an auxiliary index bounds its mean squared projection after normalization by \((R+\|x\|)^2\) by \(1/M\). Summing over layers and calls, including the output, controls agreement with the [actual execution](../Proofs/RelativeMonotoneExecution.lean). For each fixed seed the mean true residual over the finite hard family is at least \(3\varepsilon/2\). Integrating this finite sum rules out success on every instance without requiring measurable internal queries. The [parameter estimates](../Proofs/RelativeMonotoneTuning.lean) and [instance proof](../Proofs/RelativeMonotoneInstance.lean) supply the dimension, scaling and oracle admissibility.

## Comparison and limits

* [Rudomanov et al., Descending Everest III, v1, Theorem 2.8](https://arxiv.org/pdf/2611.20296v1) gives order \(1+LR/\varepsilon\) in the globally Lipschitz case with exact values, including a deterministic upper bound and a randomized lower bound at fixed failure probability. The differentiable hard maps here lie in that regularity class. Our change is the oracle. The separation from the exact deterministic guarantee holds at each fixed positive tolerance as accuracy increases in sufficiently high dimension.
* [On Solving Minimization and Min-Max Problems, v3, Section 4, Assumptions 14–15 and Theorem 16](https://arxiv.org/pdf/2503.06628v3) studies the same relative error inequality. Its extragradient guarantee uses positive quasi-strong monotonicity and an error threshold of order at most the square root of the inverse condition number. Our setup requires pairwise monotonicity and no positive growth modulus. The two general assumptions are incomparable. The hard family itself has a positive modulus which decreases with accuracy. Adding regularization of order \(\varepsilon/R\) gives a modulus of that order, but the original error bound scales with the original residual, which can remain nonzero even at the regularized solution. This does not supply the theorem's relative oracle for the regularized problem.
* [Vasin and Gasnikov, v1, Theorem 4.1 and Remark 4.2](https://arxiv.org/pdf/2611.38643v1) use potential theory for relatively inaccurate convex gradients under a linear-span restriction. Their objective-gap exponent is \(\pi/[2(\pi-\arcsin\alpha)]\). [Azizian et al., AISTATS 2020, equations (1)–(2) and (7)](https://proceedings.mlr.press/v108/azizian20a/azizian20a.pdf) develop the polynomial spectral perspective for smooth games. Neither polynomial argument alone rules out arbitrary probes. Here the shifted sector, finite moment identity and fixed masking oracle together give an unbounded exponent for the true monotone residual against unrestricted randomized methods. Changing from objective gap to residual precludes a direct numerical comparison of the two exponents.

The cited arXiv versions are preprints. The novelty claim concerns the unrestricted relative-error lower bound. The search did not establish a matching upper bound. An elementary finite-dimensional upper bound queries a radius-ball net of mesh \(\varepsilon(1-\alpha)/(L(1+\alpha))\) and returns the query point with the smallest observed norm. Lipschitz continuity and the two-sided norm comparison certify success, but the net can cost \((1+2LR(1+\alpha)/(\varepsilon(1-\alpha)))^d\) calls. The gap remains substantial. The theorem excludes \(\alpha=0\), and the displayed base and dimension must be retained when varying \(\alpha\).
