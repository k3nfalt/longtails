# Novelty assessment: PointwiseHessianSospLowerBound

The [theorem](../../LongTails/Theorems/PointwiseHessianSospLowerBound.lean) is stated in the [setup](../../LongTails/Setups/PointwiseHessianSosp.lean). Its hard instances are built in [PointwiseSospHardness](../../LongTails/Proofs/PointwiseSospHardness.lean), and the setup restricts no algorithm. It proves the following. Take any randomized adaptive algorithm that knows every parameter and receives exact (f, ∇f, ∇²f) at each call, and give it fewer than ⌊2⁻⁵⁰⁰S⌋+1 calls. Then there is an admissible C³ objective, chosen depending on the algorithm and the budget but not on the seed, on which the output fails 𝔼‖∇f(X)‖ ≤ ε or 𝔼[(−λ_min∇²f(X))₊] ≤ δ.

**Necessary budget**, in the original parameters:

Ω( 1 + Δ( √L₀ ε^{-3/2} + √L₁ ε^{-1} + L₀² δ^{-3} + L₁ δ^{-1} ) ) joint calls.

This holds for d ≥ 2⁴⁰⁰(1 + ⌈S + ε(L₀+√L₁δ)/δ²⌉)⁴, where S = Δ·max{√(L₀+L₁ε)ε^{-3/2}, (L₀+√L₁δ)²δ^{-3}} is the bracket above up to constants. The parameters are:
- f satisfies ‖D³f(x)‖ ≤ L₀ + L₁‖∇f(x)‖ for every x, with L₀, L₁ ≥ 0 and L₀ + L₁ > 0, so L₀ = 0 is allowed;
- Δ ≥ f(0) − inf f;
- ε and δ are the gradient and curvature tolerances.

There is no bound on the initial gradient. The construction is general: a [shared lemma](../../LongTails/Proofs/PointwiseSospHardness.lean) (`relative_nonempty`) checks that the regime is nonempty with L₀ = 0 and δ < ε.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Carmon–Duchi–Hinder–Sidford ([arXiv:1710.11606](https://arxiv.org/abs/1710.11606), Math. Program. 2020), Thm 2 with p=2, combined with Arjevani et al. ([arXiv:2006.13476v1](https://arxiv.org/abs/2006.13476), COLT 2020), Thm 6, noiseless case (13) with p=2. **Applies only to L₁=0 (Lipschitz Hessian); Thm 6 covers only zero-respecting algorithms.** | Ω(Δ√L₀ε^{-3/2} + ΔL₀²δ^{-3}), undefined at L₀=0 → Ω(1+Δ(√L₀ε^{-3/2}+√L₁ε^{-1}+L₀²δ^{-3}+L₁δ^{-1})) | Larger by a factor ≍ L₁δ²/L₀² when L₁δ² ≫ L₀², δ ≤ ε√L₁ and ΔL₁/δ ≫ 1. Unbounded at L₀=0. At L₁=0: the same order. | Uniform bound on the third derivative → bound that grows with the gradient (pointwise). Hard instances for the larger class. | Curvature term: zero-respecting algorithms → all randomized algorithms. | d ≳ S⁴ with constants of order 2⁴⁰⁰–2⁵⁰⁰. Arjevani's construction needs much smaller dimension. |
| Chen et al. ([arXiv:2610.16832v2](https://arxiv.org/abs/2610.16832), preprint, Oct 2026), Thm 4.2 and §6.1: a curvature chain for unrestricted randomized algorithms with a full Hessian per call. **Normalized constants; global Lipschitz gradient and Hessian.** | Ω(γ⁻³), parameters normalized → as above | Recovers the scaled term ΔL₀²/δ³ and adds ΔL₁/δ | Same change as row 1 | None (both cover arbitrary randomized algorithms) | Same dimension and constant caveats |
| Repository [`PointwiseHessianStationarityLowerBound.result`](../../LongTails/Theorems/PointwiseHessianStationarityLowerBound.lean) (commit e6e32a49, 17 Nov 2026). Same derivative class, **gradient criterion only**, assumes ‖∇f(0)‖ ≤ G with G ≥ 16ε. | Ω(Δ√L₀ε^{-3/2}+Δ√L₁ε^{-1}) → as above | Adds the terms ΔL₀²δ^{-3} + ΔL₁δ^{-1} | Removes the bound on the initial gradient (the earlier family still serves as one branch) | Criterion changes from gradient only to gradient plus curvature. This is a different task, not a stronger output for the same task. | Needs d ≳ (S + εB/δ²)⁴ rather than ≳ (gradient term)⁴ |

**Matching upper bounds.** The companion [`PointwiseHessianSosp.result`](../../LongTails/Theorems/PointwiseHessianSosp.lean) is in the same commit 2a452b81 (19 Dec 2026) and has budget ⌊8·10⁶S⌋+2. Together the two give Θ(1+S) in this high-dimensional regime. Fang–Marumo–Takeda ([arXiv:2607.10741v1](https://arxiv.org/abs/2607.10741), preprint, 12 Jul 2026) prove the same four leading terms for L₀>0 in Corollary 1, with additive k₀ and log terms, and state no lower bound. In §7 they write that it "remains open" whether the Δ√L₁ε⁻¹ and ΔL₁δ⁻¹ terms "are unavoidable when L₁>0". I read this verbatim. The repository's earlier lower bound settled the first of these terms. This theorem settles the second.

**Reduction check.** Rescaling a single profile F with ‖D³F‖ ≤ c‖∇F‖ does give ΔL₁/δ, so the whole difficulty is building such an F. According to the companion note, the classical chains (Arjevani (11), Chen §6.1.1) have a nonzero mixed third derivative at some stationary points, for example ∂₂₃₃ ≠ 0 at (0,1,0), which breaks the condition at L₀=0. I did not re-derive this, but any instance whose third derivative is uniformly bounded and nonzero at a critical point fails at L₀=0. Adding a quadratic guard or a small L₀ does not repair this. The new step is a chain with hidden negative curvature in which every third-derivative entry, mixed ones included, vanishes wherever ∇f is small, together with a radial cutoff. This is proof ancestry, not a competing bound. The coordinate hiding and averaging over orders adapt the Carmon et al. technique and the repository's earlier relative gradient construction. I did not verify the Lean proofs or run a build or audit.

**Search coverage.** I searched arXiv and the general web on 2026-12-19 UTC for lower bounds for second-order stationary points under generalized, relative or (L₀,L₁) Hessian smoothness. I read the relevant text of Fang–Marumo–Takeda v1 and of Arjevani et al. Thm 6 and (13). For Chen et al. I saw only a summary of Thm 4.2 and §6.1. I did not re-read Carmon Thm 2, did not check Wu et al. (arXiv:2609.28238), and did not search 2026 proceedings systematically. I found no prior bound with a ΔL₁/δ term. The companion note's citations agree with what I checked.

**Conclusion**

**Yes: the theorem proves a strictly larger necessary complexity than any lower bound I found, and that is what makes the known upper bound tight.** The strongest prior lower bounds are classical. Carmon et al. and Arjevani et al. give Ω(Δ√L₀ε^{-3/2} + ΔL₀²δ^{-3}), but only for Lipschitz Hessians (L₁ = 0), and Arjevani's curvature term covers only zero-respecting algorithms.

| Joint calls to reach 𝔼‖∇f‖≤ε and 𝔼(−λ_min)₊≤δ | Bound |
|---|---|
| Prior lower bounds (L₁=0 only) | Ω(Δ√L₀ε^{-3/2} + ΔL₀²δ^{-3}) |
| This theorem | Ω(1 + Δ(√L₀ε^{-3/2} + √L₁ε^{-1} + L₀²δ^{-3} + L₁δ^{-1})) |
| Upper bounds (Fang–Marumo–Takeda for L₀>0; repository) | O(the same) plus initialization terms |

The new curvature term ΔL₁/δ is larger than both classical terms and the gradient term when L₀ ≪ δ√L₁ and δ ≪ ε√L₁. In that regime the gain over the prior lower bound is about L₁δ²/L₀² times, and the bound is new outright at L₀ = 0. This term cannot be obtained by rescaling classical chains, because the class forces the third derivative to vanish at stationary points. The price is a dimension requirement of order S⁴ and very large constants.

The comparison establishes the gain. Priority is supported but not certain: the area is active, and one competitor was checked only through a summary. What can be claimed is that the ΔL₁/δ cost is necessary for every randomized second-order method, which answers the open question in Fang–Marumo–Takeda §7.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
