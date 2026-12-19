# Novelty review: PointwiseSaddleLowerBound

[`PointwiseSaddleLowerBound.result`](../../LongTails/Theorems/PointwiseSaddleLowerBound.lean) proves the following on the [setup `PointwiseSaddle.spec`](../../LongTails/Setups/PointwiseSaddle.lean). Take any adaptive randomized algorithm with full parameter knowledge and unit-cost joint access to (f, ∇f, ∇²f). If its number of calls is below ⌊T/2¹⁹⁰⌋+1, some C³ objective with ‖D³f(x)‖ ≤ L₀+L₁‖∇f(x)‖ everywhere and f(0)−inf f ≤ Δ defeats it. The objective may depend on the algorithm and the call count, but not on the realized seed. Failure means the output X does not achieve both 𝔼‖∇f(X)‖ ≤ ε and 𝔼[(−λ_min∇²f(X))₊] ≤ δ. The matching upper bound is the companion [`PointwiseSaddle.result`](../../LongTails/Theorems/PointwiseSaddle.lean), with [algorithm](../../LongTails/Algorithms/PointwiseSaddle.lean).

**Necessary joint calls.** Here L₀ ≥ 0 and L₁ ≥ 0 are the absolute and relative third-derivative constants, Δ is the initial gap, and ε, δ are the gradient and curvature tolerances. Then T = Δ·max(√(L₀+L₁ε)ε^{-3/2}, (L₀/δ+√L₁)²/δ), and

  N = Ω( Δ√L₀ ε^{-3/2} + Δ√L₁ ε^{-1} + ΔL₀²δ^{-3} + ΔL₁δ^{-1} )   (below this, every algorithm fails),

with universal constant 2⁻¹⁹⁰. This requires L₀+L₁ > 0 and d ≥ 2²⁵²(1 + Δ√(L₀+L₁ε)ε^{-3/2} + Δ(L₀/δ+√L₁)²/δ + ε(L₀/δ+√L₁)/δ)⁴. The upper theorem uses ⌊32768T⌋+2 calls, so the two bounds match up to universal constants, with no logarithms.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Classical lower bounds, **special case L₁=0**: Carmon–Duchi–Hinder–Sidford, *Math. Program.* 2020 (gradient term); Arjevani et al., COLT 2020 (curvature term), as cited by FMT §1/§3 | Ω(Δ√L₀ε^{-3/2} + ΔL₀²δ^{-3}) → Ω(previous + Δ√L₁ε^{-1} + ΔL₁δ^{-1}) | None at L₁=0 (same order). For L₁>0 the classical instances allow no relative term, and none at all when L₀=0 | Uniform ‖D³f‖ ≤ L₀ → pointwise L₀+L₁‖∇f‖, including L₀=0 | None | Expected-accuracy criterion and unit joint oracle; polynomial (not near-linear) dimension requirement; huge constants |
| Repository [`PointwiseHessianStationarityLowerBound.result`](../../LongTails/Theorems/PointwiseHessianStationarityLowerBound.lean) (introduced 2026-11-17, commit e6e32a49) | Ω(Δ√(L₀+L₁ε)ε^{-3/2}) for the gradient test, which transfers to the joint test → adds Ω(ΔL₀²δ^{-3} + ΔL₁δ^{-1}) | New term ΔL₁/δ. It dominates when L₀ ≤ δ√L₁ and ε ≥ δ/√L₁. Example: L₀=0 with Δ, L₁, ε fixed and δ→0 gives Θ(1) → Θ(1/δ) | Gradient-only criterion → joint (ε,δ) criterion | None | Says nothing about a curvature-only test |
| Fang–Marumo–Takeda, arXiv:2607.10741v1 (12 Jul 2026, preprint), Cor. 1, eq. (130), **upper bound** | O(Δ(√L₀ε^{-3/2} + √L₁ε^{-1} + L₀²δ^{-3} + L₁δ^{-1}) + log terms) → matching Ω for the polynomial part | Gives the lower bound for §7's open question on the ΔL₁/δ term (the √L₁/ε term was already settled by the row above) | FMT require L₀>0; here L₀=0 is also allowed | N/A (their method is parameter-free; this result is a lower bound) | Their additive logarithms are not shown to be necessary; the high-dimensional worst case only |

**Reduction check.** The new term does not follow from known bounds by substitution. Setting ε' = δ/√L₁ in the gradient bound is unjustified, because the joint test only demands ‖∇f‖ ≤ ε. Classical curvature instances with an effective L₀' = δ√L₁ would give ΔL₁/δ, but they violate the pointwise condition: Chen et al. (arXiv:2610.16832v2, §6.1), as quoted in the [companion note](../../LongTails/Theorems/PointwiseSaddleLowerBound.md), have a nonzero mixed third derivative at a critical point. I did not independently re-read that paper. The genuinely new mechanism is a [chain](../../LongTails/Proofs/BarrierSaddleChain.lean) whose third derivative vanishes throughout the region where ‖∇F‖ < 1/4, so pointwise control holds even at L₀=0. It is combined with the standard proof ancestry of sequential hiding and random embedding of axes (Carmon et al.), which supplies the information argument but not the curvature–third-derivative compatibility.

**Search coverage.** On 2026-12-19 I searched arXiv and the web for second-order stationarity lower bounds under (L₀,L₁)-type Hessian or third-derivative growth. I read FMT (abstract, Assumption 1, Cor. 1, §7) and partially Cao–Chen–Sridharan–Tang (arXiv:2503.04712, NeurIPS 2025: upper bounds only, function-value-based regularity). I found no lower bound containing an L₁ term for second-order stationarity. I did not re-read the theorem statements of Arjevani et al. or Chen et al. One discrepancy: FMT §7 writes the question as "ΔL₁ε⁻¹", whereas their bound has √L₁. The companion note's description is consistent with the Lean statement.

## Conclusion

**Yes: this proves a new necessary term, ΔL₁/δ, and closes the polynomial complexity of joint (ε,δ)-second-order stationarity under pointwise third-derivative growth.**

The strongest prior lower bound combines the classical L₁=0 bounds with the repository's relative gradient bound. The new result adds the curvature term that FMT's upper bound pays and that their §7 leaves open:

| | necessary joint calls |
|---|---|
| before | Ω(Δ√L₀ε^{-3/2} + Δ√L₁ε^{-1} + ΔL₀²δ^{-3}) |
| now | Ω(before + ΔL₁δ^{-1}), matched by an O(·) upper bound with no logarithms |

The gain appears when L₀ ≤ δ√L₁ and ε ≥ δ/√L₁. For L₀=0 with Δ, L₁, ε fixed, the prior bound stays constant as δ→0, while the new bound grows like 1/δ. When L₀ > δ√L₁, the classical term already dominates and nothing changes.

The bound does not follow from known instances by rescaling or a smaller gradient tolerance. It needs a hard function whose third derivative vanishes wherever the gradient is small. The limitations are real: the result is a worst case in polynomially high dimension with enormous constants, for the joint test rather than a curvature-only test, under expected accuracy. The literature search found no earlier bound of this kind, but the area is moving quickly and my search was limited, so priority is likely rather than certain.

What can be claimed is a matching lower bound that settles the ΔL₁/δ question FMT left open.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
