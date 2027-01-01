# Novelty review: StationaryReadout

`StationaryReadout.result` ([theorem](../../LongTails/Theorems/StationaryReadout.lean), [setup](../../LongTails/Setups/DeterministicStationarity3D.lean), [algorithm](../../LongTails/Algorithms/StationaryReadout.lean)) proves that a deterministic method using exact joint value-and-gradient calls returns a point with `‖∇f(x)‖ ≤ ε` for every differentiable `f : ℝ³ → ℝ` with 1-Lipschitz gradient and `f(x₀) − inf f ≤ 1`, for every `ε > 0`.

**Complexity.** The Lean budget is

$$
N=\left\lceil \frac{20000/\varepsilon^{2}-5180}{20191}\right\rceil_+\approx \frac{0.99054}{\varepsilon^{2}}-0.257 = O(1+\varepsilon^{-2}).
$$

The setup hard-codes smoothness `L = 1`, initial gap `Δ = 1` and dimension 3. Rescaling `g(u) = f(x₀ + √(Δ/L) u)/Δ` gives `0.99054·LΔ/ε² − 0.257` for general `L, Δ`; this is not formalized. The algorithm and proof never use the dimension, but the theorem covers only `ℝ³` (hence `d ≤ 3` by embedding). The method takes steps `1.47` and `1.45` (plus `0.05` of the previous gradient), tests each consecutive pair of replies with a value-dependent score, and may return an unqueried point. `allowedAlgorithm` only requires a seed-independent initial state.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
| --- | --- | --- | --- | --- | --- |
| Constant-step GD, step `2/(√3 L)`: Abbaszadehpeivasti–de Klerk–Zamani (Optim. Lett. 2021); [Rotaru–Glineur–Patrinos, Thm 2.4, Prop. 2.15](https://arxiv.org/abs/2406.17506) (v2, Jan 2026) | `(3√3/4)·LΔ/ε² + O(1) ≈ 1.2990·LΔ/ε²` → `0.9905·LΔ/ε² − 0.257` | Leading constant × 0.7625 (23.7% fewer calls) once `LΔ/ε² ≫ 1`; same `L, Δ, ε` exponents | None (same function class; prior holds in every inner-product space) | Best queried iterate → certified point, possibly unqueried; no complexity consequence beyond the constant | Needs function values at every query (GD uses gradients only); Lean statement restricted to `ℝ³`, `L = Δ = 1` |
| Constant Heavy-Ball: [Bešević, Hexagon 2612.03438v1, Thm 2.1, Table 1](https://hexagonmath.org/abs/2612.03438) (17 Dec 2026, unrefereed) | `(2LΔ/ε² + 0.12)/1.540185 ≈ 1.2985·LΔ/ε²`, `N ≥ 2` → `0.9905·LΔ/ε² − 0.257` | Leading constant × 0.7628 (23.7%) | None | Same as above | Same as above |
| Same model, fixed dimension: [Ou–Paudice–Wang, arXiv 2612.42959v1, §1.1, Thm 4](https://arxiv.org/abs/2612.42959) (26 Dec 2026) | `⌈2/ε²⌉` (unit-step GD; their stated upper bound for `d = 3`) → `⌈(1/ε² − 0.259)/1.00955⌉` | Factor ≈ 2.02 against their stated bound; exponent 2 unchanged. Their `d = 3` lower bound is `ε^{-(√17−1)/2}/polylog ≈ ε^{-1.56}` | None: identical model (joint oracle, unqueried outputs allowed, `L = Δ = 1`) | None | None; the exponent gap they leave open in `d = 3` stays open |

**Gradient-only barrier.** The companion note argues, outside Lean, that every deterministic gradient-only algorithm needs at least `⌈1/ε² − 1/2⌉` calls. I checked the resisting construction by hand: all gradient replies equal `He`, the objective is an integral of 1-Lipschitz tents of area `H²`, and the initial gap is at most `(n + 1/2)H²`. It is short and correct, and it refines the order-level result of [Chewi–Bubeck–Salim, ALT 2023](https://proceedings.mlr.press/v201/chewi23a.html). Hence `0.9905/ε²` joint calls beat every gradient-only deterministic method by at least 0.95% at leading order. That function values help deterministic search was already known polynomially in `d ≤ 2` (Chewi et al.; Hollender–Zampetakis, `O(1/ε)` in the plane).

**Reduction check and ancestry.** The bound does not follow by substitution or rescaling from the GD or Heavy-Ball theorems, whose certificates only bound gradients at queried iterates. The new step is the two-reading score that bounds the gradient at a third, unqueried point. Smooth interpolation inequalities (Taylor–Hendrickx–Glineur; Rotaru et al., Thm 3.2), including the nonconsecutive one used by Bešević, are proof ancestry. Repository results such as `FractalChebyshevGdStationarity.result` (`LongTails/Theorems/FractalChebyshevGdStationarity.lean`) need a Lipschitz Hessian and are not competitors.

**Search coverage (2027-01-01 UTC).** I searched arXiv, PMLR and related PEP literature. Theorem statements were read in the PDFs of Ou–Paudice–Wang and Bešević. Rotaru et al. and BnB-PEP (Das Gupta–Van Parys–Ryu, Math. Program. 2024, numerical gains ≤ 0.05% for `N ≤ 25`) were read partly through extracted summaries. The note's Supplements A–C (exact constant for fixed-step GD with arbitrary output, interval verifier, no-restart variant) are outside Lean and were not verified; no credit is given for them. The theorem entered the repository on 2027-01-01 (commit `d9f7041d`), after all cited works. No build or axiom audit was run.

## Conclusion

**Yes, the proved call count is better, but only by a universal constant factor.** The strongest earlier guarantees for smooth nonconvex stationarity with no further structure are the optimally tuned gradient descent bound and a recent Heavy-Ball refinement, both about `1.30·LΔ/ε²` calls.

| | Calls for `‖∇f‖ ≤ ε` | Oracle |
| --- | --- | --- |
| Best earlier methods | `≈ 1.2985·LΔ/ε²` | gradients |
| Any deterministic gradient-only method | `≥ LΔ/ε² − 1/2` (note's argument, checked by hand, not in Lean) | gradients |
| This result | `≈ 0.9905·LΔ/ε² − 0.257` | values and gradients |

The comparison proves a 23.7% saving at leading order, and it shows that function values give deterministic methods a strict, if tiny, advantage over gradients alone in three dimensions. The literature search found no earlier bound below `1.2985·LΔ/ε²` in this model, and the most recent paper on exactly this setting still quotes `⌈2/ε²⌉`; that supports priority but cannot prove it.

The limits are equally concrete. The dependence on `L`, `Δ` and `ε` is unchanged, the method needs a value at every query, and the formal statement is confined to `ℝ³` with normalized constants. In that dimension the true deterministic exponent is only known to lie between about 1.56 and 2, so a better algorithm could make the constant irrelevant. No lower bound for joint-oracle algorithms pins the constant either.

What can be claimed is a new certificate for unqueried points that lowers the best known leading constant from about 1.30 to about 0.99 and crosses the gradient-only barrier, with no change in rate or problem class.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**

**Confidence: medium**
