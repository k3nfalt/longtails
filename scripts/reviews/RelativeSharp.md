# RelativeSharp: novelty assessment

[`LongTails.Theorems.RelativeSharp.result`](../../LongTails/Theorems/RelativeSharp.lean) proves that, for a convex `L`-Lipschitz, globally `μ`-sharp objective on `ℝ^d` and a fixed map `G` with `‖G(x) − g‖ ≤ α‖g‖` for some `g ∈ ∂f(x)`, `α < μ/L`, the [geometric-step subgradient method](../../LongTails/Algorithms/RelativeSharp.lean) (step `(μ/L−α)r_t/(4L)`, `r_{t+1} = (1−(μ/L−α)²/8) r_t`, `r_0 = D`) returns a last iterate within distance `ε` of the solution set, deterministically ([setup](../../LongTails/Setups/RelativeSharp.lean)).

**Complexity.** With `D ≥ dist(x₀, X*)` and distance accuracy `ε`, the proved budget is

`N = ⌈8 log(D/ε) / (μ/L − α)²⌉ = O( L² log(D/ε) / (μ − αL)² )` subgradient-map calls for `ε < D`, and `0` for `ε ≥ D`.

No function values are used; the updates and budget need `L, μ, α, D`. The proof ([`RelativeSharpDescent.step`](../../LongTails/Proofs/RelativeSharpDescent.lean)) uses the relative model only through `‖g‖ ≤ L ⇒ ‖G − g‖ ≤ αL`, so it is an absolute-noise argument with `R = αL`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Johnstone–Moulin, [Math. Program. 180 (2020)](https://arxiv.org/abs/1704.00196), Thm 3 (DS-SG, θ=1) with §11.1 (noise `‖r_k‖ ≤ R < c`: replace `c → c−R`, `G² → 2(G²+R²)`). Direct competitor via `R = αL`, `c = μ`, `G = L`, `Ω₁ = D²`, target `ε²`, `β_ds = e`. | `O( (L²/(μ−αL)²)(1 + log(D/ε)) )` → `O( (L²/(μ−αL)²) log(D/ε) )` | None: same order. Only the additive `L²/(μ−αL)²` is saved when `D/e < ε < D`, a constant-accuracy regime. | None. The prior class is larger: any absolute error `≤ αL`, and a closed convex constraint set. | None: both need `L, μ, D` and the noise level, no function values, and give deterministic distance at a final iterate. | This result is narrower (unconstrained, relative error ⊂ absolute error `αL`). §11.1 says "one can repeat the analysis"; the substituted constant is my derivation. |
| Polyak, Math. Program. 14 (1978) 87–97, Thm 4 (Shor step `α₀q^k`), as described by Nedić–Bertsekas §1 and Johnstone–Moulin §2. | Linear convergence under bounded non-vanishing noise small relative to sharpness; explicit factor not verified (paywalled) → `O( L² log(D/ε)/(μ−αL)² )` | Not comparable until the primary statement is read; same algorithm family and noise condition. | Possibly unique sharp minimizer → sharp solution set (as described by Nedić–Bertsekas). | None established. | Primary text not accessed. |
| Nedić–Bertsekas, [Math. Program. 125 (2010)](https://web.mit.edu/dimitrib/www/sgd_noise_an6.pdf), Lemma 3.1, Assumption 3.1 (`R < μ`), Props 3.1–3.2. | No call bound: only `liminf f(x_k)` statements for constant/diminishing steps → `O( L² log(D/ε)/(μ−αL)² )` | Not comparable: asymptotic statement vs. rate. Lemma 3.1 with `R = αL` is the recursion used here. | None (solution sets and `R < μ` already present). | `liminf` objective → last-iterate distance with a rate; already supplied by the first row. | None. |
| Repository: `LongTails.Theorems.SharpLipschitzConvexRestartedSubgradient.result` (commit 2026-11-20). Special case `α = 0`, oracle returns values and exact subgradients. | `⌈4L²/μ²⌉(⌈log₂⌈μD/ε_f⌉⌉+1)` for objective gap `ε_f`; with `ε_f = με` this is `O((L²/μ²)(1+log(D/ε)))` → `O((L²/μ²) log(D/ε))` at `α = 0` | None: same order on the overlap `α = 0`. | Exact subgradients → relative error `α < μ/L`. | Objective gap → distance (stronger by sharpness; converse costs factor `L`). | Rate degrades by `(1 − αL/μ)^{-2}`. |

**Reduction check.** The result follows by substitution: `⟨G, x−z⟩ ≥ (μ−αL)·dist` and `‖G‖ ≤ 2L` turn the noisy map into an exact-subgradient problem with sharpness `μ−αL` and bound `2L`, after which the Shor–Goffin geometric step (or Johnstone–Moulin Thm 3) gives the stated count; there is no new mechanism in the upper bound. Proof ancestry: Shor/Goffin geometric steps; Davis–Drusvyatskiy–MacPhee–Paquette ([arXiv:1803.02461](https://arxiv.org/abs/1803.02461), Thm 5.1) give the same factor `1−(1−γ)(μ/L)²` for exact subgradients. Stonyakin et al. (Comput. Res. Model. 16(7), 2024, Thm 1) need `f*` and `μ > 4Δ`, a strictly worse threshold.

**Search coverage.** 2026-12-25 UTC; arXiv, journal pages and repository theorems on sharp/weakly sharp minima with inexact subgradients. Read in full text: Nedić–Bertsekas §3, Johnstone–Moulin §§2, 6, 11.1, Stonyakin et al. theorem statements; abstracts only for Wang (arXiv:2512.13863), Vasin et al. (2503.06628), Vasin–Gasnikov (2611.38643). Polyak 1978 and Polyak's 1987 book were inaccessible. The [companion note](../../LongTails/Theorems/RelativeSharp.md) itself says the upper recursion "has a classical antecedent" and locates the contribution in the separate lower bound; it cites Nedić–Bertsekas but omits Polyak 1978 and Johnstone–Moulin §11.1, which already state the rate. The theorem was introduced in commit `b9a81de5` (2026-12-25); all baselines predate it.

## Conclusion

**No — this upper bound is the known noisy-subgradient rate for sharp problems, restated with `R = αL`.**

The strongest baseline is Johnstone–Moulin (2020), Theorem 3 with §11.1: for subgradient noise bounded by `R` below the sharpness constant, every weakly-sharp result holds with sharpness `μ − R` and squared subgradient bound `2(L² + R²)`. Because a relative error `α‖g‖` is at most `αL`, this applies directly:

| | calls for `dist ≤ ε` |
|---|---|
| Johnstone–Moulin, `R = αL` | `O( (L²/(μ−αL)²)(1 + log(D/ε)) )` |
| This theorem | `⌈8 L² log(D/ε)/(μ−αL)²⌉` |

Both use only noisy subgradients, the same known parameters, and certify distance at a final iterate. The only difference is the additive `1`, which matters solely when `ε` is within a constant factor of `D`. The prior result covers a larger oracle class and constraints, so there is no scope gain either; the Lean proof never uses the relative structure beyond the bound `αL`.

What remains uncertain is only attribution: Polyak (1978) reportedly proved linear convergence of the geometric-step method under such noise, but I could not read the primary text. That affects who was first, not whether the rate was known. The value of this theorem is as the matching upper half of the pair with [`RelativeSharpLowerBound`](../../LongTails/Theorems/RelativeSharpLowerBound.lean), whose claim that the `(μ/L−α)^{-2}` loss is unavoidable is a separate result not assessed here.

What can be claimed is a clean formalized statement of a classical rate, useful as the tightness witness for the lower bound.

**Verdict: ALREADY KNOWN OR STANDARD COROLLARY**

**Confidence: high**
