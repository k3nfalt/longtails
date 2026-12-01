# Novelty assessment: RadiusAdaptiveGeneralizedAcceleration

[`result`](../../LongTails/Theorems/RadiusAdaptiveGeneralizedAcceleration.lean) proves the following for a convex C¹ function `f` on a real Hilbert space. Assume `‖∇f(x)−∇f(y)‖ ≤ (L₀+L₁ sup_{z∈[x,y]}‖∇f(z)‖)‖x−y‖` ([setup](../../LongTails/Setups/SegmentGeneralizedSmoothConvex.lean)) and that some minimizer `u` satisfies `‖x₀−u‖ ≤ R`. Then the deterministic one-gradient-per-step method [`RadiusAdaptiveDamping`](../../LongTails/Algorithms/RadiusAdaptiveDamping.lean) returns its last iterate `x_N` with `f(x_N)−f(u) ≤ ε` after `N = ⌈2²⁰(1+L₁R+√(L₀R²/ε))⌉` exact gradient calls.

**Complexity in the original parameters.** For `L₀,R,ε>0` and `L₁≥0`:

`N = O(1 + L₁R + √(L₀R²/ε))`.

Here `L₀,L₁` are the smoothness constants, `R` bounds the initial distance to a minimizer, and `ε` is the target objective gap. The updates use only `x₀,L₀,L₁`; `R` and `ε` enter only through the stopping count.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Rudomanov–Fomin–Gasnikov–Stonyakin, *Descending Everest I*, [arXiv 2610.21461](https://arxiv.org/abs/2610.21461), Thm 3.7 (v1 15 Oct 2026, v2 5 Nov 2026; preprint, prior). Direct competitor: same class (Def. 2.1), gradient-only, line-search calls counted. | `5√(L₀R²/ε)+240(1+L₁R)log₂(64(1+L₁R))+2` → `O(1+L₁R+√(L₀R²/ε))` | Removes `log(2+L₁R)` from the `L₁R` term. The order gain requires `L₁R→∞` and `√(L₀R²/ε)=o(L₁R log(L₁R))`. The full `Θ(log(2+L₁R))` factor is gained when `√(L₀R²/ε) ≤ L₁R`. Same order when `√(L₀R²/ε) ≳ L₁R log(2+L₁R)`. | None: same class. Their `L₁→1/R` substitution already covers `L₁R<1`. | Their SHERPA/CRUISE stages use `L₀,L₁,R,ε` in the updates. Here `R,ε` are unknown to the updates but still needed for the stopping count. Both outputs are last-iterate objective gaps. | No inner line search. The universal constant is `2²⁰` versus 240 (and 5 on the accuracy term), so the gain is asymptotic only: numerically it needs `log₂(64(1+L₁R)) ≳ 4·10³`. |
| Repository [`RadiusFreeGeneralizedAccelerated.result`](../../LongTails/Theorems/RadiusFreeGeneralizedAccelerated.lean) (2026-11-01; a SHERPA-type construction) | `64√(L₀R²/ε)+32768(1+L₁R)log(2+L₁R)` → `O(1+L₁R+√(L₀R²/ε))` | The same log removal under the same regime conditions as row 1. | Pointwise `‖D∇f(x)‖ ≤ L₀+L₁‖∇f(x)‖` (differentiable gradient) with `L₁>0` → segment condition (C¹ only) with `L₁≥0`. This newly covers, e.g., losses containing `max(t,0)²/2`. The old class is contained in the new one by the mean-value inequality. | Same as row 1. | Same large constant. |
| Δ-aware acceleration: Vankov et al. [arXiv 2410.10800](https://arxiv.org/abs/2410.10800); repository [`GeneralizedAcceleratedConvex.result`](../../LongTails/Theorems/GeneralizedAcceleratedConvex.lean) (2026-10-14). Special-case baseline: requires a known gap bound `Δ ≥ f(x₀)−f*`. | `O(1+√(L₀R²/ε)+(L₁R)^{2/3}log(4+4Δ/ε))` → `O(1+L₁R+√(L₀R²/ε))` | Not comparable without `Δ`. With only radius information, `f=(L₀/L₁²)(cosh(L₁x)−1)` gives `log(Δ/ε) ≈ L₁R`, so the Δ-aware term becomes `(L₁R)^{5/3}` and this result is better. The Δ-aware bound is better whenever `log(4+4Δ/ε) ≲ (L₁R)^{1/3}`. | No `Δ` input needed. | `Δ` is not needed for the updates or for stopping. | Loses to Δ-aware methods when a small `Δ` is known. Everest I, Table 1/B.3, shows `(L₁R)^{2/3}` is the relevant order under such extra gap information. |

**Reduction and mechanism.** I found no reduction to known results. Everest I builds its log factor into the line-search stage and states in §5 that whether the large-gradient regime can be passed in `O(1+L₁R)` calls without line search is open. Tyurin's [2508.06884](https://arxiv.org/abs/2508.06884) Thm 4.3 still has an `L₁R·log(min{L₁²Δ/L₀, Δ/ε})` term and needs `Γ₀`, which is based on `Δ`. The new ingredients are:
- a "support-surplus" rebate `P = θ/(L₁‖g‖)`;
- an exponentially small, slowly shrinking trial floor;
- terminal-window counting.

**Proof ancestry.** Partial-step damping comes from Carmon–Hausler–Jambulapati–Jin–Sidford ([NeurIPS 2022](https://arxiv.org/abs/2205.15371), Alg. 1). Their movement bound alone retains a log factor. I read the proof modules only at the statement level, and I did not run a build or the comparator.

**Lower bound.** The repository's [`LogFreeGeneralizedSmoothLowerBound.result`](../../LongTails/Theorems/LogFreeGeneralizedSmoothLowerBound.lean) (2026-11-18) gives `Ω(√(L₀R²/ε)+L₁R)` for randomized algorithms with expected-gap accuracy. It requires `ε ≤ L₀R²/16` and `d ≥ 2⁴⁴(1+L₁R+√(L₀R²/ε))⁵`. Its instances lie in the pointwise subclass, and its algorithms see more public information, so it applies here. The upper bound is therefore order-optimal in that high-dimensional regime. Everest I's own lower bound (Thm 4.10) is weaker by `√log`. Low-dimensional optimality is open.

**Search coverage.** Searched on 2026-12-01: arXiv, the ICML 2026 listing, and ICLR 2025 proceedings, covering (L₀,L₁)/ℓ-smooth acceleration. I read Everest I v2 (HTML; Appendix B only in summary) and Tyurin 2508.06884 v2 and Lobanov [2608.04884](https://arxiv.org/abs/2608.04884) v2 (HTML; later sections only via summaries). The PDFs were unreadable. The companion note's citations and its Everest I characterization check out. The theorem was introduced in commit `aacc601d` (2026-12-01), after Everest I v1/v2. I found no log-free competitor before or after that date.

## Conclusion

**Yes: it gives a better complexity bound, removing a logarithm in the large-gradient regime.** The strongest baseline is Everest I, Thm 3.7, which covers the same class, the same gradient oracle, and the same last-iterate accuracy:

| | gradient calls |
|---|---|
| Everest I (Oct 2026) | `O(√(L₀R²/ε) + (1+L₁R)·log(2+L₁R))` |
| this result | `O(√(L₀R²/ε) + 1 + L₁R)` |

The gain is a `Θ(log(2+L₁R))` factor when `√(L₀R²/ε) ≤ L₁R`. More generally, a gain exists whenever `L₁R→∞` and `√(L₀R²/ε) = o(L₁R log L₁R)`. When the accuracy term dominates, the two bounds have the same order. The constant `2²⁰` makes the gain purely asymptotic. With a known small initial gap, methods costing `(L₁R)^{2/3}log(Δ/ε)` remain better.

The improvement is not cosmetic. Everest I explicitly lists removing this logarithm without line search as open. The repository's earlier lower bound `Ω(√(L₀R²/ε)+L₁R)` shows that the new bound is order-optimal in high dimension, so the radius-only oracle complexity is settled up to constants there. A further bonus is that the updates need neither `R` nor `ε`.

Priority beyond my search is not established, and I have not independently checked the proof's correctness. What can be claimed is the first line-search-free accelerated method whose gradient complexity `O(1+L₁R+√(L₀R²/ε))` matches the known lower bound for radius-only (L₀,L₁)-smooth convex minimization.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
