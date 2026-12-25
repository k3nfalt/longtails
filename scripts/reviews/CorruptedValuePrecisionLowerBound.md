# Novelty assessment: CorruptedValuePrecisionLowerBound

[`CorruptedValuePrecisionLowerBound.result`](../../LongTails/Theorems/CorruptedValuePrecisionLowerBound.lean) is a `NonConvergence` statement for [`HighDimensionalCorruptedValuePrecision.spec`](../../LongTails/Setups/HighDimensionalCorruptedValuePrecision.lean) (oracle model in [`CorruptedValuePrecision`](../../LongTails/Setups/CorruptedValuePrecision.lean)): for every randomized algorithm and every call count below the threshold there is an `L`-smooth objective and an admissible oracle, fixed independently of the seed, for which the outer probability of `‖∇f(output)‖ > ε` exceeds the allowed failure level in `[0,1/4]`. No solving algorithm is constructed; the hard instances are in [`PrecisionDelay`](../../LongTails/Proofs/PrecisionDelay.lean) and [`PrecisionPulse`](../../LongTails/Proofs/PrecisionPulse.lean).

**Necessary budget.** With `L` the gradient-Lipschitz constant, `Δ ≥ f(x₀) − inf f`, `ε` the gradient-norm tolerance, `η` the error of a clean function value, and `k` the number of joint value–gradient replies that may be arbitrary:

  Ω( k + LΔ/ε² + k·√(L·min{η,Δ})/ε )  joint calls,

exactly `max{k + ⌊LΔ/(2²⁵ε²)⌋, ⌊k√(L·min{η,Δ})/(128ε)⌋} + 1`. Valid parameters: `L, ε > 0`, `η ≥ 0`, `LΔ/ε² ≥ 2²⁶`, `d ≥ 2³²(1+⌊LΔ/(2²⁵ε²)⌋)⁴`, any `k`. The regime is nonempty (e.g. `L = ε = 1`, `Δ = 2²⁶`, `d = 2³²·3⁴`). Clean gradients in the hard instances are exact; the model only requires a fixed map within `ε/8`.

**Hard instances.** (a) `N ≤ k + ⌊T/2²⁵⌋`: the first `min{k,N}` replies are zero, then the repository's hidden chain. (b) `k < N ≤ k√(LD)/(128ε)`, `D = min{η,Δ}`: a one-dimensional periodic sawtooth of amplitude `D/2` with `M ≈ √(LD)/(16ε)` candidate pulse positions; gradient norm is `≥ 2ε` outside the pulse; the value `0` is always clean; the adversary returns the common off-pulse pair on the first `k` pulse visits. Pigeonhole over the all-common reference run leaves at least half the phases undetected for every seed.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Carmon–Duchi–Hinder–Sidford, [arXiv 1710.11606v3](https://arxiv.org/abs/1710.11606v3), Math. Program. 2020, **Thm 2**. Special case `k = 0` only. | Ω(LΔ/ε²) → Ω(k + LΔ/ε² + k√(L·min{η,Δ})/ε) | None at `k = 0`: same order. | Clean oracle → up to `k` arbitrary replies, value error `η`; classes nested. | None | Dimension `(LΔ/ε²)⁴` here vs `T² log T`; constants `2⁻²⁵`. |
| Repository: `CorruptedFirstOrderLowerBound.result`, [file](../../LongTails/Theorems/CorruptedFirstOrderLowerBound.lean), commit `dc759af6`, 2026-11-19. Stated for `η = ε²/(128L)`; its instances stay admissible for every larger `η`, and exact-value delay covers smaller `η`. | Ω(k + LΔ/ε²) → Ω(k + LΔ/ε² + k√(L·min{η,Δ})/ε) | Larger by the factor `min{√(L·min{η,Δ})/ε, k√(L·min{η,Δ})·ε/(LΔ)}` when `min{η,Δ} ≫ ε²/L` and `k ≫ √L·Δ/(ε√min{η,Δ})`. E.g. `k = T = LΔ/ε²`, `η = Δ`: `T → T^{3/2}`. None otherwise. | Fixed value tolerance → free parameter `η ≥ 0`. | None | Same dimension and `T ≥ 2²⁶` restrictions. |
| Chewi–Bubeck–Salim, [ALT 2023](https://proceedings.mlr.press/v201/chewi23a.html), **Thm 2** (§2.1; verified on ar5iv 2209.07513). Special case: gradient-only, clean (`k = 0`); embeds here only when values are uninformative, `η ≳ Δ`. | Ω(√(LΔ)/ε) randomized, any `d ≥ 1` → Ω(k√(LΔ)/ε + k + LΔ/ε²) at `η ≥ Δ` | Factor `k` on the search term for `k ≥ 1`; their term alone is dominated by `LΔ/ε²` in high dimension. | Exact gradient-only oracle → gradients with `≤ k` lies plus `η`-coarse values; amplitude reduced from `Δ` to `min{η,Δ}`. | None (they require success probability 1/2; here failure `> 1/4`). | Their bound holds in `d = 1`; the public theorem here assumes high dimension although the pulse is one-dimensional. |

**Reduction check.** The delay branch is the earlier repository result (itself a composition with Carmon et al.). The pulse branch is not a black-box corollary of a stated theorem, but it is a short modification of Chewi–Bubeck–Salim's hidden-window family: run it at gap `min{η,Δ}` (admissible since `≤ Δ`, and the bounded periodic profile hides inside the value error), let the adversary deny the first `k` window hits, and count: `N` reference queries hit at most `N/(k+1)` windows more than `k` times, so `N ≳ k√(L·min{η,Δ})/ε`. Proof ancestry: the window family (Chewi et al.), repository pulse lemmas `StationarityPulse` (2026-12-12), and classical searching-with-lies counting; the new step is fitting one amplitude under both the gap and the value tolerance.

**Search coverage.** 2026-12-25 (UTC): arXiv/PMLR/NeurIPS searches on corrupted, faulty or lying first-order oracles, inexact-value lower bounds, searching with lies, and 2026 one-dimensional stationarity work ([Zhou–Suzuki, arXiv 2610.16295](https://arxiv.org/abs/2610.16295), abstract only). No prior lower bound for this `k`-corruption, `η`-value model was found; the model itself originates in this repository (2026-11-19). [Zhang–Cutkosky, ICML 2025](https://proceedings.mlr.press/v267/zhang25o.html) (regret lower bound additive in `k`) was seen only through summaries; Chewi et al.'s appendix proofs were not read verbatim. The companion note matches the Lean statement; its remark that multiplying a clean bound by `k` does not give the term is correct only for black-box use, since Chewi et al.'s family does give it directly. No build or axiom audit was run.

## Conclusion

**The necessary budget is genuinely larger than earlier bounds in a stated regime, but the gain comes from a short adaptation of a known hard family inside a repository-defined oracle model.**

The strongest earlier lower bound for this model is the repository's own `Ω(k + LΔ/ε²)`; the new theorem adds one term:

| | necessary joint calls |
|---|---|
| before | `k + LΔ/ε²` |
| after | `k + LΔ/ε² + k√(L·min{η,Δ})/ε` |

The extra term dominates when values are much coarser than one gradient step can resolve (`min{η,Δ} ≫ ε²/L`) and corruptions are numerous (`k ≫ √L·Δ/(ε√min{η,Δ})`); with `k = LΔ/ε² = T` and `η = Δ` the bound rises from `T` to `T^{3/2}`. Elsewhere, including `k = 0` or `η ≲ ε²/L`, nothing changes. Together with the paired upper bound `O(1 + LΔ/ε² + k(1+√(L·min{η,Δ})/ε))` it captures every term up to universal constants, but only for `LΔ/ε² ≥ 2²⁶` and dimension of order `(LΔ/ε²)⁴`.

The comparison establishes the gain; the literature search only fails to find a competitor, which is unsurprising because the corruption-count model with repeatable clean gradients was introduced here a month ago and has no independently documented application. Technically, the new term is Chewi–Bubeck–Salim's randomized hidden-window bound `Ω(√(LΔ)/ε)` rescaled to amplitude `min{η,Δ}` and multiplied by `k` through an elementary lie-masking count. That is why the gain, although polynomial, is modest as a standalone contribution.

What can be claimed is a correct matching converse showing that coarse values force a multiplicative `k·√(Lη)/ε` price in this model; the substantive content of the pair lies in the upper bound.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
