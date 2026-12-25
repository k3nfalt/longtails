# Novelty assessment: RelativeGradientBitsLowerBound

[`result`](../../LongTails/Theorems/RelativeGradientBitsLowerBound.lean) is a `NonConvergence` statement on [HighDimensionalRelativeGradientBits](../../LongTails/Setups/HighDimensionalRelativeGradientBits.lean), a parameter restriction of [RelativeGradientBits](../../LongTails/Setups/RelativeGradientBits.lean): every randomized algorithm (no `allowedAlgorithm`) fails to reach `∫‖∇f(x̂)‖ ≤ ε` on some admissible two-client instance, fixed before the seed, at every call budget up to `⌊min{1/ρ, 1+d/B}·LΔ/(2¹²⁸ε²)⌋`. The matching algorithm is [`solver`](../../LongTails/Algorithms/RelativeGradientBits.lean), used by the companion upper theorem.

**What is proved.** `f = (H+K)/2` on ℝ^d; `H` and `K = 2f−H` are bounded below with L-Lipschitz gradients, `f(x₀) − inf f ≤ Δ`, and `‖∇H(x) − ∇f(x)‖² ≤ (1−ρ)‖∇f(x)‖²` everywhere, `0 < ρ ≤ 1` (no additive heterogeneity term, so all stationary points are shared). One call at a point `x` returns `(∇H(x), H(x))` in full plus one of `2^B` words computed by an algorithm-chosen, adaptive encoder from the local pair and `(f(x), ∇f(x))`. Cost is the number of such paired calls. Necessary budget:

  N = Ω( min{1/ρ, 1 + d/B} · LΔ/ε² ),

valid only when `LΔ ≥ 2¹²⁰ε²` and `2048·⌊min{1/ρ,1+d/B}·LΔ/(2¹²⁰ε²)⌋·(⌊log₂d⌋+2) ≤ ⌊d/2⌋`, i.e. `d ≳ min{1/ρ,1+d/B}·(LΔ/ε²)·log d`. The companion [upper bound](../../LongTails/Theorems/RelativeGradientBits.lean) is `min{⌈3LΔ/(ρε²)⌉, ⌈5d/B⌉⌈6LΔ/ε²⌉} = O(min{1/ρ,1+d/B}·LΔ/ε²)` for all parameters, so the two agree up to a constant of order 2¹³³ on the valid range.

**Boundary checks.** (i) On the bit-dominated side (`1+d/B ≤ 1/ρ`) the dimension condition forces `B ≳ 2⁻¹⁰⁸(LΔ/ε²)·log d`: messages must be longer than a constant times the full-information iteration count. Small `B` is covered only on the local side `1/ρ ≤ 1+d/B`, where the bound is `Ω(LΔ/(ρε²))`. (ii) No Lean lemma certifies nonemptiness; I checked by hand that `d=j⁴, LΔ/ε²=j, B=j², ρ∈{j⁻¹,j⁻²,j⁻³}` is valid for `j ≥ 2¹²⁰` and gives orders `j², j³, j³`, so both branches occur. (iii) Every local gradient is charged. On the hard instance `H = F + ρ(G − bM)` the local loss exposes the long chain `F`, so free extra local queries would defeat the construction; the theorem says nothing about uplink-only cost.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Carmon–Duchi–Hinder–Sidford, [arXiv:1710.11606](https://arxiv.org/abs/1710.11606) (Math. Prog. 2020), randomized first-order bound. Transfers: `H=K=f` is admissible for every ρ and each reply is a function of `(f,∇f)`. The only prior lower bound I found that applies to the full setup. | Ω(LΔ/ε²) → Ω(min{1/ρ,1+d/B}·LΔ/ε²) | Larger by the factor min{1/ρ,1+d/B}; nontrivial when ρ < 1 and B < d. Example above: `j → j²` or `j³`. | None (subclass of the smooth class) | None | Needs `d ≳ min{1/ρ,1+d/B}(LΔ/ε²)log d` and `LΔ/ε² ≥ 2¹²⁰`; no gain at ρ=1 or B ≥ d. |
| Repository `LongTails.Theorems.BitBudgetedSmoothNonconvexLowerBound.result` (2026-12-02). **Special case, weaker oracle** (B bits only, no local gradient); does not transfer. | Ω((1+d/B)LΔ/ε²) → same order here when `1+d/B ≤ 1/ρ`; Ω(LΔ/(ρε²)) otherwise | Not comparable as a baseline: a bound for a weaker oracle. New information: a ρ-accurate smooth local gradient saves nothing until `ρ ≳ B/d`. | Bit-only single loss → bits plus an exact local first-order pair | None | Dimension requirement tightens from `d ≳ (LΔ/ε²)log d`, losing fixed `B` on the bit side. |
| Repository `LongTails.Theorems.BiasedNoiseLowerBound.result` (2026-11-26) at zero noise and zero additive bias, `m = 1−ρ`. **Different oracle** (adversarial switching field, not a gradient; no bits); does not transfer. | Ω(LΔ/(ρε²)) → Ω(LΔ/(ρε²)) when `1/ρ ≤ 1+d/B` | Not comparable; same order survives although every call also carries B exact-information bits, for `B ≲ ρd`. | Arbitrary biased field → gradient of a smooth, bounded-below client loss | None | Two-client structure; high dimension. |
| Upper side: Ortega–Huang–Li–Jafarkhani, CAFe-S, [arXiv:2512.22623v2](https://arxiv.org/abs/2512.22623v2) (17 Feb 2026), Thm 3 / (10), one client, `G²B² = 1−ρ`. | Rounds `O(LΔ/(ε²(1−ω(1−ρ))))` for a contractive compressor with parameter ω (no bit count stated) → Ω(min{1/ρ,1+d/B}LΔ/ε²) for any B-bit encoder | Not comparable: an upper bound in compressor units. With the heuristic `1−ω ≈ min{1,B/d}` it has the same order, so this converse says that shape cannot be beaten. | Converse covers arbitrary adaptive codes | None | CAFe-S handles N clients; the paper's first 40% (through Thm 3) contains no converse, remainder unread. |

**Reduction check.** Lower bounds for weaker oracles do not transfer, and the obvious embeddings fail: `H = cf` satisfies the ρ-condition but reveals `∇f`, and a flat `H` needs ρ = 0. Combining the two repository bounds therefore gives nothing beyond Carmon's Ω(LΔ/ε²). The new step is making the masked client a genuine smooth, bounded-below loss satisfying relative dissimilarity globally (smooth cutoff with a value-bounded mask), with separate counting for the two chains. **Proof ancestry:** the bit-only hard family and fibre counting (`Proofs/BitBudgetInstance`, itself after Xia–Yuan, arXiv:2610.19652) and the slack-hiding idea of the relative-bias bound.

**Search coverage.** Searched 2026-12-25 (UTC): arXiv/proceedings for compression lower bounds with side information, server data, similarity, and bit-limited oracles. Read: CAFe-S v2 through Thm 3; Mayekar–Jha–Suresh–Tyagi, arXiv:2011.12160v2, Thm 5.1 (convex, stochastic, `∝ σ`, vanishes for exact gradients). From abstracts or the earlier repository review only: Huang et al. (arXiv:2206.03665), He et al. (arXiv:2305.07612), Kim (arXiv:2606.00703). Not verified: the note's "Thm III.1" (ISIT PDF unreadable), Xia–Yuan "Thm 2.3" (numbering already questioned in the earlier review), Carmon's theorem number, forward citations of 2026 preprints. The note's "Θ(rT)" should be read with boundary check (i).

## Conclusion

**Yes — this is a new, larger lower bound, matched by a simple upper bound, for a setup the repository itself introduced.** The only earlier bound that applies is the classical full-information one of Carmon et al.

| | necessary paired calls |
|---|---|
| prior (Carmon et al.) | Ω(LΔ/ε²) |
| this result | Ω(min{1/ρ, 1+d/B}·LΔ/ε²) |
| upper bound (same commit) | O(min{1/ρ, 1+d/B}·LΔ/ε²) |

The gain is the factor min{1/ρ, 1+d/B}, polynomial whenever the local gradient is inaccurate (ρ ≪ 1) and messages are short (B ≪ d). In plain terms: a server holding a relatively accurate local gradient and a B-bit uplink cannot do better, in order, than either ignoring the uplink or ignoring the local loss. I could not derive this from the repository's bit-only and relative-bias bounds, since both concern weaker or different oracles and the natural embeddings leak the answer.

Three limits matter. The bound needs dimension above `min{1/ρ,1+d/B}(LΔ/ε²)log d`, which on the bit-dominated side forces messages of at least order `(LΔ/ε²)log d` bits; constants differ by about 2¹³³. The heterogeneity model has no additive term and every local gradient is charged, so nothing is shown for uplink-only cost with free local computation. The problem class is new and motivated by server-guided compression (CAFe-S), but its significance rests on that motivation, not on an established open question.

The comparison proves the gain over the applicable baseline; priority rests on a search of very recent, partly unread literature. What can be claimed is a tight high-dimensional round complexity for one-gradient-plus-B-bits rounds, with a nonroutine hard instance.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED** — **Confidence: medium**
