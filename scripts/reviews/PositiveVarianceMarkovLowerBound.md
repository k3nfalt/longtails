# Novelty assessment: PositiveVarianceMarkovLowerBound

[The theorem](../../LongTails/Theorems/PositiveVarianceMarkovLowerBound.lean) proves `NonConvergence` on [this parameter range](../../LongTails/Setups/HighDimensionalPositiveVarianceMarkov.lean) of the [single-trajectory Markov oracle](../../LongTails/Setups/MarkovSmoothNonconvex.lean): every randomized adaptive algorithm (arbitrary queries and output, no span restriction) making at most `⌊τLΔ·max(4096ε,σ)²/(2⁵⁶ε⁴)⌋` calls fails `E‖∇f(X)‖ ≤ ε` on some admissible instance fixed before the seeds. There is no solving algorithm in this file; the hard family is in [MarkovOmissionOracle](../../LongTails/Proofs/MarkovOmissionOracle.lean), and the paired upper bound is [PositiveVarianceMarkov](../../LongTails/Theorems/PositiveVarianceMarkov.lean).

**Necessary oracle calls:**

  Ω( τ · LΔ/ε² · (1 + σ²/ε²) )

`L` is the gradient-Lipschitz constant, `Δ ≥ f(x₀) − inf f`, `ε` the target accuracy and `τ ≥ 1` the scale in `sup_z TV(Pᵗ(z,·),π) ≤ 2e^{−t/τ}`. `σ² > 0` bounds the variance of the reply **under the stationary law only**; the chain starts stationary. Domain: `LΔ ≥ 2²⁶ε²`, and dimension `d ≥ 2⁴⁰(1+τLΔσ²/ε⁴)⁴` if `σ ≥ 4096ε`, otherwise `d ≥ (depth+1)(1+width·labels)`. Expanding the setup definitions, I get the second threshold of order `τ¹⁹(LΔ/ε²)⁶⁵(ε²/σ²)⁹`, which diverges as `σ → 0`.

The branch `σ ≥ 4096ε` only calls the repository's earlier theorem. The new content is the branch `0 < σ < 4096ε`, where the bound is `Ω(τLΔ/ε²)`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repository: `LongTails.Theorems.MarkovNonconvexStationarityLowerBound.result` ([file](../../LongTails/Theorems/MarkovNonconvexStationarityLowerBound.lean), 2026-11-18). Identical oracle, but only `σ ≥ 4096ε`. | Ω(τLΔσ²/ε⁴), nothing for `σ < 4096ε` → Ω(τLΔ/ε²·(1+σ²/ε²)) for all `σ > 0` | Same order for `σ ≥ 4096ε`. For `σ < 4096ε`: the first bound with a `τ` factor. | `σ ≥ 4096ε` → every `σ > 0` | None | Dimension threshold grows from quartic in the budget to about `τ¹⁹(LΔ/ε²)⁶⁵(ε²/σ²)⁹`. |
| **IID special case** (admissible for every `τ ≥ 1`): Arjevani et al., *Math. Program.* 2023, [Thm 3](https://arxiv.org/pdf/1912.02365v2), with the deterministic bound of Carmon et al. | Ω(LΔ/ε²·(1+σ²/ε²)) → Ω(τLΔ/ε²·(1+σ²/ε²)) | Factor `τ`. For `σ < 4096ε` this is the only earlier bound that applies to this class. | IID samples → Markov stream with mixing scale `τ` | None: both cover all randomized algorithms and expected norm | Very large dimension; constant `2⁻³²` in the low-noise branch. |
| **Different chain class, restricted algorithms**: Sun & Wei, [NeurIPS 2025](https://proceedings.neurips.cc/paper_files/paper/2025/file/1cdbce34681a3aaa0154b300706743d8-Paper-Conference.pdf), Thm 3.1. Hitting time `τ_h`, zero-respecting algorithms, same stationary-variance Assumption 2.3. | Displayed: Ω(τ_h LΔ/ε² + τ_h σ²·min{σ²,LΔ}/ε⁴) "for any σ > 0". Proved (App. B, eqs. 14–15): `τ_h(d−1)/(4q)` with `d ≍ min{LΔ/ε², σ²/ε²}` and `1/q = 1+O(σ²/ε²)`, which is empty once `σ²/ε²` is below a constant → Ω(τLΔ/ε²·(1+σ²/ε²)) | Not comparable: hitting-time and mixing-time classes are not nested. Their proof gives no `τ_h LΔ/ε²` term for `σ² ≪ LΔ`. | Hitting time → total-variation mixing (incomparable) | Zero-respecting → all randomized adaptive algorithms | Their construction needs no huge dimension. |

**The displayed Sun–Wei term cannot hold at small noise in their own class.** If the hitting time is at most `h`, every state has stationary mass at least about `1/(4h)`. The stationary variance bound then forces every reply to be within about `2σ√h` of the gradient. When that is below `ε/4`, plain gradient descent, which is zero-respecting, needs only `O(LΔ/ε²)` calls. I checked this argument by hand; it is not formalized. So the `τ` factor at small noise is specific to mixing-time classes, where rare states may carry large errors.

**Reduction check.** I found no standard reduction to the low-noise bound:
- Hardness at a larger `σ` does not transfer down, because the smaller-`σ` class is contained in the larger one.
- Rescaling `f` leaves `σ/ε` fixed.
- Masking gradient coordinates, as in the repository's parity bound or in Beznosikov et al., costs variance of order `ε²` and so needs `σ ≳ ε`.

The new mechanism is a state that leaks an accurate approximation of the hidden direction and blocks exactly the queries that exploit it. This event is rare for each fixed query but likely along the adaptive trajectory.

**Proof ancestry.** Zero-chains and direction hiding come from Carmon et al. and Arjevani et al.; the hold-or-refresh chain comes from the repository's parity bound. As a conceptual precedent, [Beznosikov et al., NeurIPS 2023](https://arxiv.org/pdf/2305.15938v2), Thm 2 and Lemma 7, prove Ω(τ√(L/μ)·log(1/ε)) for strongly convex problems. Their noise is relative to the gradient in every state (`δ = 1`, `σ = 0`), a class not comparable with small additive variance. Their Prop. 2 (`δ = 0`) has `τ` only additively.

**Search coverage (2026-12-25 UTC).** The theorem entered in commit `507c33cb` today, so every cited source is prior.
- Read in full text: Sun–Wei NeurIPS 2025 (Thm 3.1, Assumption 2.3, App. A.1 and B), Beznosikov et al. (A3–A4, §2.2, Cor. 2), and Even, ICML 2023, Thm 1 (hitting time, per-node black-box algorithms, no dissimilarity bound).
- Not re-read: Arjevani et al. and Carmon et al. (standard statements), and Sun–Wei ICML 2025 (taken from the earlier repository review).
- Seen only through search snippets: [arXiv:2607.25785](https://arxiv.org/abs/2607.25785), [arXiv:2606.26316](https://arxiv.org/abs/2606.26316) and Nagaraj et al., NeurIPS 2020. I could not open Podzorova et al., NeurIPS 2026.
- I did not build the Lean proof or run the axiom audit.

The companion note's reading of Sun–Wei's equations (14)–(15) is correct. Its word "tight" means agreement with the upper bound up to universal constants as large as about `2⁷⁰`, only for `LΔ ≥ 2²⁶ε²` and above the dimension threshold.

**Conclusion**

**Yes: this is a new and larger lower bound in the low-noise regime, showing that the mixing time multiplies the optimization term at every positive noise level.**

Before this theorem, for `σ < 4096ε` the only lower bound that applied to this oracle was the IID one of Arjevani et al. and Carmon et al.:

| Regime | Best earlier lower bound | This theorem | Paired upper bound |
|---|---|---|---|
| `σ < 4096ε` | Ω(LΔ/ε²) | Ω(τLΔ/ε²) | O(τLΔ/ε²) |
| `σ ≥ 4096ε` | Ω(τLΔσ²/ε⁴) (repository, 2026-11-18) | same | O(τLΔσ²/ε⁴) |

For example, with `L = ε = 1`, `Δ = τ = T` and `σ = T⁻²`, the necessary cost is of order `T²`, against `T` for fresh samples. The closest published statement is Sun–Wei's Theorem 3.1, which displays a `τ_h LΔ/ε²` term. Its proof gives that term only when `σ² ≳ LΔ`, for zero-respecting algorithms, and in a hitting-time class where gradient descent beats it at small noise.

The gain has real limits. The dimension must exceed about `τ¹⁹(LΔ/ε²)⁶⁵(ε²/σ²)⁹`, so nothing is shown in a fixed dimension as `σ → 0`. The hard replies are not gradients of smooth sample losses and are far from the gradient on rare states. With errors bounded in every state the penalty disappears.

The comparison proves a factor-`τ` larger necessary budget than any earlier bound I could verify. Priority rests on my search finding no earlier `Ω(τLΔ/ε²)` bound for mixing-time classes, which is not proof of absence. What can be claimed is that the stationary-variance Markov model has complexity `Θ(τLΔ/ε²·(1+σ²/ε²))` in sufficiently high dimension, including the small-noise case.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
