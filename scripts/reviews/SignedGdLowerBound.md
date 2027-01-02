# SignedGdLowerBound: novelty assessment

[`LongTails.Theorems.SignedGdLowerBound.result`](../../LongTails/Theorems/SignedGdLowerBound.lean) proves `NonConvergence` for [`RandomizedGdSchedule.spec`](../../LongTails/Setups/RandomizedGdSchedule.lean): for every law on real step sequences fixed before the objective (the setup's `descent law`, enforced by `allowedAlgorithm`; steps may be negative, dependent, continuous) and every call count below the budget, some finite-dimensional convex `L`-smooth `f` has expected last-iterate gap `E[f(x_n) − f(x⋆)] > ε·(L/2)‖x₀ − x⋆‖²`. The large-`n` branch is pathwise: one instance defeats every real list of length `n` ([`SignedBarrier.common`](../../LongTails/Proofs/SignedBarrier.lean)).

**Necessary budget.** With `ε` the normalized accuracy above (the only parameter; `L`, `‖x₀ − x⋆‖` are scaled out),

$$
N(\varepsilon)=\Omega\big(\varepsilon^{-1/2-\gamma}\big)\ \text{for } \varepsilon\le\varepsilon_0,\qquad N(\varepsilon)\ge\lceil(\varepsilon^{-1/2}-1)/2\rceil\ \text{for } \varepsilon_0<\varepsilon<1,
$$

where `γ = log(b/2)/(2 log 2b) > 0`, `b = 2 + ζ/3600`, `ε₀ = (2b)^{-K}` are absolute but non-explicit: `ζ` depends on a `Nat.find` constant. From the Lean definitions `ζ ≤ 10⁻⁸` and `K ≥ 2000(480000/ζ)²⁰`, so `γ < 10⁻¹²` and `ε₀ < 4^(−10²⁷⁶)`; the note's further estimate `γ < exp(−10⁹⁷)` is arithmetically consistent but outside Lean. Equivalently the normalized error is `Ω(n^{-q})` with `q = 1/(1/2+γ)`, `2 − q < 10⁻¹¹`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Drori, [arXiv:1606.01424](https://arxiv.org/abs/1606.01424), Thm 3 (J. Complexity 2017): one hard function for all gradient-span methods, hence random real GD steps | `≈ √(2/ε)` → `Ω(ε^{-1/2-γ})` for `ε ≤ ε₀`; `≈ ½ε^{-1/2}` otherwise | Factor `ε^{-γ}`, `γ < 10⁻¹²`, only for `ε ≤ ε₀`; for `ε > ε₀` **worse** by a constant `≈ 2√2` | None | None (same expected last-iterate criterion) | Narrower class: GD steps only, no momentum or span methods |
| Lee–Shugart–Altschuler–Parrilo, "Quicksilver" ([optimization-online preprint](https://optimization-online.org/wp-content/uploads/2026/12/Quicksilver-1.pdf), 31 Dec 2026), Thms 3.1–3.2: one instance, all `h ∈ [0,∞)^T`, gap `≥ ‖x₀−x⋆‖²/T^{1.49739}`. *Applies to nonnegative steps only.* | On nonnegative laws: `Ω(ε^{-0.6678})` → `Ω(ε^{-1/2-γ})` | **Worse** on the overlap: exponent `0.5+10⁻¹²` vs `0.668` | Nonnegative steps → arbitrary real steps (nested: strictly more algorithms excluded) | None; both pathwise on a common instance, so both cover prescient/adaptive step choice | Exponent loss; non-explicit constants; reuses Quicksilver's Lean-certified local ramp lemma |
| Li, "Beating the Silver Rate Takes Choice, Not Clairvoyance" (hexagon:2612.12134v1, Dec 2026), Thm 1.1 + Lemma 5.4: signed steps, `B` bits of randomness | Error `Ω(T^{-s}(1+B)^{-(2-s)})`, `s≈1.2716`, i.e. only `Ω(ε^{-1/2})` once `B ≥ T` → `Ω(ε^{-1/2-γ})` with unrestricted randomness | Exponent above `1/2` for unbounded randomness, for `ε ≤ ε₀`; Li is far stronger when `B ≪ T` | Entropy-bounded laws → all laws | None | Loses Li's bit-dependent bound |

Deterministic-schedule bounds (Jeong–Hong, [arXiv:2611.30100](https://arxiv.org/abs/2611.30100) v3, Thm 1.1, real steps, `Ω(n^{-1.2716})`; D'Ambrosio hexagon:2612.05073v1 §5) choose `f` after the schedule and do not bound randomized laws, as Quicksilver §1.2 also notes; they are not rows.

**Reduction check.** Quicksilver Thm 3.3 (and Li Thm 4.1) already prove randomized = prescient over `ℝ^T`, so reducing to a common instance is known; what is missing there is a common instance against negative steps. I found no reduction from signed to nonnegative steps: the note's example (steps `(−1,3)` solve `H(x)+0.4H(y)+z²/6` from `(2,6/7,1)` exactly, which I verified; its nonnegative impossibility I checked only in outline) shows pathwise replacement fails, and the proof's charging of reversals plus a two-coordinate detector is additional analysis over Quicksilver's local lemma. No prior repository theorem uses this setup.

**Search coverage.** 2 Jan 2027 UTC: arXiv, optimization-online, hexagonmath; read the Quicksilver, Li, D'Ambrosio PDFs and the theorem sections of Jeong–Hong and Grimmer–Shu–Wang ([arXiv:2612.42935](https://arxiv.org/abs/2612.42935), which asks for the best randomized exponent, not about negative steps). Unverified: Quicksilver's Lean repository for real-step statements, Zhang/Divilkovskiy preprints, later sections of several papers. The theorem was committed 2 Jan 2027, two days after Quicksilver, so concurrent work cannot be excluded. The note matches the Lean statement; its dimension remarks and `exp(−10⁹⁷)` estimate are not formalized.

## Conclusion

**It covers additional algorithms—negative steps—but the complexity gain is only qualitative.** The strongest baselines are Quicksilver's `T^{-1.49739}` barrier for nonnegative steps and Drori's `≈2/n²` barrier for everything in the gradient span.

| Step signs allowed | Best necessary budget before | This result |
|---|---|---|
| nonnegative, random | `Ω(ε^{-0.668})` (Quicksilver) | `Ω(ε^{-0.5-γ})`, weaker |
| real, random | `≈ √(2/ε)` (Drori) | `Ω(ε^{-0.5-γ})`, `γ < 10⁻¹²`, `ε < 4^(−10²⁷⁶)` |

So the comparison does prove something: randomized or even clairvoyant gradient descent with steps of either sign cannot reach the accelerated `n⁻²` rate, a case Quicksilver's lower bound leaves out although its duality theorem is stated for real steps. But the certified exponent differs from 2 by less than `10⁻¹¹`, and only at accuracies no computation reaches; at every practical `ε` Drori's bound is larger by a constant.

The scope gain is also narrow. Negative steps are an enlargement of an already fixed method, not a new problem class, and whether they help at all is unknown: the optimal signed exponent is only located in `[1.369, 2−10⁻¹¹)`. The literature search found no earlier signed common-instance barrier, but the window after Quicksilver is two days, so priority is plausible rather than established.

What can be claimed is a strict, astronomically small barrier below exponent two for arbitrary real random stepsizes, obtained by a nontrivial extension of Quicksilver's construction.

**Verdict: LIMITED OR INCREMENTAL NOVELTY** — **Confidence: medium**
