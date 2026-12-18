# Novelty assessment: `PlanarTunedSeparatorGD`

[`OracleTemplate.PlanarTunedSeparatorGD.result`](../../LongTails/Theorems/PlanarTunedSeparatorGD.lean) proves the following. Take any planar dataset (`d = 2`) with `n ≥ 128` rows, margin exactly `γ > 0`, and radius exactly `R ≥ 8γ`. Run constant-step GD on the mean logistic loss from `w₀ = 0` with step `η = n/γ²`, freezing once the separation bit is true. The returned iterate then strictly separates the data deterministically ([setup](../../LongTails/Setups/PlanarTunedSeparatorGD.lean), [base setup/GD](../../LongTails/Setups/TunedSeparatorGD.lean), [algorithm](../../LongTails/Algorithms/PlanarTunedSeparatorGD.lean)).

**Proved complexity.** Each oracle call returns the exact full logistic gradient and the bit "all signed scores are positive". Here `n` is the number of samples, `R = maxᵢ‖yᵢxᵢ‖`, and `γ` is the margin. The proved budget is

$$\Bigl\lfloor 128\bigl(nR/\gamma + (R/\gamma)^2\log n\bigr)\Bigr\rfloor = O\bigl(nR/\gamma + (R^2/\gamma^2)\log n\bigr)\ \text{calls},\qquad n\ge128,\ R\ge 8\gamma .$$

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Gradient-normalized GD `w⁺ = w − η∇L/‖∇L‖` from `0`, using the same oracle. This is Tyurin's Thm 6.1 proof ([arXiv 2412.08424](https://arxiv.org/abs/2412.08424), AAAI 2025) with `‖∇L‖` replacing his sigmoid-weight normalizer; derivation checked below. | `≤ (R²/γ²)(1 + 2log(2n)/(ηγ))`, so `≤ 3R²/γ²` at `η = log(2n)/γ`, in any `d` → `O(nR/γ + (R²/γ²)log n)` | **Worse** for every admissible `n, R, γ`, by a factor `Θ(log n + nγ/R)`. | None. The baseline covers every dimension, while this result requires `d = 2`. | None. Both use a fixed public step, return the last iterate, and need no loss values. | Restricted to the constant-step GD family. This baseline lies outside the setup's `allowedAlgorithm`, but it is still a GD-type method with the identical oracle. |
| Adaptive GD `η_t ≈ η/L(w_t)`: Zhang–Wu–Lin–Bartlett, Thm 2.1 ([arXiv 2504.04105](https://arxiv.org/abs/2504.04105), v1 Apr 2025; [JMLR 27](https://jmlr.org/papers/v27/25-1941.html)). Stronger oracle: needs loss values. | `O(R²/γ²)` (averaged iterate; separation once `exp(−γ²η/4R²)<log2/n`) → `O(nR/γ + (R²/γ²)log n)` | **Worse**, same factor as above. | None. | None. Theirs uses the averaged iterate; this result uses the last iterate. Row 1 already gives a last-iterate bound with this oracle. | The baseline needs `L(w_t)`, which is not in this oracle. |
| Constant-step GD, `d = 2`, `η ≥ max(n, 32(R/γ)²log(256R²/γ²))` (rescaled): Crawshaw–Liu, Thm 2.1 ([arXiv 2602.12471](https://arxiv.org/abs/2602.12471), v1 12 Feb 2026; [COLT 2026](https://proceedings.mlr.press/v336/crawshaw26a.html)). This is the same method class in the same dimension. | `O(nR/γ + (R²/γ²)log(R/γ))` → `O(nR/γ + (R²/γ²)log n)`. Their stable-phase time is a first-separation time, because `F ≤ 1/(8η) ≤ 1/(8n)` forces every loss below `log 2`. | Gain of order `log(R/γ)/log n` exactly when `log n = o(log(R/γ))`. For example, at fixed `n`, `O(r² log r) → O(r²)` with `r = R/γ`. **Worse** by up to a `log n / log r` factor when `n ≥ r`, where the `nr` term dominates both bounds. | None. | None. Both are last-iterate first-separation guarantees. | Requires `n ≥ 128` and `R ≥ 8γ`. Says nothing about loss after separation, whereas CL also bound loss. |

**Reduction check.** Let `G = (1/n)Σσ(−⟨w,zᵢ⟩)` and let `u` be the margin direction. Then `γG ≤ ⟨−∇L,u⟩ ≤ ‖∇L‖ ≤ RG`. Since `σ(−s) ≤ e^{−s}`, Jensen's inequality gives `⟨w,−∇L⟩ ≤ G log(1/G) ≤ G log(2n)` before separation. These bounds yield the Perceptron-style bound in row 1, so the problem-class question is settled by a known proof mechanism.

The selected proof's new step is a shifted-projection recurrence `m+D ≥ (1+κ)(m+D)` in CL's planar middle phase. It turns CL's `log r` into `log n`. CL's §2 decomposition is proof ancestry, not a competing bound.

**Search coverage.** On 2026-12-08 I searched arXiv, PMLR (COLT/ICML), JMLR and AAAI. Sources checked: Wu et al. (COLT 2024), Zhang et al., Tyurin, Crawshaw–Liu v2, and the subsequent Musat–Boumal ([arXiv 2610.26748](https://arxiv.org/abs/2610.26748), Oct 2026). Musat–Boumal gives `⌊4n/γ²⌋+1` steps, but only for data-dependent step thresholds, so it is not a better baseline.

I read the theorem statements partly through HTML extracts. CL's Lemma 2.8 constants, their Theorem 3.10 text, and the ICML 2025 version of Zhang et al. were not verified verbatim. CL's abstract omits the `log(1/γ)` factor that their Theorem 2.1 displays; I used the theorem. Git history dates the result to commit `b2c22b86` (2026-12-08), after all the prior sources.

The companion note frames the gain against `min{nc, n√c + c log c}` with `c = r²`. That framing holds only within the constant-step family. The note does not mention the `O(r²)` gradient-normalized and Tyurin baselines.

## Conclusion

**No: applicable methods using the same oracle already separate the data faster in every regime; the result only sharpens a logarithm for constant-step GD.**

The strongest relevant baseline is GD normalized by the gradient norm, which is Tyurin's Normalized LR+GD argument (AAAI 2025). It uses the same "full gradient + separation bit" oracle, starts at zero, and works in any dimension.

$$\underbrace{O\!\left(R^2/\gamma^2\right)}_{\text{normalized GD, any }d}\quad\text{vs.}\quad \underbrace{O\!\left(nR/\gamma+(R^2/\gamma^2)\log n\right)}_{\text{this result, }d=2}$$

The selected bound is never better and is worse by a factor `log n + nγ/R`.

Within constant-step GD, the result improves Crawshaw–Liu's planar bound `O(nR/γ + (R²/γ²)log(R/γ))`, replacing `log(R/γ)` by `log n`. That gain appears only when `log n ≪ log(R/γ)`. It reverses to a loss of up to `log n` when `n ≥ R/γ`.

The companion lower bound shows the tuned constant-step cost is pinned down up to `O(log n)`. That makes the result a reasonable method-specific refinement, not an optimization advantage. The claimable contribution is a modest logarithmic sharpening of first-separation time for constant-step GD on planar data. It lacks independent significance relative to stronger GD variants.

**Verdict: NO IMPROVEMENT**
**Confidence: medium**
