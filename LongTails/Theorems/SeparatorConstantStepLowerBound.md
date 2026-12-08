# Constant-step logistic GD needs Ω(nR²/γ²) steps to separate in every dimension d ≥ 3

Lean: [theorem](SeparatorConstantStepLowerBound.lean), [setup](../Setups/SeparatorConstantStep.lean),
[hard instances and assembly](../Proofs/SeparatorConstantStepInstance.lean),
[score recursion, C-argument and flow lemma](../Proofs/SeparatorConstantStepScores.lean),
[oscillation lemma](../Proofs/SeparatorConstantStepOscillation.lean).
Companion upper bound: [SeparatorConstantStepUpperBound](SeparatorConstantStepUpperBound.md).

## Setup

- **Data.** Points `z_1, …, z_n ∈ ℝ^d`, with labels absorbed into the points. The margin is exact,
  `γ = sup_{‖u‖=1} min_i ⟨u, z_i⟩`, and so is the radius, `R = max_i ‖z_i‖`. Write `c = R²/γ²`.
- **Algorithm.** Full-batch gradient descent on the mean logistic loss `F(w) = (1/n) Σ_i log(1 + e^{-⟨w, z_i⟩})`, from `w_0 = 0`, with a constant step `η > 0`.
  - The step `η` is a parameter of the algorithm, not of the problem: `allowedAlgorithm p A := ∃ η > 0, A = gd p η`.
  - Each oracle call returns `∇F(w)` and whether `w` strictly separates the data.
  - GD stops moving once it has separated, so the output after `b` calls is the first separating iterate if one occurs within `b` steps.
- **Success.** The output strictly separates the data: `⟨w, z_i⟩ > 0` for every `i`.
- **Valid parameters.** `d ≥ 3`, `n ≥ 64`, `γ > 0`, `R > 0`, `c ≥ 1024`. The upper and lower bound use this one shared specification.

## Result

For every valid `(n, d, γ, R)`, every step size `η > 0`, and every budget
`b ≤ ⌊n·c/16384⌋`, there is a dataset with margin exactly `γ` and radius exactly `R`
such that GD with step `η` has not separated it after `b` steps.

The dataset depends on `η` and `b`. It uses only the first three coordinates.

Together with the folklore upper bound `⌊3nc⌋` at `η = 8 log(2en)/R²` (companion theorem), this gives

  `inf_{η>0} sup_{data} T_sep(η, data) = Θ(n R²/γ²)` for every `d ≥ 3`,

with universal constants and no logarithmic gap. Constant-step GD therefore cannot beat the
batch-perceptron/Novikoff rate in any dimension `d ≥ 3`, however its step size is tuned.

**Scope.** This pair gives the optimal complexity, up to constant factors, of finding a separator with constant-step GD in every dimension `d ≥ 3`. The step size is tuned by the algorithm, and nothing is claimed below the stated gates. It complements the `d = 2` characterization in the repository's earlier work (PR #303).

## Relation to prior work and the new contribution

- **Folklore upper bound.** For every `η`, `T_sep ≤ 2nc + 8nc·log(2en)/(ηR²)`. Sources:
  - the perceptron potential argument of Novikoff, as in [Wu–Bartlett–Telgarsky–Yu, COLT 2024](https://arxiv.org/abs/2402.15926), Lemma 9 (gradient potential bound);
  - [Tyurin, AAAI 2025](https://arxiv.org/abs/2412.08424), Theorem 3.3 (batch perceptron rate `nR²/µ²`).
  - So `O(nc)` was known. The question was whether some step size does better.
- **Dimension 2.** [Crawshaw–Liu, COLT 2026 (PMLR 336)](https://arxiv.org/abs/2602.12471):
  - Theorem 2.1: for `d = 2` and `η ≥ max(n, 32γ^{-2} log(256/γ²))` (with `R = 1`), the transition time `τ = min{t : F(w_t) ≤ 1/(8η)}` is `O(n/γ + log(1/γ)/γ²)`.
  - Lemma 3.1: a matching `Ω(n/γ)` lower bound on first classification.
  - In units of `c`, the planar rate is `O(n√c + c log c)`, so the optimal planar step beats `nc` by a factor of about `√c`.
- **The open question.** In §4, Crawshaw–Liu explain why their topological oscillation argument does not extend beyond `d = 2`. They conjecture that `τ ≤ Õ(n/γ + 1/γ²)` "still holds for any `d ≥ 2`".
- **Our refutation (d ≥ 3).** Take `R = 1` and `η ≥ n/4`, a range that includes the conjecture's regime `η ≥ η0 ≥ n`.
  - At time `τ`, every term `log(1 + e^{-⟨w, z_i⟩})` is at most `n·F(w_τ) ≤ n/(8η) ≤ 1/2 < log 2`, so every score is positive and `w_τ` separates.
  - Hence `τ ≥ T_sep > n/(16384 γ²)` on our instances. This exceeds `Õ(n/γ + 1/γ²)` by a factor of about `min(n, 1/γ)` up to polylogarithms.
  - So the conjecture fails in every dimension `d ≥ 3` at the polynomial level, and the planar rate is strictly a `d = 2` phenomenon.
  - We do not claim anything about `τ` for `η < n/4`.
- **Earlier work on step-size dependence.**
  - [Wen–Wen–Teng, 2610.01459](https://arxiv.org/abs/2610.01459) and [Musat–Boumal, 2610.26748](https://arxiv.org/abs/2610.26748) give earlier, qualitative counterexamples to η-independence of the transition time in `d ≥ 3`. Their instances use fixed `n` and `γ`, with unspecified constants, or concern step-size thresholds. They give no polynomial `Ω(n/γ²)` bound.
  - [Gong–Li, 2610.06675](https://arxiv.org/abs/2610.06675) prove upper bounds that are consistent with ours.
  - We know of no prior `Ω(nc)` lower bound on first separation that holds for every step size.
- **Internal predecessor.** The unmerged repository PR #303 obtained the `d = 2` characterization for all step sizes. Its `Ω(nc)` chain instance needed `d ≳ log₄ c` and large steps. The present result covers every `d ≥ 3` and every `η > 0`.

## Technical mechanism

Let `ℓ = √(R² − 2γ²)` and `g = γ/ℓ`. The hard dataset uses four points in the first three coordinates:

| Point | Coordinates | Multiplicity |
|---|---|---|
| A | `(γ, ℓ, γ)` | `q = ⌊(n−1)/4⌋` |
| B | `(γ, −ℓ, γ)` | `q` |
| E | `(γ, −ℓ/4, 4ℓ/5)` | `n − 1 − 2q` |
| C | `(γ, 0, −2γ)` | 1 |

- **Margin and radius.**
  - Every point has first coordinate `γ`, so the direction `e₀` attains margin `γ`.
  - The certificate `(A + B + C)/3 = γ e₀` shows that no unit direction does better.
  - `‖A‖ = ‖B‖ = R`, and the other two points are shorter.
- **Score recursion.**
  - GD acts on the four scores `s_X = ⟨w, X⟩` through the Gram matrix, in units of `ℓ²`.
  - The effective step is `σ = ηℓ²`, and the heavy pair has effective weight `a = σq/n`.
- **Oscillation regime (`a ≥ 64`)** ([oscillation lemma](../Proofs/SeparatorConstantStepOscillation.lean)).
  - At the first step, the kicker E breaks the A/B symmetry. From then on, the pair A/B oscillates at the edge of stability: on alternate steps one of A and B is misclassified, with score at most `−2`. This lasts for all `t ≤ t_max = ⌊1/(256g²)⌋ ≈ c/256`.
  - The proof tracks the misclassified point's score `u_t` through exact one-step and two-step identities.
  - It handles two regimes of `a` by different arguments:
    - a logarithmic barrier `u + aφ(u) ≥ log a`, when `8g²a ≤ 1`;
    - a linearly decaying floor, when `e^{−a/3} ≤ 8g²`.
  - Every `a ≥ 64` falls into one of the two.
  - E stays correctly classified throughout, with a margin that grows linearly in `t`. A geometric-series bound controls its residual weight.
- **Draining the light point.**
  - The pair-sum direction `A + B ∝ (g, 0, g)` is not parallel to the max-margin direction `e₀`, and `⟨C, A + B⟩ < 0`.
  - While the pair oscillates, it carries total weight at least `0.88a` per step. This drives C's score down by `g²·0.88a` per step.
  - C's own weight `σ/n` raises it by at most `5g²σ/n` per step.
  - Hence `s_C(t) ≤ g²σ(5t/n − 0.88(q/n)(t_max+1))`. This stays non-positive for `t ≲ 0.176·q·t_max`, which is of order `nc`. The light point's multiplicity 1 is what produces the factor `n`.
- **Small steps (`a < 64`).**
  - A symmetric instance without E is used: A and B each have multiplicity `⌊(n−1)/2⌋`, and C takes the rest.
  - The scores of A and B stay equal. Their common value grows only logarithmically, because `e^{λM_t} ≥ 1 + λm't`.
  - C stays misclassified for at least `n/(20g²σ r)` steps, where `r ≤ 2` is C's multiplicity. This is `≥ nc/16384` because `σ < 64n/q`.
- **Why `d ≥ 3`.** The construction needs three directions: the margin direction `e₀`, the oscillation axis `e₁`, and the misalignment axis `e₂`. In `d = 2`, Crawshaw–Liu's argument shows the oscillation must cross the sublevel set, and the faster planar rate holds.

## Limitations

- **Fixed method.** This is a lower bound for constant-step GD.
  - The problem class itself is easier: adaptive-step GD ([Zhang–Wu–Lin–Bartlett, 2504.04105](https://arxiv.org/abs/2504.04105), Theorem 2.1) and normalized GD (Tyurin, Theorem 6.1) separate within `O(c)` steps, up to logarithmic terms.
  - The result shows that every constant step loses a factor of order `n` against those methods when `d ≥ 3`, compared with a factor of about `√c` when `d = 2`. It makes no claim about general first-order methods.
- **Accuracy criterion.** The criterion is first strict separation, not small loss. The transition-time consequence holds only for `η ≥ n/4` (with `R = 1`).
- **Constants and gates.**
  - The constants are far from tight: `3nc` in the upper bound against `nc/16384` here.
  - The gates `n ≥ 64`, `c ≥ 1024` and `d ≥ 3` are explicit assumptions. Nothing is claimed below them; as `c → 1`, a single step separates.
- **Instance structure.**
  - The hard instances contain repeated points and depend on `η`, as minimax lower bounds may.
  - We did not prove robustness to perturbing the points into general position.
