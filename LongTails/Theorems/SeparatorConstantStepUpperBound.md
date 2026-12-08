# Tuned constant-step logistic GD separates within 3nR²/γ² steps (folklore; tight for d ≥ 3)

Lean: [theorem](SeparatorConstantStepUpperBound.lean), [setup](../Setups/SeparatorConstantStep.lean),
[proof](../Proofs/SeparatorConstantStepUpper.lean).
Companion lower bound: [SeparatorConstantStepLowerBound](SeparatorConstantStepLowerBound.md).

## Setup

This theorem uses the same specification as the lower bound:
- full-batch GD on the mean logistic loss, from `w_0 = 0`, with a constant step `η > 0` chosen by the algorithm;
- data with margin exactly `γ` and radius exactly `R`, and `c = R²/γ²`;
- success means the output strictly separates the data, and GD freezes at its first separating iterate;
- valid parameters are `d ≥ 3`, `n ≥ 64`, `γ, R > 0`, `c ≥ 1024`.

## Result

With `η = 8 log(2en)/R²`, which depends only on the public `n` and `R`, GD separates every
admissible dataset within `⌊3nc⌋` gradient steps.

The proof shows that, for every `η > 0`, the first separation time satisfies

  `T_sep ≤ 2nc + 8nc·log(2en)/(ηR²)`.

It then substitutes the chosen `η`, which makes the second term exactly `nc`.

## Status and role

- **This is folklore**, not a new contribution. It is Novikoff's perceptron potential argument, applied to logistic GD:
  - [Wu–Bartlett–Telgarsky–Yu, COLT 2024](https://arxiv.org/abs/2402.15926), Lemma 9;
  - [Tyurin, AAAI 2025](https://arxiv.org/abs/2412.08424), Theorem 3.3.
- **Proof.**
  - Each non-separated step increases `⟨w, u⟩` by at least `ηγ/(2n)`, where `u` is a max-margin direction.
  - The distance from `w` to the anchor `((2 log(2en) + ηR²/2)/γ)·u` does not increase. This uses the elementary bound `sigmoid(−s)·s ≤ sigmoid(−s)·a + a·e^{−a}` with `a = log(2en)`.
  - A limiting argument handles the exact margin.
- **Role here.** It is the matching upper bound for the new [lower bound](SeparatorConstantStepLowerBound.md), which shows that no step size improves on `Ω(nc)` in any dimension `d ≥ 3`. Together:

  `inf_η sup_data T_sep = Θ(nR²/γ²)` for every `d ≥ 3`.

  - This contrasts with `d = 2`, where [Crawshaw–Liu, COLT 2026](https://arxiv.org/abs/2602.12471), Theorem 2.1, gives `O(n√c + c log c)` for large steps.
  - It answers the first-separation analogue of their §4 question, and refutes their transition-time conjecture for `η ≥ n/4` (with `R = 1`).

## Limitations

- This upper bound itself is classical. The constant 3 and the logarithm in the step size are not optimized.
- Adaptive or normalized step sizes do better on this problem class, at `O(c)` up to logarithmic terms ([Zhang–Wu–Lin–Bartlett, 2504.04105](https://arxiv.org/abs/2504.04105), Theorem 2.1; Tyurin, Theorem 6.1). This theorem concerns constant steps only.
