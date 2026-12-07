# Logistic GD finds a separator in O(nc) steps in any dimension, and in O(n√c + c log c + nc log(nc)/(ηR²)) steps in the plane, for every step size

Lean theorem: [`SeparatorLogisticGDUpperBound.lean`](SeparatorLogisticGDUpperBound.lean) (`result : Convergence spec budget`).
Setup: [`../Setups/SeparatorLogisticGD.lean`](../Setups/SeparatorLogisticGD.lean).
Proofs:
* [`../Proofs/SeparatorLogisticGDUpper.lean`](../Proofs/SeparatorLogisticGDUpper.lean) (folklore bound `F`, any `d`);
* [`../Proofs/SeparatorLogisticGDPlanar.lean`](../Proofs/SeparatorLogisticGDPlanar.lean) (planar bound `P`).
Algorithm: `gd p` in the setup. The setup's `allowedAlgorithm` admits only the GD map itself.
Companion lower bounds:
* [`SeparatorLogisticGDTwoClusterLowerBound`](SeparatorLogisticGDTwoClusterLowerBound.md) (two-dimensional hard instances);
* [`SeparatorLogisticGDChainLowerBound`](SeparatorLogisticGDChainLowerBound.md) (`d ≳ log c`).

## Setting

The setting is that of the companion notes:
* data `z_1, …, z_n ∈ ℝ^d` with exact radius `R = max ‖z_i‖` and exact margin `γ > 0`, and `c = R²/γ²`;
* logistic loss `L(w) = (1/n) Σ log(1 + e^{−⟨w, z_i⟩})`, run with GD from `w₀ = 0` and constant step `η > 0`;
* each oracle call returns `∇L(w)` and the flag "`w` strictly separates the data", and GD stops moving once the flag is set;
* success means that the iterate after `budget` calls strictly separates the data.

There is no restriction on `η`, `n` or `c`. Write `s = ηR²` and `ℓ = log(2en)`.

## Result

For every `n`, every `γ, η > 0` and every dataset with margin `γ` and radius `R`, GD separates within

```
budget = ⌊ if d = 2 then min(F, P) else F ⌋,
F = 2nc + 8ncℓ/s,
P = 8n√c + 16nc(4ℓ + log(s + 8nc) + 20)/s + 17c·log(1 + 8c) + 1.
```

`F` is the folklore bound, valid in every dimension and **not claimed as new**. The new part is `P` for planar data (`d = 2`):

```
T(d = 2) = O( n√c + c log c + nc·log(nc)/(ηR²) )    for every η > 0.
```

## Comparison with prior work and with the lower bounds

**Prior upper bounds.**
* The folklore bound `F` (Novikoff-type potential; essentially Wu–Bartlett–Telgarsky–Yu, COLT 2024, [arXiv 2402.15926](https://arxiv.org/abs/2402.15926), Lemma 9) gives `Θ(nc)` for large steps in every dimension.
* Crawshaw–Liu, COLT 2026 ([arXiv 2602.12471v2](https://arxiv.org/abs/2602.12471), Theorem 2.1) treat `d = 2` with `R = 1` and `η ≥ max(n, 32c log 256c)`. They bound the phase-transition time by `O(n/γ + log(1/γ)/γ²) = O(n√c + c log c)`. That time is the time to enter the stable phase, which differs from first separation; we compare rates only.
* Apart from the folklore `F`, we know of no prior planar bound that covers **every** step size, in particular the moderate band `log n ≲ ηR² ≲ max(n, c log c)`, below `F`.

**What is new.**
1. The planar bound holds for every `η > 0` and every `R`. In the large-step regime of Crawshaw–Liu it reproduces their `n√c + c log c` up to universal constants. As `η → ∞` it stays bounded (`8n√c + 17c log(1+8c) + O(1)`).
2. For moderate steps it interpolates. The cost is `n√c + c log c + nc·log(nc)/(ηR²)`, which is below the folklore `nc` as soon as `ηR² ≳ log(nc)` and `n ≳ log c`.
3. Together with the chain lower bound, it shows that the large-step complexity depends on the dimension:
   * `d = 2`: `O(n√c + c log c)` for `ηR² ≥ n log(nc)`;
   * `d ≥ log₄ c` (chain instance, with `1024 ≤ c ≤ 2^n`): `Ω(nc)`.

   So the planar large-step first-separation rate does not extend to high dimension, while in two dimensions it extends to all step sizes.

**Tightness in `d = 2`.** The two-cluster note gives two-dimensional lower bounds:
* `n√c/8` for every `η`;
* `Ω(nc log n/(ηR²))` for `ηR² ≤ (n/2) log((n−3)/2)`, when `n ≥ 8` and `c ≥ 16`.

Hence, for planar data, `T = Θ̃(n√c + nc/(ηR²))` up to logarithmic factors whenever `n ≳ √c log c`, for every step size. The remaining gaps are:
* the factor `log(nc)/log n` in the small-step term;
* the term `c log c`, which dominates `n√c` only when `n ≲ √c log c`. No two-dimensional `Ω(c)` lower bound for first separation is known (Crawshaw–Liu's `Ω(1/γ²)`-type instances concern the loss transition); their upper bound has the same `c log c` term.

## The folklore part `F` (any dimension)

Fix a unit `u` with margin `γ' < γ` and the anchor `U = Mu`, where `Mγ' = 2 log(2en) + ηR²/2`. While unseparated:
* `‖w_{t+1} − U‖ ≤ ‖w_t − U‖`. This holds because the `⟨w, ∇⟩` terms are at most `2 log(2en)` times the mean weight `G`, and `η²‖∇L‖² ≤ ηR²G`.
* `⟨w_{t+1}, u⟩ ≥ ⟨w_t, u⟩ + ηγ'/(2n)`. This holds because some point is misclassified, so `G ≥ 1/(2n)`.

Hence `⟨w_t, u⟩ ≤ 2M` gives `t ≤ 4nM/(ηγ')`, and letting `γ' → γ` yields `F`.

This is the classical Novikoff-type argument: essentially Wu–Bartlett–Telgarsky–Yu, COLT 2024 ([arXiv 2402.15926](https://arxiv.org/abs/2402.15926), Lemma 9), combined with `G ≥ 1/(2n)`; see also Tyurin, AAAI 2025 ([arXiv 2412.08424](https://arxiv.org/abs/2412.08424), Thm 3.3) for the batch-perceptron limit. In general dimension it is tight up to constants in two regimes:
* for `ηR² ≥ 60 n log(nc)`, `d ≥ log₄ c` and `1024 ≤ c ≤ 2^n`, by [`SeparatorLogisticGDChainLowerBound`](SeparatorLogisticGDChainLowerBound.md): `Θ(nc)`;
* for `ηR² ≲ log n`, by [`SeparatorLogisticGDTwoClusterLowerBound`](SeparatorLogisticGDTwoClusterLowerBound.md): `Θ(nc log n/(ηR²))`.

## Proof idea for the planar part `P`

Fix a unit `u` with margin `γ' = γ/2` and the orthogonal unit vector `e` (this is where `d = 2` is used). Write `m = ⟨w, u⟩`, `q = ⟨w, e⟩`, `b = γ'm`, and let `H = (1/n) Σ σ(−⟨w, z_i⟩)‖z_i‖²` be the curvature.

1. **Energy cap** (`Frame.cap`). The quantity `max(q², 4η²R²) − K·min(m, A)` is non-increasing, where `K = (4ℓ + 4ℓ²/s)/γ'` and `A = 2ℓ/γ' + ηR`. Hence `q² ≤ 4η²R² + K·A` along the whole run (`Frame.q_cap`).
2. **Level.** By the Novikoff increment `b_{t+1} ≥ b_t + ηγ'²/(2n)`, after at most `2n·lvl/(ηγ'²) + 1` steps `b ≥ lvl`. Here `lvl = 4ℓ + 2 log(s + 8nc) + 40` (`Frame.level`).
3. **Super-heavy steps** (`Frame.heavy_count`). While `ηH ≥ b/4`, `m` grows by the factor `1 + γ'²/(4R²)`. After the first step `b ≥ ηγ'²/2`, and the anchor bound gives `b ≤ 4ℓ + s`. So there are at most `(4R²/γ'² + 1)·log(1 + 2R²/γ'²) = O(c log c)` such steps.
4. **After the first non-super-heavy step `t_s`** (`Frame.after`). Assume WLOG `q_{t_s} > 0`. In the plane, the points with `⟨z, e⟩ < 0` all lie on one side.
   * Their scores can drop by at most an `e^{−b}`-small amount in total (`Frame.tail`, `Frame.phi_drop`). Hence `ηH` stays below `0.26 b` (`Frame.curv_bound`), and `q` never changes sign (`Frame.no_cross`).
   * The squared norm then grows by at most `2b_{t_s}ηX`, while `m` grows by at least `ηX`, where `X ≥ (t − t_s)/(2n)` is the accumulated mass. Comparing `‖w‖² = m² + q²` gives `(ηγ'X)² ≤ q_{t_s}²`.
   * With the cap, `t − t_s ≤ 2n√(4η²R² + KA)/(ηγ') = O(n√c + ncℓ/s)`.
5. The three phases add up to `P` (`Frame.main_bound`, `planar_bound_le`). For `ηR² < ℓ` the folklore term is smaller than `P` (`folk_le_planar`), so `min(F, P)` is valid for every `η`.

The planar geometry enters only through the decomposition `⟨x, y⟩ = ⟨x, u⟩⟨y, u⟩ + ⟨x, e⟩⟨y, e⟩`. In particular, step 4 uses that all points with `⟨z, e⟩ < 0` move together. In `d ≥ 3` this fails, and the chain lower bound shows that the large-step rate genuinely changes.

## Limitations

* **Only `d = 2`.** For `d ≥ 3`, the budget falls back to the folklore `F`. What remains open:
  * for `3 ≤ d < log₄ c`, every step size above `log n`, including large steps: the bounds are `Ω(n√c)` (plus the small-step term) versus `O(nc)`;
  * for `d ≥ log₄ c`, the moderate band `log n ≲ ηR² ≲ n log(nc)`, where the chain lower bound gives `Ω(c·min(n, ηR²/log(nc)))`.
* **Remaining planar gaps:** the `log(nc)/log n` factor and the `c log c` term discussed above.
* **Accuracy criterion.** The guarantee is deterministic first strict separation, as in the setup. It says nothing about the loss after separation.
