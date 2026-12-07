# Two-cluster lower bound: logistic GD needs Ω(n√c + n c log n/(ηR²)) steps to find a separator

Lean theorem: [`SeparatorLogisticGDTwoClusterLowerBound.lean`](SeparatorLogisticGDTwoClusterLowerBound.lean) (`result : NonConvergence spec budget`).
Setup: [`../Setups/SeparatorLogisticGD.lean`](../Setups/SeparatorLogisticGD.lean).
Hard instances: [`../Proofs/SeparatorLogisticGDShortPoint.lean`](../Proofs/SeparatorLogisticGDShortPoint.lean) (short point) and [`../Proofs/SeparatorLogisticGDFlow.lean`](../Proofs/SeparatorLogisticGDFlow.lean) (gradient-flow regime).
Companion results: [`SeparatorLogisticGDUpperBound`](SeparatorLogisticGDUpperBound.md) and [`SeparatorLogisticGDChainLowerBound`](SeparatorLogisticGDChainLowerBound.md).

## Result

The setting is the one of the companion notes: GD from `0` with constant step `η` on the logistic loss, success at the first strict separation, and `c = R²/γ²`.

If `n ≥ 8`, `d ≥ 2` and `c ≥ 16`, then for every budget

```
b ≤ max( ⌊ n √c / 8 ⌋ , ⌊ 3 n c ( log((n−3)/2) − ηR²/n ) / (16 η R²) ⌋ )
```

there is an instance with exact margin `γ` and radius `R` on which GD has not separated after `b` steps. The instance may depend on `b`: the proof uses whichever of the two instances below matches the larger term.

* **The first term, `n√c/8`, holds for every step size `η > 0`.**
* **The second term** is positive exactly when `ηR² < n log((n−3)/2)`. For `ηR² ≤ (n/2) log((n−3)/2)` it is at least `(3/32) n c log((n−3)/2) / (ηR²)`.

## Hard instance 1: one short point (all `η`)

Two-dimensional data, `q = √(R²−γ²)`:
* one short point `x_s = (γ, −γ)`, of norm `√2 γ ≤ R`;
* `n − 1` copies of `x_L = (γ, q)`, of norm `R`.

**Margin.** Every unit `u` satisfies `q⟨u,x_s⟩ + γ⟨u,x_L⟩ = γ(q+γ)u₁ ≤ γ(q+γ)`, so the minimum score is at most `γ`. The direction `e₁` attains `γ` (Lean: `margin_data`).

**Mechanism.** Track `D(w) = ⟨w, e₁ − e₂⟩`. The short point's score is exactly `γ D(w)`.
* The short point contributes `2γ σ_s ≤ 2γ` to each increment of `D`. Each long copy contributes `(γ − q) σ_L ≤ 0`.
* Hence `D` grows by at most `2ηγ/n` per step (`D_step_le`), whatever the step size.
* The first step starts from all weights equal to `1/2` and gives `D(w₁) = (η/2n)(2γ − (n−1)(q−γ)) < 0` (`D_one`).
* So `D(w_t) < 0` for all `t ≤ nR/(8γ) = n√c/8` (`no_separation`): the short point stays misclassified.

The large step does not help: its first move pushes the short point to depth of order `ηγ`, which costs order `n/γ` further steps.

## Hard instance 2: two antipodal clusters (small steps)

Two-dimensional data:
* one point `b = (γ, −q)`;
* `n − 1` copies of `a = (γ, q)`.

Both points have norm `R`, and `⟨a, b⟩ = 2γ² − R² ≤ 0`, so the margin is exactly `γ`. Write `s_a`, `s_b` for the two scores.
* **The heavy score climbs and stays high** (`sA_lower`). While `s_a ≤ log((n−3)/2)`, the `n − 1` copies have total weight at least `2`. So `s_a` rises by at least `ηR²/n` per step and never drops by more than `ηR²/n`.
* **The single point gains weight slowly** (`beta_le`). Its cumulative weight is `α_b ≤ ηt/n`.
* **The exact identity** `R² s_b + (R²−2γ²) s_a = α_b (R⁴ − (R²−2γ²)²)` (`identity`) shows that `s_b > 0` requires `α_b ≳ s_a/γ²`.
* So separation needs `ηt/n ≳ (log((n−3)/2) − ηR²/n)/γ²`.

## Status and relation to prior work

* **Instance 1 is not new.** It is the hard dataset of Crawshaw–Liu, COLT 2026 ([arXiv 2602.12471v2](https://arxiv.org/abs/2602.12471), Lemma 3.11), which generalizes Tyurin's perceptron instance ([arXiv 2412.08424](https://arxiv.org/abs/2412.08424)).
  * Crawshaw–Liu state it for `η ≥ max(n, 32c log 3√c)`, with `γ ≤ 1/6` and `R = 1`, and use it to bound the stable transition time.
  * The monotone potential `D` above shows that the first-separation bound `Ω(n√c)` holds for every `η > 0` and every radius `R`. This is a routine extension; we include it so that the formal lower bounds cover all three terms of the conjectured profile.
* **Instance 2 is a new analysis in the gradient-flow regime.** We are not aware of a published lower bound with the `log n/(ηR²)` dependence for constant-step GD finding a separator.
* **Small steps are now settled.** For `ηR² ≲ log n` the second term matches the folklore upper bound [`SeparatorLogisticGDUpperBound`](SeparatorLogisticGDUpperBound.md), `2nc + 8nc log(2en)/(ηR²)`, up to a universal constant. So the small-step complexity is `Θ(nc log n/(ηR²))`, including the `log n` factor.
* **All step sizes.** With the chain lower bound, the formal lower bounds are

  `max( n√c/8, Ω(nc log n/(ηR²)), Ω(c·min(n, ηR²/log(nc))) )`.

  This matches, up to logarithms, the conjectured profile `Θ̃(cηR² + n√c + nc/(ηR²))` capped at `nc`. For two-dimensional data, [`SeparatorLogisticGDUpperBound`](SeparatorLogisticGDUpperBound.md) gives the matching upper bound `O(n√c + c log c + nc log(nc)/(ηR²))` for every step size. Both instances here are two-dimensional, so the planar complexity is `Θ̃(n√c + nc/(ηR²))` when `n ≳ √c log c`. In dimension `d ≥ 3` the matching upper bound is open: for `d ≥ log₄ c` in the moderate band `log n ≲ ηR² ≲ n log(nc)`, and for `3 ≤ d < log₄ c` also at large steps, where the chain lower bound does not apply; see [`SeparatorLogisticGDChainLowerBound`](SeparatorLogisticGDChainLowerBound.md).
* This theorem is a supporting result. The main new contribution is the chain lower bound.
