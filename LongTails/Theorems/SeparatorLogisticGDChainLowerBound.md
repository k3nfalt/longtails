# Large-step logistic GD needs Θ(n R²/γ²) steps to find a separator in dimension ≳ log(R²/γ²)

Lean theorem: [`SeparatorLogisticGDChainLowerBound.lean`](SeparatorLogisticGDChainLowerBound.lean) (`result : NonConvergence spec budget`).
Setup: [`../Setups/SeparatorLogisticGD.lean`](../Setups/SeparatorLogisticGD.lean).
Hard instance and proof: [`../Proofs/SeparatorLogisticGDChain.lean`](../Proofs/SeparatorLogisticGDChain.lean) (uses [`../Proofs/SeparatorLogisticGDFlow.lean`](../Proofs/SeparatorLogisticGDFlow.lean) for the oracle and failure plumbing).
Companion results: the upper bound [`SeparatorLogisticGDUpperBound`](SeparatorLogisticGDUpperBound.md) and the two-cluster lower bound [`SeparatorLogisticGDTwoClusterLowerBound`](SeparatorLogisticGDTwoClusterLowerBound.md).

## Problem

Data are `n` vectors `z_i = y_i x_i ∈ ℝ^d` (labels folded in) with radius exactly `R = max_i ‖z_i‖` and maximum margin exactly
`γ = max_{‖u‖=1} min_i ⟨u, z_i⟩ > 0`. Write `c = R²/γ²`. Gradient descent on the logistic loss
`L(w) = (1/n) Σ_i log(1 + exp(−⟨w, z_i⟩))` from `w₀ = 0` with a constant step `η > 0`:

```
w_{t+1} = w_t + (η/n) Σ_i σ(−⟨w_t, z_i⟩) z_i ,        σ(s) = 1/(1+e^{−s}).
```

The question is the first time `T(η, D)` at which `w_t` strictly separates the data (`⟨w_t, z_i⟩ > 0` for all `i`; a zero score is a failure), in the worst case over datasets `D` with the given `(n, d, γ, R)`. The step size `η` is public and the dataset may depend on it.

Formal model (`SeparatorLogisticGD.spec`): one oracle call returns `(∇L(w), [w separates])`. The only allowed algorithm is the GD map above (`allowedAlgorithm A := A = gd p`), which stops moving once the flag is set. The output after `b` calls is the current iterate. Success means the output separates almost surely. A call budget is therefore exactly an iteration count.

## Result

Let `c = R²/γ²`, let `M = max(1, ⌈60 n log(nc)/(ηR²)⌉)` be the duplication factor, and let `m = ⌊n/M⌋`. If

```
1024 ≤ c,     c ≤ 4^d,     c ≤ 2^m,
```

then for every budget `b ≤ ⌊m c / 2^14⌋` there is an instance (exact margin `γ`, exact radius `R`, possibly depending on `η` and `b`) on which GD has not separated the data after `b` steps. Outside this regime the budget is `0`, where failure is trivial because `w₀ = 0`.

In order notation, for `c ≥ 1024` and `log₄ c ≤ d`:

```
sup_D T(η, D)  ≥  Ω( c · min{ n , ηR² / log(nc) } )       whenever m ≥ log₂ c.
```

In particular, if `ηR² ≥ 60 n log(nc)` then `m = n` and every large-step run needs `Ω(nR²/γ²)` steps.
This matches the upper bound `T ≤ 2nc + 8nc log(2en)/(ηR²)` of [`SeparatorLogisticGDUpperBound`](SeparatorLogisticGDUpperBound.md) up to a universal constant. So for all step sizes `ηR² ≥ 60 n log(nc)`:

```
sup_D T(η, D) = Θ(n R²/γ²)        (d ≥ log₄(R²/γ²)).
```

For `ηR² ∈ [n, 60 n log(nc)]` the two bounds match up to the factor `log(nc)`.

## Hard instance (chain + batch-perceptron lattice)

* **Geometry.**
  * Take `k = ⌊log₄ c⌋ − 2 ≥ 3` coordinates and the chain `z_1 = ρ e_1`, `z_j = ρ(e_j − 2e_{j−1})` (`2 ≤ j ≤ k`), with `ρ = R/√5`.
  * Add one dummy point `r e_{k+1}`.
  * The Gram matrix `K = Z Zᵀ` is an integer matrix (`K_11 = 1`, `K_jj = 5`, `K_{j,j±1} = −2`), and `Z⁻¹` has entries `2^{l−j}`.
  * Every unit `u` with all scores `≥ μ > 0` satisfies `u_m ≥ (μ/ρ)(2^{m+1} − 1)` and `u_k ≥ μ/r` by induction along the chain. Hence `μ² (Q/ρ² + 1/r²) ≤ 1` with `Q = Σ_{m<k} (2^{m+1}−1)²`.
  * `r` is chosen so that `Q/ρ² + 1/r² = 1/γ²`. The explicit witness `u ∝ (2^{m+1}−1)_m + (ρ/r) e_{k+1}` attains equality, so the margin is exactly `γ` and the radius exactly `R` (Lean: `margin_data`, `radius_data`).
* **Multiplicities.**
  * Chain points have multiplicities `(1, N, N, 1, …, 1)·M` (`N` odd); all remaining points are copies of the dummy.
  * `M` is the duplication factor from the budget, chosen so that `U := ηMρ²/n ≥ 12 log(nc)`.
  * `N ≈ m/4`.
* **Lattice tracking.**
  * Scores along the run are `U · (K y)` for the cumulative-weight vector `y`. The idealized batch perceptron (half step, then fire iff the score is negative) keeps `K y` on the lattice `ℤ + 1/2`, by parity, since `K·(1,N,N,1,…)` is odd.
  * With `U` large the logistic weights are within `e^{−U/4}` of `0/1`. An induction shows `|A_t − (B + 1/2)| ≤ (t−1) e^{−U/4}` for an integer vector `B` (Lean: `track`).
* **Counting.**
  * At separation all scores are positive. The chain structure then forces `Y_1 ≥ 2^{k−1} 2^{k−2} W_2` with `W_2 ≥ 5N/12` (`chain_ineq`, `Ks_half`). Here `Y_1` is the cumulative weight of the single light point `z_1`, which gains at most `1` per step.
  * Hence `t ≥ 2^{2k−3}·5N/12 > m c / 2^14` (`chain_time`, `time_ok`). The horizon condition `36 N t e^{−U/4} ≤ 1` holds because `e^{U/4} ≥ (nc)³` (`horizon_ok`).

The instance depends on `η` (through `M`) and on `(n, d, γ, R)`, but not on the budget `b`. GD is deterministic, so there is no seed.

## What is known and what is new

* **Upper bound `O(nc)` is folklore.** It follows from Novikoff-type potentials:
  * Wu, Bartlett, Telgarsky, Yu, *Large Stepsize GD for Logistic Loss*, COLT 2024 ([arXiv 2402.15926](https://arxiv.org/abs/2402.15926)), Lemma 9, together with `G ≥ 1/(2n)` while unseparated;
  * Tyurin, AAAI 2025 ([arXiv 2412.08424](https://arxiv.org/abs/2412.08424)), Thm 3.3, for the batch-perceptron limit.
* **Two dimensions: `O(n√c + c log c)`.** Crawshaw–Liu, COLT 2026 ([arXiv 2602.12471v2](https://arxiv.org/abs/2602.12471), Thm 2.1, `d = 2`, `η ≥ max(n, 32 c log 256c)`) prove that the loss reaches `1/(8η)`, hence separation, within `O(n√c + c log c)` steps. Their Lemma 3.11 gives the matching `Ω(n√c)` instance. Their Section 4 conjectures the same `Õ(n/γ + 1/γ²)` transition time in every dimension.
* **New: the conjecture fails once `d ≳ log c`.** For `ηR² ≥ 60 n log(nc)` and `log₄ c ≤ d`, the theorem gives instances with first-separation time `Ω(nc)`. Since `F ≤ 1/(8η) ≤ 1/(8n)` implies separation, the transition time is also `Ω(nc) ≫ n√c + c`. Together with the folklore bound this determines the large-step complexity, `Θ(nR²/γ²)`, up to a universal constant.
* **Other recent work on `d ≥ 3` (October 2026, unreviewed preprints).**
  * Wen–Wen–Teng ([arXiv 2610.01459v1](https://arxiv.org/abs/2610.01459), Thm 1 and Cor 2) refute the `η`-independence part of the Crawshaw–Liu conjecture. For fixed `n` and a fixed small margin `γ ≤ γ_n` (with `γ_n` not explicit), the worst-case loss-transition time grows as `Θ((log η)^{min(n−2,d−2)})` as `η → ∞`. Their constants depend on `n` and `γ` in an unspecified way, so they say nothing about polynomial scaling in `n` and `c`, and their lower bound concerns the loss transition rather than first separation. Our theorem lower-bounds the first-separation time for every `ηR² ≥ 60 n log(nc)`, with explicit constants: `Θ(nc)` instead of `n√c + c`. This refutes the conjecture even if the `Õ` is read as allowing polylog(`η`) factors.
  * Gong–Li ([arXiv 2610.06675v1](https://arxiv.org/abs/2610.06675), Thm 2.2 and Prop A.2) prove `τ ≤ C(ln η)^p` in any dimension, with `C = O(c²log c·(n + log²c))` and `p = O(min(rank, c)·log c)`. Already the prefactor `C` is of order `nc²` or more, above the folklore `O(nc)`, so there is no conflict with our lower bound, and their result does not improve the `(n, c)` dependence.
* **Other related work.** We found no lower bound beyond `Ω(n√c)` for constant-step GD in any dimension.
  * Musat–Boumal ([arXiv 2610.26748](https://arxiv.org/abs/2610.26748)) bound the batch perceptron by `O(n c)`, without a lower bound.
  * Zhang–Wu–Lin–Bartlett (JMLR 2026, [arXiv 2504.04105](https://arxiv.org/abs/2504.04105)) give batch-method lower bounds `min(log n, c)` that do not concern constant-step GD.
  * Searches covered arXiv to early December 2026, COLT/ICML/NeurIPS/ICLR 2025–2026 proceedings and OpenReview listings available to us.
* **Technical mechanism.**
  * The integer chain Gram matrix makes the batch-perceptron dynamics exactly lattice-valued. The parity of the multiplicity vector keeps every score at a half-integer, so the dynamics never "accidentally" balances the two heavy rows.
  * The single light row must then accumulate `≍ 4^k ≍ c` times the heavy imbalance before all scores are positive.
  * Duplication converts any step size into an effective step `U ≍ log(nc)`, which yields the `η`-dependent bound for smaller `η`.

## Limitations

* **Dimension.** The theorem needs `d ≥ log₄ c` (and `c ≤ 2^m`, i.e. `m ≳ log c`). In `d = 2` the first-separation time is `O(n√c + c log c)` for large `η` (Crawshaw–Liu). For every `η`, [`SeparatorLogisticGDUpperBound`](SeparatorLogisticGDUpperBound.md) gives `O(n√c + c log c + nc log(nc)/(ηR²))`. Whether `Ω(nc)` holds in fixed dimension `d ≥ 3` is open.
* **Moderate step sizes.** For planar data the moderate band is settled up to logarithms (when `n ≳ √c log c`) by [`SeparatorLogisticGDUpperBound`](SeparatorLogisticGDUpperBound.md). For `d ≥ 3` and `log n ≲ ηR² ≲ n` the formal bounds are not tight:
  * the formal lower bound is the maximum of this theorem's `Ω(c ηR²/log(nc))` and the two-cluster theorem's `n√c/8` and `Ω(nc log n/(ηR²))`;
  * the upper bound is `O(nc + nc log n/(ηR²))`.
  * The worst-case gap is of order `min(√n, √c)` up to logarithms.
  * We conjecture the truth is `Θ̃(cηR² + n√c + nc/(ηR²))`, which is exactly the formal lower bound up to logarithms, but we could not prove the matching upper bound for `d ≥ 3`. Crawshaw–Liu (§4) identify the obstacle to extending their `d = 2` proof: in `d ≥ 3` the region `{ŵ ≥ λ, ‖w̃‖ ≥ γŵ/2}` is connected, so oscillations of the perpendicular component are no longer forced. In our terms, the missing lemma is a bound of order `(η²+c)·polylog` on the perpendicular energy that large-step iterations can inject before the loss drops below `1/(4η)`.
* **Constants.** The constants (`2^14`, `60`, `1024`) are not optimized.
