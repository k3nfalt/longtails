# Constant-step GD on separable logistic regression: one power of `(R/γ)²` less at fixed `n ≥ 4`

Lean files:
[theorem](SeparableLogisticLossGDFixedSample.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[step size](../Algorithms/SeparableLogisticFixedSample.lean),
three-row windows ([pair steps](../Proofs/SeparableLogisticPairSteps.lean),
[run sums](../Proofs/SeparableLogisticRunSum.lean),
[dual potential](../Proofs/SeparableLogisticLightWindow.lean),
[epoch gain](../Proofs/SeparableLogisticLightEpoch.lean),
[window bound](../Proofs/SeparableLogisticThreeWindow.lean),
[instantiation](../Proofs/SeparableLogisticThreeLimit.lean)),
[horizon](../Proofs/SeparableLogisticThreeHorizon.lean),
[execution](../Proofs/SeparableLogisticThreeReach.lean).

Built on PR #298 (`SeparableLogisticLossGD.lean` at commit `eff33bef`) and on
`SeparableLogisticLossGDBinomialRank`; the budget is the minimum of the new count and that budget.

## Setup

Unchanged: `n` samples with `‖x_i‖ ≤ R` and margin `γ`, logistic loss
`(1/n) Σ log(1+exp(-⟨w,x_i⟩))`, gradient descent from zero with one constant step `η > 0` chosen
from `(n, ε, γ, R)`; the last iterate must have loss at most `ε`. Write `c = (R/γ)²`,
`g = γ/(2R)`, `m = min(1/2, nε/2)`, `U = 2n/g² = 8nc`.

## Result

For `n ≥ 4` the number of gradient calls is at most

`⌈U⌉ + 1 + J·2n·L·(K+1)^(n-4)`,

with `K = ⌊log(U/m)/log(1+g²/2)⌋+1`, `J = ⌊log(U/max(n/2, Um))/log(1+g²/2)⌋+1` (both `O(c·log)`), and

`L = ⌊(96/g²)(4+20 log(4/(gm)))(log(1+4U/(g³m))+1) + 4 + (8/g²) log(4/(gm))⌋ + 2 = O(c·log²)`.

The count in PR #298 is `⌈16nc⌉+⌈8nc⌉+2+2J(K+1)^(n-2)`. The new count replaces
`(K+1)²` by `n·L`: for fixed `n` the power of `c` drops from `n-1` to `n-2`.

| `n` (fixed), `nε < 1`, `c` large | lower bound (PR #299) | upper bound before | upper bound here |
|---|---|---|---|
| `n = 3` | `c²·log` | `c²·log` | (not used) |
| `n = 4` | `c²·polylog` | `c³·polylog` | `c²·polylog` — tight up to polylog |
| `n = 5, 6` | `c²·polylog` | `c^(n-1)·polylog` | `c^(n-2)·polylog` |
| `n ≥ 7` | `c^⌊(n-1)/2⌋·polylog` | `c^(n-1)·polylog` | `c^(n-2)·polylog` |

Here polylog means powers of `log c` and `log(1/(nε))`. The exponent gap for `n ≥ 5` stays open.

## Proof idea

The window recursion of PR #298 bounds a window confined to `r+1` rows by `2(K+1)^r`, starting
from one row. The new base is three rows: a window on which only three rows are ever warm and all
scores are nonnegative has length `O(c·log²)` instead of `2(K+1)²`. Cut the window into epochs,
each ending when all three rows have been touched. Inside an epoch only two rows fire, they
alternate, and the step masses grow geometrically with ratio `1+gap/4`, where
`gap = 1-⟨e_i,e_j⟩² ≥ 2g²`. With `v` the dual weights of the three rows (`Σv ≤ 1/g²`), the
potential `Σ v_i·score_i` is at most `(1/g²)·(threshold + mass of the last steps)` at the end of an
epoch, so every epoch multiplies potential plus `m₀` by `1+min(length, 1/gap)·g²/24`. The
potential is at most `U/g²`, which bounds the total length by `O((1/g²)·log(1/m₀)·log(U/(g²m₀)))`.

The horizon argument uses real-time chunks of `2n` blocks: a chunk with relative mass growth below
`g²/2` leaves one row untouched, and if every block contained a step with a negative score the
chunk would carry mass `n > g²U/2`.
