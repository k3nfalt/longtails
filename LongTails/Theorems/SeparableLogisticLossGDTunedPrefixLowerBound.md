# Constant-step GD on separable logistic regression: helper-first start with tuned counter coupling

Lean files:
[theorem](SeparableLogisticLossGDTunedPrefixLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[parameters](../Proofs/SeparableLogisticTunedPrefix.lean).
The construction and its dynamics are PR #298's (`SeparableLogisticRepeatedDepth.with_prefix`);
only the choice of parameters is new.

This is a lower bound only. It lowers the margin threshold for the top exponent `n−2` of
`log(1/ε)` at `n = 5, 6` and `n = 17,…,22`; it does not close the gap.

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with exact radius `R`
and exact margin `γ`, one positive step chosen from the public parameters; success means logistic
loss at most `ε`. Write `c = (R/γ)²`, `G = 1/c`.

## Idea

PR #298's initial-phase construction has `r` counter rows with pairwise inner product `−a`,
`k = n−r` copies of a helper row, and `J` helper-only updates after the first one. With
`u = 2J+1`, `w = uk` and `s = 1−(r−1)a`, the helper's squared norm is

`L(s) = G + r·(G + s/w)²/(s − rG)`,

and the construction needs `L ≤ 1` and `k(u−2)·L < r·s/w` (the helpers still fire at their last
update). The earlier budgets (#298's branch and the
[short-prefix theorem](SeparableLogisticLossGDShortPrefixLowerBound.md)) take `s` close to `1`,
which gives the threshold `(1+r+2r/w)/(1−r/w²)`. But `L(s)` is not monotone in `s`: at
`s = (w+2r)·G` it equals `(1+2r/w)²·G`, its minimum. So a strong coupling between the counters
makes the helper shorter, and the threshold becomes `c > (1+2r/w)²` whenever that value of `s` is
below `1` and the firing condition holds. For `n = 4`, `r = 3` this gives `9`, the value PR #298
proves sharp; for `u = 1` it is the condition `√c > (2r+k)/k` of PR #298's other branch.

## Result

**Theorem (`result : NonConvergence spec budget`).** For `2 ≤ r < n`, `J < n` and a grid index
`0 ≤ i ≤ 7`, let `s = max{(8+i)/16, (w+2r)·G}`, `L = L(s)`, `δ = r·s/w − k(u−2)·L` and
`a = (1−s)/(r−1)`. Suppose `c ≥ 4`, `s < 1`, `rG < s`, `L ≤ 1` and `δ > 0`. Then for every
positive step there is a dataset with exactly the public radius and margin on which GD has loss
`> ε` after `(⌊log V/(4(r−1)·log(1/a))⌋ − 1)^(r−1)` calls, where
`V = (1/(2nε))^(1/100)/(1024·max{nu, 1/a, 1/D})` and `D = min{1/8, nG/4, δw/(4r), δ}`. The budget
is the maximum over `r`, `J`, `i`, and `0` when no triple is admissible.

The floor `(8+i)/16` keeps `s ≥ 1/2` and lets the firing condition be met when it, rather than the
norm, is binding. The conditions are stated in the budget as inequalities in `c`; the closed form
`c > (1+2r/w)²` above is their solution when the floor is inactive.

## Thresholds

Smallest `c` at which the top depth `r = n−1` is admissible (exponent `n−2`), evaluated from the
Lean gate on a grid of step `0.01`; "earlier" is the best of the other branches of this pull
request and #298.

| `n` | this theorem | `(J, i)` | earlier |
|---|---|---|---|
| 5 | 13.45 (`121/9`) | (1, 0) | 13.8 |
| 6 | 18.78 (`169/9`) | (1, 0) | 21 |
| 17 | 61.17 | (2, 7) | 65 |
| 18 | 68.24 | (2, 6) | 77.5 |
| 19 | 76.42 | (2, 5) | 93.6 |
| 20 | 83.62 | (2, 5) | 108 |
| 21 | 89.17 | (2, 4) | 111 |
| 22 | 100.78 | (2, 3) | 114 |

For `7 ≤ n ≤ 11` the [four-update start](SeparableLogisticLossGDRelayLowerBound.md) is better, and
for `12 ≤ n ≤ 16` the earlier branches are. With PR #298's upper budget, of degree `n−2` in
`log(1/ε)` at fixed `n` and `c`, the count is `Θ_c(log(1/ε)³)` for `n = 5`, `c > 121/9` and
`Θ_c(log(1/ε)⁴)` for `n = 6`, `c > 169/9`.

## Open

- No upper bound matching these thresholds is known for `n ≥ 5`.
- The grid for `s` is coarse; for `n ≥ 17` a finer one lowers the threshold slightly
  (`97.1` instead of `100.78` at `n = 22`).

## Non-vacuity

`n = 5`, `c = 13.6`, `r = 4`, `J = 1`, `i = 0`: `s ≈ 0.809`, `a ≈ 0.0637`, `D ≈ 0.0169`, all
conditions hold, and the budget is `(⌊(L/100 − 11.02)/33.04⌋ − 1)³` with `L = log(1/(10ε))`,
which is `301³ ≈ 2.7·10⁷` at `L = 10⁶`. No earlier branch gives exponent `3` at `n = 5`,
`c = 13.6`.

## Scope

- Lower bound for the stated setup and algorithm family only (one constant step, any value).
- The hard dataset depends on the public parameters, the step and `(r, J, i)`, not on a seed.
