# Constant-step GD on separable logistic regression: a shorter initial phase with few helper rows

Lean files:
[theorem](SeparableLogisticLossGDShortPrefixLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[parameters](../Proofs/SeparableLogisticShortPrefix.lean); the hard instance and its dynamics are
those of PR #298's initial-phase construction
([SeparableLogisticRepeatedDepth](../Proofs/SeparableLogisticRepeatedDepth.lean), `with_prefix`).

This is a lower bound only. It lowers the margin threshold for the exponent of `log(1/ε)` in a
narrow range of depths; it does not close the gap.

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with exact radius `R`
and exact margin `γ`, one positive step chosen from the public parameters; success means logistic
loss at most `ε`. Write `c = (R/γ)²`.

## Result

For `2 ≤ r < n` put `k = n−r`, `J = ⌈√(1+r/k²)/2⌉ − 1`, `u = 2J+1`, `ρ = r/(uk)²`,

`C = (1 + r + 2r/(uk)) / (1 − ρ)`,
`s = 1 − min{ (1−ρ)(1−C/c), (1 − k²u(u−2)/r)/2 }`.

**Theorem (`result : NonConvergence spec budget`).** For every valid parameter choice, every
positive step and every `r` with `J ≥ 1`, `k²u(u−2) < r < (uk)²` and `C < c`, there is a dataset
with exactly the public radius and margin on which GD still has loss `> ε` after

`(⌊log V / (4(r−1)·log((r−1)/(1−s)))⌋ − 1)^(r−1)` calls, where
`V = (1/(2nε))^(1/100) / (1024·max{c/r, n·u²/(1−s)})`.

The budget is the maximum over `r` and is `0` when no depth is admissible.

## What is new

PR #298's initial-phase branch lets the helper rows fire `J' = ⌈√(1+r/k²)/2⌉` times before the
counter rows are balanced, and requires `r ≤ k²u'(u'−2)` with `u' = 2J'+1`; the helper norm is then
limited by the requirement that the helpers keep firing. When `r > k²u(u−2)` for the smaller
`u = u'−2`, that requirement is automatic and the only constraint is that the helper row has norm
at most `R`, which is the condition `c > C` above. The proof supplies these parameters to #298's
`with_prefix` lemma; no new dynamics are needed.

Smallest `c` admitting depth `r`:

| `n` | `r` | this theorem | best earlier branch (both PRs) |
|---|---|---|---|
| 5 | 4 | 13.8 | 34.4 |
| 6 | 5 | 21 | 35 |
| 7 | 6 | 33 | 36.25 |
| 15 | 13 | 28.7 | 74.0 |
| 20 | 18 | 50 | 83.3 |
| 60 | 56 | 108.5 | 210.7 |

For `n = 5` the lower exponent is now `n−2 = 3` for every `c > 13.8`. For other depths (for
example every depth at `n = 10`) the earlier branches are at least as good.

## Open

A leading-order model of the first few steps (large step, nearly orthogonal counter rows, `k`
copies of one helper row with inner products `−τ_i`, each row firing with weight `0`, `1/2` or
`1`) reproduces the three thresholds PR #298 proves sharp (`33/4` for `n = 3`; `7` and `9` for
`n = 4`) and the value `13.8` above. It also predicts lower thresholds from patterns in which
one counter row fires before the helpers, for example `8.5` for `n = 5`, `r = 3` and `10` for
`n = 6`, `r = 4` (proved: `16` and `16.5`). These predictions are numerical and not formalized,
and no matching upper bound is known for `n ≥ 5`.

## Non-vacuity

`n = 5`, `c = 20`, `r = 4`: `k = 1`, `J = 1`, `u = 3`, `ρ = 4/9`, `C = 13.8`, `s = 7/8`,
`V = (1/(10ε))^(1/100)/368640`, and the budget is `(⌊log V/(12·log 24)⌋ − 1)³`, which is `2³ = 8` at
`log(1/(10ε)) = 12730` and `24³ = 13824` at `10⁵`.

## Scope

- Lower bound for the stated setup and algorithm family only (one constant step, any value).
- The hard dataset depends on the public parameters, the step and the depth, not on a seed.
