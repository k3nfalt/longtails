# Constant-step GD on separable logistic regression: a four-update start (helper, counters, helper)

Lean files:
[theorem](SeparableLogisticLossGDRelayLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[first four updates](../Proofs/SeparableLogisticLeadBurn.lean) (`relay`),
[helper row and start condition](../Proofs/SeparableLogisticLeadStart.lean) (`helper_row`, `relay_starts`),
[parameters](../Proofs/SeparableLogisticLeadBudget.lean) (`relayCount`, `relay_at`).
The later dynamics are PR #298's (`SeparableLogisticRepeatedScale.from_start`).

This is a lower bound only. It lowers the margin threshold for the top exponent `n−2` of
`log(1/ε)` at `7 ≤ n ≤ 11`, and for exponent `n−3` at larger `n`; it does not close the gap.

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with exact radius `R`
and exact margin `γ`, one positive step chosen from the public parameters; success means logistic
loss at most `ε`. Write `c = (R/γ)²`, `G = 1/c`.

## Construction

As in the [three-update construction](SeparableLogisticLossGDLeadLowerBound.md): `r` counter rows
with pairwise inner product `−a` and `k = n−r` copies of one helper row. Here the first `j`
counters have inner product about `−3/(5k)` with the helper and the others about `−1/(5k)`.
After the first update the helpers are misclassified and all counters are not; the second update
is carried by the helpers, the third by the first `j` counters, the fourth by the helpers again.
After it all `r` counter scores are at prescribed small values and PR #298's amplification
schedule starts. The helper receives three units of weight in the start instead of one, so its
inner products with the counters, and hence its norm, are smaller.

To leading order (`a → 0`) the helper has squared norm
`ν₀ = G + j(G+3/(5k))² + (r−j)(G+1/(5k))² + G·P₀²/(1−rG)`, `P₀ = (r+2j)/(5k) + rG`, and the
requirements are `ν₀ ≤ 1` and `kν₀ ≤ (r+2j)/(5k) ≤ 3kν₀ ≤ (r+8j)/(5k)` (helpers fire at the
second update, are quiet at the third, fire at the fourth).

## Result

**Theorem (`result : NonConvergence spec budget`).** Let `σ` be the smallest slack in the four
leading-order requirements and `a = min{1/(4r), σ(1−rG)²/(r+2j)² + i/(64r)}` for an index
`0 ≤ i ≤ 16`. With `s = 1−(r−1)a`,
`x = G+(s−2ja+2(1+a))/(5k)`, `y = G+(s−2ja)/(5k)`, `P = jx+(r−j)y` and the exact helper norm
`ν = G + (jx² + (r−j)y² + (a+G)P²/(s−rG))/(1+a)`, suppose

`c ≥ 4`, `a > 0`, `rG < s`, `ν ≤ 1`, `kν + a ≤ P − rG`, `P − rG + a ≤ 3kν`,
`3kν + a ≤ P − rG + 2j(x−G)`.

Then for every positive step there is a dataset with exactly the public radius and margin on
which GD has loss `> ε` after `(⌊log V/(4(r−1)·log(1/a))⌋ − 1)^(r−1)` calls, where
`V = (1/(2nε))^(1/100)/(1024·max{n, 1/D})` and
`D = min{a/2, nG/4, 5ka/(4(r+2j)), 5(s−rG)a/(24P)}`. The budget is the maximum over `2 ≤ r < n`,
`1 ≤ j < r` and `0 ≤ i ≤ 16`, and `0` when no triple is admissible. The index `i` puts the coupling
`a` on a grid: a larger coupling raises the helper norm, which helps when the binding requirement
is that the helpers stay quiet at the third update (`n ≥ 9` at top depth).

The theorem assumes the displayed exact inequalities; it does not derive them from `σ > 0`.

## Thresholds

Smallest `c` at which depth `r` is admissible, evaluated from the Lean gate conditions on a grid
of step `0.02`; "earlier" is the best of the other branches of this pull request and #298.

| `n` | `r` | `j` | window of `c` (or its lower end) | earlier threshold |
|---|---|---|---|---|
| 7 | 6 | 1 | 24.12 – >400 | 33 |
| 8 | 7 | 1 | 26.62 – >400 | 37.9 |
| 9 | 8 | 1 | 31.40 (`i = 6`) | 39.7 |
| 10 | 9 | 1 | 36.54 (`i = 11`) | 41.7 |
| 11 | 10 | 1 | 41.92 (`i = 15`) | 43.75 |
| 8 | 6 | 3 | 30.22 – >400 | 14.9 (three-update start is better) |

With PR #298's upper budget, whose degree in `log(1/ε)` is `n−2` at fixed `n` and `c`, the count
is `Θ_c(log(1/ε)^(n−2))` for `n = 7`, `c > 24.12` and `n = 8`, `c > 26.62` (earlier `33`, `37.9`).
For `n = 5, 6` the short-prefix thresholds `13.8` and `21` remain the best, and for `r ≤ n−2`
the three-update start is better at the sizes checked. Starts of this alternating type with more
updates are not formalized.

## Open

- No upper bound matching these thresholds is known for `n ≥ 5`; whether exponent `n−2` already
  occurs below them is open.
- The dependence of the constant on `c` near the threshold is not uniform.

## Non-vacuity

`n = 7`, `c = 28`, `r = 6`, `j = 1`, `i = 0`: `a ≈ 1.28·10⁻³`, `D ≈ 1.15·10⁻⁴`, all gates hold, and the
budget is `(⌊(L/100 − 16.0)/133.3⌋ − 1)⁵` with `L = log(1/(14ε))`: `7776` at `L = 10⁵` and about
`2.07·10⁹` at `L = 10⁶`. No earlier branch gives exponent `5` at `n = 7`, `c = 28`.

## Scope

- Lower bound for the stated setup and algorithm family only (one constant step, any value).
- The hard dataset depends on the public parameters, the step and the pair `(r, j)`, not on a seed.
