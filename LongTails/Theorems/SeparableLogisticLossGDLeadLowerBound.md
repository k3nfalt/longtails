# Constant-step GD on separable logistic regression: counter rows that fire before the helpers

Lean files:
[theorem](SeparableLogisticLossGDLeadLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[first three updates](../Proofs/SeparableLogisticLeadBurn.lean),
[helper row and start condition](../Proofs/SeparableLogisticLeadStart.lean),
[parameters](../Proofs/SeparableLogisticLeadBudget.lean).
The later dynamics are PR #298's (`SeparableLogisticRepeatedScale.from_start`).

This is a lower bound only. It lowers the margin threshold for a given exponent of `log(1/ε)`
when the sample size is moderate; it does not close the gap.

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with exact radius `R`
and exact margin `γ`, one positive step chosen from the public parameters; success means logistic
loss at most `ε`. Write `c = (R/γ)²`, `G = 1/c`.

## Construction

There are `r` counter rows with pairwise inner product `−a`, and `k = n−r` copies of one helper
row. The first `j` counter rows have inner product about `−1/k` with the helper, the others about
`−1/(3k)`. After the first update (all weights `1/2`) the first `j` counters are misclassified
and the helpers are not; the second update is carried by those `j` counters; this makes the
helpers misclassified, and the third update is carried by the `k` helpers. After it all `r`
counter scores are at prescribed small values and PR #298's amplification schedule starts.
For `n = 4`, `r = 2`, `j = 1` this is PR #298's four-row construction (threshold `c > 7`).

To leading order (`a → 0`) the helper has squared norm
`ν₀ = G + j(G+1/k)² + (r−j)(G+1/(3k))² + G·P₀²/(1−rG)`, `P₀ = (r+2j)/(3k) + rG`, and the three
requirements are: norm at most one, `ν₀ ≤ 1`; helpers quiet at the second update,
`k·ν₀ ≥ (r+2j)/(3k)`; helpers firing at the third, `k·ν₀ ≤ (r+8j)/(3k)`.

## Result

**Theorem (`result : NonConvergence spec budget`).** Let `σ` be the smallest slack in the three
leading-order requirements and `a = min{1/(4r), σ(1−rG)²/(r+2j)²}`. With `s = 1−(r−1)a`,
`x = G+(s−2ja+2(1+a))/(3k)`, `y = G+(s−2ja)/(3k)`, `P = jx+(r−j)y` and the exact helper norm
`ν = G + (jx² + (r−j)y² + (a+G)P²/(s−rG))/(1+a)`, suppose

`c ≥ 4`, `a > 0`, `rG < s`, `ν ≤ 1`, `kν + a ≤ P − rG + 2j(x−G)`, `P − rG + a ≤ kν`.

Then for every positive step there is a dataset with exactly the public radius and margin on
which GD has loss `> ε` after `(⌊log V/(4(r−1)·log(1/a))⌋ − 1)^(r−1)` calls, where
`V = (1/(2nε))^(1/100)/(1024·max{n, 1/D})` and
`D = min{a/2, nG/4, 3ka/(4(r+2j)), 3(s−rG)a/(8P)}`. The budget is the maximum over `2 ≤ r < n`
and `1 ≤ j < r`, and `0` when no pair is admissible.

The three displayed inequalities are the exact versions, at coupling `a`, of the leading-order
requirements. The theorem assumes them; it does not derive them from `σ > 0`. Evaluating the
budget on a grid of `c` (step `0.02`), they hold on the whole leading-order window in every case
listed below.

## Thresholds

Smallest `c` at which depth `r` is admissible (exponent `r−1` of `log(1/ε)`), evaluated from the
Lean gate conditions; "earlier" is the best of the other branches of this pull request and #298.
The window's upper end is where the helpers stop being quiet at the second update; in each row it
lies above the earlier threshold, so the union is an interval.

| `n` | `r` | `j` | window of `c` | earlier threshold |
|---|---|---|---|---|
| 4 | 2 | 1 | 7.0 – 52 | 9 (general branches; 7 by #298's four-row proof) |
| 5 | 3 | 1 | 8.52 – 33.2 | 16 |
| 6 | 4 | 1 | 10.02 – 28.0 | 16.5 |
| 8 | 5 | 3 | 12.7 – 105 | 18.8 |
| 10 | 6 | 4 | 14.9 – 175 | 16 |
| 10 | 7 | 2 | 15.7 – 47.0 | 25.3 |
| 14 | 10 | 4 | 20.7 – 85 | 34.2 |
| 20 | 15 | 7 | 28.6 – 136 | 45 |
| 20 | 16 | 4 | 29.5 – 70 | 40.5 |

For `n = 10` the lower exponent is now `6` for `c > 15.7` (earlier: `c > 25.3`), still short of
`n−2 = 8`, which needs `c > 41.7`.

## Open

- No upper bound matching these thresholds is known for `n ≥ 5`. For `n = 3, 4` PR #298 proves
  that `33/4`, `7` and `9` are sharp, and the same three-step model reproduces them.
- The coupling is uniform, so each level costs `log(1/a)` with `a ≲ 1/r`.
- Longer initial phases (more than three updates) are not covered.

## Non-vacuity

`n = 5`, `c = 10`, `r = 3`, `j = 1` (`k = 2`): `a = 0.0042`, `D ≈ 9.7·10⁻⁴`, all gates hold, and
the budget is `(⌊(L/100 − 13.87)/(8·log(1/a))⌋ − 1)²` with `L = log(1/(10ε))`: `441` at
`L = 10⁵` and `51529` at `L = 10⁶`. No earlier branch gives exponent `2` at `n = 5`, `c = 10`.

## Scope

- Lower bound for the stated setup and algorithm family only (one constant step, any value).
- The hard dataset depends on the public parameters, the step and the pair `(r, j)`, not on a seed.
