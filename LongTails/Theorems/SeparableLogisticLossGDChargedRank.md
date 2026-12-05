# Constant-step GD on separable logistic regression: charged call counts at growing rank

Lean files:
[theorem](SeparableLogisticLossGDChargedRank.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[step size](../Algorithms/SeparableLogisticChargedLevelRate.lean),
[charged count](../Proofs/SeparableLogisticChargedCount.lean),
[level recursion](../Proofs/SeparableLogisticChargedLevelWindow.lean),
[closed form](../Proofs/SeparableLogisticChargedLevelPrice.lean).

This result is built on PR #298 and on `SeparableLogisticLossGDBinomialRank`. It sharpens the
count that produces the first binomial term of that budget.

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with `‖x_i‖ ≤ R` and
margin `γ`; the last iterate must have logistic loss at most `ε`. Write `c = (R/γ)²`,
`r = ⌊c⌋ − 3`, `s = r − 1` if `c ≤ r + 3 + 1/256` and `s = r` otherwise, `Y = log(4(c+1)/ε)`,
`w = log(4(c+1))`, `X = Y/log(4/max{ε, c−(s+4)})`, and `K = ⌊Y/log 2⌋ + 1`.

## Result

Regime: `6 < c` and `nε < log 2`. Let `j ≥ 2` be the largest integer `j ≤ K` with
`(j/2)^(2^(j+1)) ≤ 2K/(j(s+1))` (or `2` if there is none), `Z = (j/2)^(2^(j+1))`,
`R = max{2, Z, 2K/(j(s+1))}` and `α = 1 + 2/(j(R−1))`. An explicit constant step reaches loss `ε`
within

`N = ⌈8(c+1)n + 8(1+w)·((1+3Y)·3α^K·Z·Σ_{i≤s} R^(s−i)·C(⌊11X⌋+1+i, i) + ((11X+5)(11X+1)+2+3Y)·C(⌊11X⌋+1+s, s))⌉`

gradient calls. The public budget is the minimum of `N` and the budget of
`SeparableLogisticLossGDBinomialRank`, so it is never larger than the earlier one.

## What changed

The earlier count bounds the number of flat events inside one level by a binomial coefficient
`C(K+s, s)`, about `(eK/s)^s`. Here each flat event is charged: by the participation inequality of
PR #298 (`SeparableLogisticChargedChain.extend`), an element whose steps all carry at most a
`1−δ` fraction of its mass adds `δ` to the chain loss, and `2/δ` charges buy one rank. An element
with a dominant step forces everything before and between to live `j = log₂(1/δ)` dyadic scales
lower. A potential `3·α^k·R^s·ζ^(charges left)` with `ζ = j/2` absorbs both branches
(`SeparableLogisticChargedCount.depth`). With `R = 2K/(j(s+1))` one has `α^K ≤ e^(s+1)`, so the
count per level is about `2eK/(j·s)` instead of `eK/s`-type terms with the constants of the
earlier budget: a gain of order `j` per level, where `j` grows like `log log (K/s)`.

## The family `c = C_k(n)`, `n = 2^30·k⁴`, `ε = e^{-k³}`

Evaluating both formulas (logarithm of the budget divided by the number of levels `s = k − 3`):

| `k` | `j` | earlier budget | this budget | gain per level |
|---|---|---|---|---|
| 30 | 3 | 9.08 | 8.94 | `e^0.14` |
| 100 | 3 | 11.20 | 10.76 | `e^0.44` |
| 1000 | 3 | 15.65 | 15.08 | `e^0.57` |
| 3000 | 3 | 17.83 | 17.24 | `e^0.59` |

So the upper bound improves by a factor about `1.77^k` at `k = 1000`. This does not remove the
`log k` per level between the upper bound and the staircase lower bound on this family: the
charged count gains `log log (K/s)` per level, which is constant there. The two bounds meet up to
`A^k` only when `log(K/s)` is much larger than `k`. Whether the remaining `log k` is necessary is
still open.
