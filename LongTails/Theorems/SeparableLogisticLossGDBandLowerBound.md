# Constant-step GD on separable logistic regression: lower bound in the threshold band

Lean files:
[theorem](SeparableLogisticLossGDBandLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[staircase lower bound it is derived from](SeparableLogisticLossGDStaircaseLowerBound.lean),
[matching upper bound](SeparableLogisticLossGDBinomialRank.lean).

## Statement

Setup as in the other notes: `n` samples with `‖x_i‖ ≤ R` and margin `γ`, constant-step GD from
zero on the logistic loss, target loss `ε`. Write `c = (R/γ)²`, `k = ⌊c⌋ − 1`,
`C_k(n) = k + n²/((n−k)²−k)` and

```
x = log(1/(2nε)) / log(4/(c − C_k(n))).
```

In the band `6 < c`, `2^30·k⁴ ≤ n`, `C_k(n) < c ≤ C_k(n) + 1/(128n)`, for every step size `η > 0`
and every number of gradient calls up to

```
⌊ x/(1600k) ⌋^(k−1)
```

there is a dataset with the public `n`, radius and margin on which GD still has loss above `ε`
(`result : NonConvergence spec budget`; the budget is `0` outside the band).

## What it is and what it is for

This is a corollary of the staircase lower bound (same branch), taken at depth `k`: in the band
`c − C_k(n) ≤ 1/(128n)` and `2^22·k·c ≤ n/256`, so the staircase's
`log(2^22·k·c/(c − C_k(n)))` is at most `2·log(4/(c − C_k(n)))` and its sample factor `M` equals
`4`. PR #298 contains an equivalent lower-bound term (`SeparableLogisticRepeatedBudget.term`);
its simplified public form `(X/v)^(k−1)` with `v = 2^18·k·(1+log 4k)` loses the `log k` that this
statement keeps.

It pairs with the binomial-rank upper bound. In the same band that upper bound is

```
⌈ 8(c+1)n + 8(1+log(4(c+1)))·( C(⌊3Y⌋+k−1, k−2) + C(⌊15X⌋+k, k−1) ) ⌉,
Y = log(4(c+1)/ε),  X = Y/log(4/max{ε, c − C_k(n)}).
```

When `ε ≤ 1/(6n²)` one has `Y ≤ 3·log(1/(2nε))`, hence `X ≤ 3x` (for `ε ≤ c − C_k(n)`), and
`C(⌊15X⌋+k, k−1) ≤ (e(2+45x/(k−1)))^(k−1)`. So the second binomial and the lower bound here are
both `(Θ(x/k))^(k−1)` once `x ≥ 3200k`, with constants of the form `A^(k−1)` and no `log k`. The
full bounds match up to `A^(k−1)·log c` in the part of the band where that binomial dominates
`8(c+1)n` and the first binomial. That last comparison is arithmetic on the two Lean budgets and
is not itself formalized.

## Limitations

- Only the threshold band, and only large `n`.
- No `Θ(cn)` term (PR #298 proves that part of the lower bound separately).
- The rank-`k−2` term `C(⌊3Y⌋+k−1, k−2)` of the upper bound is matched only up to
  `(A·log k)^(k−2)` by the known lower bounds.

## Verification

`lake build LongTails.Theorems.SeparableLogisticLossGDBandLowerBound` passes; `#print axioms`
shows `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.
