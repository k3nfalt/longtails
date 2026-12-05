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

In the band `6 < c`, `2k+2 ≤ n`, `C_k(n) < c ≤ C_k(n) + 1/(2^20·k²)`, for every step size `η > 0`
and every number of gradient calls up to

```
⌊ x/(1600k) ⌋^(k−1)
```

there is a dataset with the public `n`, radius and margin on which GD still has loss above `ε`
(`result : NonConvergence spec budget`; the budget is `0` outside the band).

## What it is and what it is for

This is a corollary of the staircase lower bound (same branch), taken at depth `k`: in the band
`2^22·k·c·(c − C_k(n)) ≤ 16`, so the staircase's `log(2^22·k·c/(c − C_k(n)))` is at most
`2·log(4/(c − C_k(n)))`, and its sample factor `M` equals `4` because `c ≤ n − k`. PR #298
contains an equivalent lower-bound term (`SeparableLogisticRepeatedBudget.term`); its simplified
public form `(X/v)^(k−1)` with `v = 2^18·k·(1+log 4k)` loses the `log k` that this statement
keeps.

It pairs with the binomial-rank upper bound when `n ≥ 2^30·k⁴`, `ε ≤ 1/(6n²)` and
`ε ≤ c − C_k(n)`. Write `q = c − C_k(n)`, `Y = log(4(c+1)/ε)`; then `Y ≤ 3·log(1/(2nε))`.

- `q ≤ 1/(128n)`. The upper bound is
  `⌈8(c+1)n + 8(1+log(4(c+1)))·(C(⌊3Y⌋+k−1, k−2) + C(⌊15X⌋+k, k−1))⌉` with `X = Y/log(4/q) ≤ 3x`,
  and `C(⌊15X⌋+k, k−1) ≤ (e(2+45x/(k−1)))^(k−1)`.
- `1/(128n) < q ≤ 1/(2^20·k²)`. The upper bound is
  `⌈8(c+1)n + 8(1+log(4(c+1)))·((1+3Y)·C(⌊2Y⌋+⌊11X⌋+k, k−3) + ((11X+5)(11X+1)+2+3Y)·C(⌊11X⌋+k−2, k−3))⌉`
  with `X = Y/log(4/max{ε, c−(k+1)})`. PR #298 proves `log(4/q) ≤ 2·log(4/(c−(k+1)))` in this
  range (`SeparableLogisticGroupLogs.shifts`), so `X ≤ 6x` and the last product is at most
  `((66x+5)² + 3Y)·(e(1+(66x+1)/(k−3)))^(k−3)`.

So for `x ≥ 3200k` the `X`-term of the upper bound and the lower bound here are both
`(Θ(x/k))^(k−1)` with constants of the form `A^(k−1)` (times `k²`, and plus `Y·(Ax/k)^(k−3)`, in
the second case), with no `log k`. The full bounds match up to these factors and `log c` in the
part of the band where that term dominates `8(c+1)n` and the rank-`k−2` term. These comparisons
are arithmetic on the Lean budgets and are not themselves formalized.

## Limitations

- Only `c − C_k(n) ≤ 1/(2^20·k²)`; the pairing with the upper bound also needs `n ≥ 2^30·k⁴`.
- No `Θ(cn)` term (PR #298 proves that part of the lower bound separately).
- The rank-`k−2` term of the upper bound is matched only up to `(A·log k)^(k−2)` by the known
  lower bounds.

## Verification

`lake build LongTails.Theorems.SeparableLogisticLossGDBandLowerBound` passes; `#print axioms`
shows `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.
