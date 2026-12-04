# Constant-step GD on separable logistic regression: binomial call count in the threshold band

Lean files:
[theorem](SeparableLogisticLossGDThresholdBand.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[step size](../Algorithms/SeparableLogisticBinomialGroupRate.lean),
[counting lemma](../Proofs/SeparableLogisticBinomialCounting.lean),
[selection lemma](../Proofs/SeparableLogisticBinomialSelection.lean).

This result is built on top of PR #298 (`SeparableLogisticLossGD.lean` and its proof modules, at
commit `195b900b`). It changes one step of that proof and reuses everything else.

## Setup

The setup is unchanged: `n` samples with `‖x_i‖ ≤ R` and margin `γ`, the logistic loss
`(1/n) Σ log(1+exp(-⟨w,x_i⟩))`, gradient descent from zero with one constant step `η > 0` chosen
from the public parameters `(n, ε, γ, R)`, and the last iterate must have loss at most `ε`.
Write `c = (R/γ)²`, `k = ⌊c⌋ − 1`, `r = k − 2`, and

```
C_k(n) = k + n²/((n−k)²−k),   Y = log(4(c+1)/ε),   X = Y / log(4/max{ε, c − C_k(n)}).
```

## Result

In the band

```
6 < c,   2^30·k⁴ ≤ n,   nε < log 2,   c ≤ C_k(n) + 1/(128n)
```

a constant step (given explicitly in the algorithm file) reaches loss `ε` within

```
⌈ 8(c+1)n + 8(1+log(4(c+1))) · ( C(⌊3Y⌋+k−1, k−2) + C(⌊15X⌋+k, k−1) ) ⌉
```

gradient calls, where `C(a,b)` is a binomial coefficient. Outside the band the theorem returns the
algorithm and budget of PR #298 unchanged, so the statement is a `Convergence` result for the
whole setup, and is new only inside the band.

Since `C(m+j, j) ≤ (e(1+m/j))^j`, the bound is at most

```
8(c+1)n + 8(1+log(4(c+1))) · ( (e(1+3Y/(k−2)))^(k−2) + (e(1+15X/(k−1)))^(k−1) ).
```

## What was known and what is new

In the same band PR #298 proves the upper bound `⌈16cn + (2^25·L)^(k−2) + (2^25·X₀)^(k−1)⌉` and
the lower bound `⌊cn/2^44 + (L/v)^(k−2) + (X₀/v)^(k−1)⌋` with `L = log(2/ε)`,
`X₀ = L/log(4/max{ε, c−C_k(n)})` and `v = 2^18·k·(1+log 4k)`
(`SeparableLogisticGroupRange.upper` and `.lower`). The exponents match, but the bases differ by
`2^43·k·(1+log 4k)` per level: the lower bound has a `1/k` per level that the upper bound lacks.
PR #298 lists this growing-rank gap as open.

The new bound has the `1/k` per level in the upper bound. With `Y ≤ 2L` and `X ≤ 2X₀`, and for
`L ≥ k`, the ratio between the new upper bound and the PR #298 lower bound is at most
`(A·(1+log 4k))^(k−1)` times `log c` for a universal constant `A`; previously it was
`(A·k·(1+log 4k))^(k−1)`. So in the band the complexity is now

```
Θ(cn) + (Θ(L/k) up to a factor 1+log 4k)^(k−2) + (Θ(X₀/k) up to a factor 1+log 4k)^(k−1)
```

up to the `log c` prefactor. The remaining `1+log 4k` per level is not removed here.

## Mechanism

PR #298 splits the trajectory into windows and bounds the number of windows in which only a group
of `r+1` rows is active. Its counting lemma (`SeparableLogisticCounting.interval_count`) uses the
recursion `N_{j+1} ≤ H·N_j`, with `H` the number of scales, giving `2·H^r`. Two changes:

1. `SeparableLogisticBinomialCounting.binomial_count`. Cut the window at the last minimal suffix
   in which every row of the group is touched. By the contraction lemma of PR #298
   (`SeparableLogisticGroupWindows.contraction`, used unchanged) the mass accumulated before the
   suffix is smaller by a fixed factor, so the prefix has one scale fewer; the suffix minus its
   first window misses one row, so it has one row fewer. This gives the Pascal recursion
   `W(j+1, K+1) ≤ W(j+1, K) + 1 + W(j, K+1)` and `W(r, K) ≤ 2·C(K+r, r) − 1` instead of
   `2(K+1)^r`.
2. `SeparableLogisticBinomialSelection.select`. The nested-stretch selection of PR #298 used
   `K+1` equal sub-blocks per level, giving width `(K+1)^r(K+2)`. Here the `j`-th sub-block is
   only as long as needed for a block whose growth is below `(3/2)^(j+1)`, giving width at most
   `2·C(K+r+1, r+1)`.

The remaining modules (`…BinomialWindows`, `…BinomialSpan`, `…BinomialGroupHitting`,
`…BinomialGroupFormula`, and the step size) are the PR #298 modules `…GroupWindows.count`,
`…GroupSpan`, `…GroupHitting`, `…GroupFormula`, `…GroupRate` with the window length
`max((K+1)^(r−1)(K+2), 2(J+1)^(r+1))` replaced by `2·max(C(K+r, r), C(J+r+1, r+1))`.

## Limitations

- New only in the band `c ≤ C_k(n) + 1/(128n)` (width `O(k/n)` above each integer `k+1 > 6`),
  with `n ≥ 2^30·k⁴`. For `C_k(n) + 1/(128n) < c ≤ k+2` PR #298 uses a different argument
  (`SeparableLogisticGrowingFormula`); its bound there is not improved by this change.
- A factor `1+log 4k` per level remains between upper and lower bounds, as does the `log c`
  prefactor on the upper bound.
- Constants are large.
- The dependency on PR #298 is real: this file imports its theorem and proof modules.

## Verification

`lake build LongTails.Theorems.SeparableLogisticLossGDThresholdBand` passes; no `sorry` or added
axioms.
