# Constant-step GD on separable logistic regression: depth beyond half the sample

Lean files:
[theorem](SeparableLogisticLossGDDeepRingLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[parameters and geometry](../Proofs/SeparableLogisticRingBudget.lean) (`deep_geometry`, `deep`,
`deepCount`, `deep_at`); the dynamics are those of
[SeparableLogisticLossGDRingLowerBound](SeparableLogisticLossGDRingLowerBound.md).

This is a lower bound only. It covers small samples (`n` comparable to the depth), where the
staircase bound stops at depth `n/2` and the ring bound needs `2r ≤ (n−r)²`.

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with exact radius `R`
and exact margin `γ`, one positive step chosen from the public parameters; success means logistic
loss at most `ε`. Write `c = (R/γ)²`, `g = γ/R = 1/√c`, `L = log(1/(2nε))`.

## Result

For an integer `2 ≤ r < n` put `N = n − r`, `κ = N − (2r+N)·g`, `σ = 1 − N·g`,
`M = max{4, ⌈2(n+N)c/N²⌉}` and

`m_r = ⌊(L − 25·M·log(2^17·r²·c/(min{κ,1}·σ))) / (100·M·r·log(12/σ))⌋ − 1`.

**Theorem (`result : NonConvergence spec budget`).** For every valid parameter choice, every
positive step and every budget `b ≤ max{ m_r^(r−1) : 2 ≤ r < n, κ > 0, σ > 0 }` there is a dataset
with exactly the public radius and margin on which GD still has loss `> ε` after `b` queries.
The budget is `0` (an empty statement) when no depth is admissible or `m_r ≤ 0`.

The two gates read `√c > (n+r)/(n−r)` and `√c > n−r`. In particular depth `r = n−1` is admissible
as soon as `c > (2n−1)²`, and the exponent of `log(1/ε)` is then `n−2`.

## What changes in the construction

The earlier instances use `r` counter rows whose Gram matrix has row sums close to `1`, and
`N = n−r` identical helper rows that cancel the first step. The helper must then have inner
product about `−1/N` with every counter row, which forces `N² > r`: depth at most about
`n − √n`, and in the stated theorems `r ≤ n/2`.

Here the counter rows keep the ring coupling but the row sum is lowered to `s = N·g` (neighbour
coupling `a = (1−s)·r/(3(r−1))`). The helper only needs inner product about `−s/N = −g` with the
counters, and the norm constraint becomes `g² + r·g·(1+g)²/(N − r·g) ≤ 1`, which is exactly
`(2r+N)·g ≤ N`. The small row sum costs margin, which is why the gate is on `√c` rather than on
`c − r`. The ring proof modules were generalized to arbitrary row sums for this
(`ring_helper`, `symmetric`, `combined`); the moderate-step branch needs `M·N²·g² ≥ 2(N+r)`,
which is the second term in `M`.

## Checks against known thresholds

- `n = 4`, `r = 2`: the gates give `c > 9`. PR #298 reports `9` as the depth-2 threshold for four
  samples, where the identical-helper threshold `C_2(4)` is `10`.
- When `N² ≥ 2r + N` the row sum `N·g` would exceed `1` at the threshold; that range is covered
  by `SeparableLogisticLossGDRingLowerBound` with threshold `C_r(n)`, which needs `2r ≤ N²`.

## Where this leaves the small-sample gap

For fixed `n` and `c > (2n−1)²` the lower bound is now of order `(L/(K·n³·c))^(n−2)` (from
`M ≈ 2(n+1)c`), against rank-limited upper bounds whose exponent of `L` is also `n−2`
(Wen–Wen–Teng, arXiv:2610.01459; Gong–Li, arXiv:2610.06675; PR #298). The exponent of
`log(1/ε)` therefore matches; before, the lower exponent was at most `n/2 − 1`. The dependence on
`c` does not match (a polynomial factor in `c` and `n` per level) and is open. For
`n < c ≤ (2n−1)²` the admissible depth is the largest `r` with `(n+r)/(n−r) < √c`, about
`n·(√c−1)/(√c+1)`, and it is open whether a deeper instance exists.

## Non-vacuity

`n = 6`, `c = 144`, `r = 5`: `N = 1`, `g = 1/12`, `κ = 1/12`, `σ = 11/12`, `M = 2016`; the
per-level cost is `100·2016·5·log(144/11) ≈ 2.593·10⁶` and the subtracted term is
`25·2016·log(2^17·25·144·144/11) ≈ 1.136·10⁶`, so the budget is
`(⌊(L − 1.136·10⁶)/(2.593·10⁶)⌋ − 1)^4`, at least `2^4` once `L ≥ 8.92·10⁶`. The constants are
large; the statement concerns high precision.

## Scope

- Lower bound for the stated setup and algorithm family only (one constant step, any value).
- The hard dataset depends on the public parameters, the step and the depth, not on a seed.
- Requires `n − r < √c`; it does not replace the ring bound when helpers are plentiful.
