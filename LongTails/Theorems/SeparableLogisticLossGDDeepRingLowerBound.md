# Constant-step GD on separable logistic regression: ring coupling with few helper rows

Lean files:
[theorem](SeparableLogisticLossGDDeepRingLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[parameters and geometry](../Proofs/SeparableLogisticRingBudget.lean) (`deep_geometry`, `deep`,
`deepCount`, `deep_at`); the dynamics are those of
[SeparableLogisticLossGDRingLowerBound](SeparableLogisticLossGDRingLowerBound.md).

This is a lower bound only, for depths `r` with few helper rows (`n−r < √c`).

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with exact radius `R`
and exact margin `γ`, one positive step chosen from the public parameters; success means logistic
loss at most `ε`. Write `c = (R/γ)²`, `g = γ/R = 1/√c`, `L = log(1/(2nε))`.

## Result

For an integer `2 ≤ r < n` put `N = n − r`, `κ = N − (2r+N)·g`, `σ = 1 − N·g`,
`M = max{4, ⌈2(n+N)c/N²⌉}` and

`m_r = min{ ⌊(L − 24·log(2^17·r²·c/(min{κ,1}·σ))) / (96·r·log(12/σ))⌋ − 1,
           ⌊exp((L/(27·M) − log(4096·M))/r)/2⌋ }`.

**Theorem (`result : NonConvergence spec budget`).** For every valid parameter choice, every
positive step and every budget `b ≤ max{ m_r^(r−1) : 2 ≤ r < n, κ > 0, σ > 0 }` there is a dataset
with exactly the public radius and margin on which GD still has loss `> ε` after `b` queries.
The budget is `0` (an empty statement) when no depth is admissible or `m_r ≤ 0`.

The gates read `√c > (n+r)/(n−r)` and `√c > n−r`. Depth `r = n−1` is admissible once
`c > (2n−1)²`, and the exponent of `log(1/ε)` is then `n−2`.

## Relation to PR #298 (cross-check)

The depth threshold is not new. PR #298's lower theorem, in the commit this pull request is based
on, has a branch with gate `2r√c ≤ k(c−1)−2r` (`k = n−r`), which is the same inequality
`√c ≥ (n+r)/(n−r)`, with a variable row sum `s < 1` and uniform coupling `a = (1−s)/(r−1)`; it
already gives exponent `n−2` for fixed `n` and large `c`. The two derivations are independent and
agree on the gate. An earlier version of this note claimed the exponent was new, and described
`c > 9` as the known depth-2 threshold for four samples; both statements were wrong.

The gate is not the best known depth condition when there are few helper rows. PR #298's lower
theorem has a further branch with an initial phase of `J = ⌈√(1+r/k²)/2⌉` rounds: with
`u = 2J+1` it reaches depth `r` whenever `c > r + (u−2)(ku+r)²/(2r)`. For `k = 1` this is about
`n^{3/2}/2`, against `(2n−1)²` here; for `n = 3` and `n = 4` it gives `33/4` and `9`, which #298
proves sharp. That branch uses uniform coupling; combining it with ring coupling is not done.

Depth conditions on `c` for `n = 10` (smallest `c` admitting depth `r`):

| `r` | staircase/ring `C_r(n)` | this gate | #298 initial-phase branch |
|---|---|---|---|
| 5 | 10 | 25 | 45 |
| 6 | 16 | 16 | 33 |
| 7 | – | 32.1 | 25.3 |
| 8 | – | 81 | 20.25 |
| 9 | – | 361 | 41.7 |

So for `n = 10` the lower exponent `r−1` reaches `n−2 = 8` only for `c > 41.7`, and is `4` at
`c = 12`, while the general upper bounds have exponent `min{n−2, ≈c−3}`. This difference in the
exponent, for `c` between about `n/3` and `n^{3/2}`, is the largest remaining gap. For `n = 4`
#298 shows the truth is on the lower-bound side (exponent `1` for `7 < c < 9`); for general `n`
neither side is known.

The difference is the cost per level: `96·r·log(12/σ)` here (ring coupling, neighbour coupling
`a = σ·r/(3(r−1))`) against about `200·(r−1)·log((r−1)/(1−s))` there. Evaluated from the two Lean
budgets (logarithm of the budget):

| `n` | `c` | `L` | #298 branch | this theorem | depth |
|---|---|---|---|---|---|
| 6 | 144 | `10⁷` | 36.3 | 36.0 | 5 |
| 12 | 600 | `10⁹` | 122.8 | 128.3 | 11 |
| 50 | 2000 | `10¹²` | 789.1 | 840.8 | 47 |
| 200 | 20000 | `10¹²` | 3016.1 | 3305.5 | 197 |

For very small `n` #298's branch is slightly larger; from about `n = 12` on this theorem is
larger, by a factor that grows like `log r` per level.

## Construction

The counter rows have the ring Gram matrix with row sum `s = N·g`. The helper needs inner product
about `−g` with the counters, and the norm constraint `g² + r·g·(1+g)²/(N − r·g) ≤ 1` is exactly
`(2r+N)·g ≤ N`. The ring proof modules were generalized to arbitrary row sums for this
(`ring_helper`, `symmetric`, `combined`). The moderate-step branch needs `M·N²·g² ≥ 2(N+r)`; `M`
enters only the second term of `m_r`.

## Open

For fixed `n` and `c > (2n−1)²` both lower bounds have exponent `n−2` in `log(1/ε)`, as do the
rank-limited upper bounds (Wen–Wen–Teng, arXiv:2610.01459; Gong–Li, arXiv:2610.06675; PR #298).
The dependence on `c` and `n` is not matched. For `n < c ≤ (2n−1)²` the admissible depth here is
about `n·(√c−1)/(√c+1)`; see the table above for the better conditions and the open exponent gap.

## Non-vacuity

`n = 6`, `c = 144`, `r = 5`: `N = 1`, `g = 1/12`, `κ = 1/12`, `σ = 11/12`, `M = 2016`. The first
term is `⌊(L − 541)/1235⌋ − 1` and the second `⌊exp((L/54432 − 15.93)/5)/2⌋`; at `L = 10⁷` they
are `8098` and about `1.9·10¹⁴`, so the budget is `8098⁴`.

## Scope

- Lower bound for the stated setup and algorithm family only (one constant step, any value).
- The hard dataset depends on the public parameters, the step and the depth, not on a seed.
- Requires `n − r < √c`.
