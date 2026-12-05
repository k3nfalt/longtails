# Constant-step GD on separable logistic regression: a ring-coupled lower bound

Lean files:
[theorem](SeparableLogisticLossGDRingLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[coupled firing dynamics](../Proofs/SeparableLogisticRingFiring.lean),
[schedule and reverse path](../Proofs/SeparableLogisticRingPath.lean),
[helper rows](../Proofs/SeparableLogisticRingHelper.lean),
[Gram realization and ring matrix](../Proofs/SeparableLogisticRingFrame.lean),
[hard instance](../Proofs/SeparableLogisticRingWitness.lean),
[parameters](../Proofs/SeparableLogisticRingBudget.lean).

This is a lower bound only, aimed at the growing-rank gap of PR #298.

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with exact radius `R`
and exact margin `γ`, one positive step chosen from the public parameters, exact gradient and the
bit "loss ≤ ε" per query; success means the output has logistic loss at most `ε`. Write
`c = (R/γ)²`, `L = log(1/(2nε))`.

## Result

For an integer `r ≥ 2` put `N = n−r`, `C_r = r + n²/(N²−r)`,
`M_r = max{4, ⌈4c/N⌉, ⌈2nc/N²⌉}` and

`m_r = min{ ⌊(L − 24·log(2^17·r·c/min{c−C_r, 1})) / (96·r·log(48c/(c−C_r)))⌋ − 1,
           ⌊exp((L/(27·M_r) − log(4096·M_r))/r)/2⌋ }`.

**Theorem (`result : NonConvergence spec budget`).** For every valid parameter choice, every
positive step and every budget `b ≤ max{ m_r^(r−1) : r ≥ 2, N ≥ 2, 2r ≤ N², C_r < c }` there is a
dataset with exactly the public radius and margin on which GD still has loss `> ε` after `b`
queries. The budget is `0` (an empty statement) when no depth is admissible or `m_r ≤ 0`.

The first term of the minimum is the main one: the cost per level is `96·r·log(48c/(c−C_r))`.
The second term only requires `L ≳ 27·M_r·r·log m_r`; the factor `M_r` (which is `≈ c/N` when
`c > N`) does not multiply the cost per level.

## Relation to PR #298 (cross-check)

PR #298's lower theorem already contains, in the commit this pull request is based on, a branch
with a variable row sum of the counter rows and uniform coupling: for `k = n−r`,
`b = k(c−1)−2r`, `s = 2rk/(b+√(b²−4r²c))`, gate `2r√c ≤ b`, `s < 1`, coupling
`a = (1−s)/(r−1)`, it rules out about `(L/(200·(r−1)·log(1/a)))^(r−1)` calls. An earlier
version of this note compared only with the capped-slack staircase bound and so overstated the
improvement; the correct baseline is that branch.

What this theorem changes is the coupling. With uniform coupling every pair of counter rows has
inner product `−a` with `a ≤ 1/(r−1)`, so each level costs `log(1/a) ≥ log(r−1)`. Here the rows
are coupled along a ring: `−a` between cyclic neighbours with `a = (c−C_r)/(12c)`, and `−a/r`
between other pairs. The amplification schedule only passes heights between consecutive rows, so
the cost per level is `log(48c/(c−C_r))`, a constant when the slack is a constant fraction of `c`;
the weak coupling enters once, additively.

Per-level comparison, evaluated from the Lean budgets (logarithm of the budget divided by the
number of levels). Family `c = C_k(n)`, `n = 2^30·k⁴`, `ε = e^{−k³}`:

| `k` | upper bound (ChargedRank) | #298 variable-row-sum branch | this theorem |
|---|---|---|---|
| 100 | 10.76 | 1.84 | 2.63 |
| 300 | 12.76 | 3.82 | 4.75 |
| 1000 | 15.08 | 6.05 | 7.09 |
| 3000 | 17.24 | 8.11 | 9.24 |

Generic margins `c = k+1.5`, `n = 2^20·k`, `log(1/ε)` between `k³` and `k·e^k`, `k = 100, 300`:
the upper budget exceeds #298's branch by `e^8.5…e^8.7` per level and this theorem by
`e^7.6…e^7.9` per level.

So at these sizes the two lower bounds are close: this one is larger by a factor of about `2.2`
to `3` per level. Asymptotically the uniform-coupling cost `log(r−1)` per level is replaced by
`log log`-size cost (take depth `r = k − k/log k`), which is also what the charged upper bound
gains; the remaining gap on the family is `A^k` with `A ≈ e^8` (numerical evaluation, not a
formal statement). For small `n` (for example `n = 6`) #298's branch is slightly larger than the
bounds of this pull request; neither dominates.

## Scope

- Lower bound for the stated setup and algorithm family only (one constant step, any value).
- The hard dataset depends on the public parameters, the step and the depth, not on a seed.
- Depths with `2r > N²` are covered by
  [SeparableLogisticLossGDDeepRingLowerBound](SeparableLogisticLossGDDeepRingLowerBound.md).
- Non-vacuity: `c = 20`, `n = 2^30`, `r = 9`: `C_9 < 9.01`, `M_9 = 4`; the first term is
  `⌊(L − 24·log(2^17·180))/(864·log(960/10.99))⌋ − 1 ≈ ⌊(L − 408)/3862⌋ − 1`, and the second is
  `⌊exp((L/108 − 9.71)/9)/2⌋`. At `L = 11994` they are `2` and `38875`, so the budget is `2^8`.
