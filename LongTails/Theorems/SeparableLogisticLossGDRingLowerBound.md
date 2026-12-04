# Constant-step GD on separable logistic regression: a ring-coupled lower bound at growing rank

Lean files:
[theorem](SeparableLogisticLossGDRingLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[coupled firing dynamics](../Proofs/SeparableLogisticRingFiring.lean),
[schedule and reverse path](../Proofs/SeparableLogisticRingPath.lean),
[helper rows](../Proofs/SeparableLogisticRingHelper.lean),
[Gram realization and ring matrix](../Proofs/SeparableLogisticRingFrame.lean),
[hard instance](../Proofs/SeparableLogisticRingWitness.lean),
[parameters](../Proofs/SeparableLogisticRingBudget.lean).

This is a lower bound only. It strengthens `SeparableLogisticLossGDStaircaseLowerBound` when the
margin budget has room above the depth threshold, and it is aimed at the growing-rank gap of
PR #298.

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with exact radius `R`
and exact margin `γ`, one positive step chosen from the public parameters, exact gradient and the
bit "loss ≤ ε" per query; success means the output has logistic loss at most `ε`. Write
`c = (R/γ)²`, `L = log(1/(2nε))`.

## Result

For an integer `r ≥ 2` put `C_r = r + n²/((n−r)²−r)`, `N = n−r`,
`M_r = max{4, ⌈4c/N⌉, ⌈2nc/N²⌉}` and

`m_r = ⌊(L − 25·M_r·log(2^17·r·c/min{c−C_r, 1})) / (100·M_r·r·log(48c/(c−C_r)))⌋ − 1`.

**Theorem (`result : NonConvergence spec budget`).** For every valid parameter choice, every
positive step and every budget `b ≤ max{ m_r^(r−1) : r ≥ 2, N ≥ 2, 2r ≤ N², C_r < c }` there is a dataset
with exactly the public radius and margin on which GD still has loss `> ε` after `b` queries.
The budget is `0` (an empty statement) when no depth is admissible or `m_r ≤ 0`.

The difference from the staircase bound is the per-level cost: `log(48c/(c−C_r))` instead of
`log(2^22·r·c/min{1, c−C_r})`. The slack `c−C_r` is no longer capped at `1`, and the factor `r`
inside the logarithm is gone; the price is the additive term `25·M_r·log(2^17·r·c/min{c−C_r,1})`
subtracted from `L` once, not once per level. When `c−C_r ≥ c/2` the per-level cost is the
constant `log 96`.

The gate `2r ≤ N²` replaces the earlier `r ≤ N`; for `r ≤ N` the third term of `M_r` is at most
the second, so nothing changes there. Depths with `N < r ≤ N²/2` are new. Depths with even fewer
helper rows are covered by
[SeparableLogisticLossGDDeepRingLowerBound](SeparableLogisticLossGDDeepRingLowerBound.md).

## Why the cost per level drops

The staircase instance uses `r` counter rows with a uniform Gram matrix: every pair has inner
product `−a`. Row sums must stay near `1`, so `a ≤ 1/(r−1)`, and passing a height from one counter
to the next loses a factor `a` each time, i.e. `log(r·c/q)` per level in the exponent.

Here the counter rows form a ring: the Gram matrix is `1` on the diagonal, `−a` between cyclic
neighbours and `−a/r` between all other pairs, with `a = (c−C_r)/(12c)`. The row sums are
`1 − σ` with `σ = 3a(1−1/r) ≤ (c−C_r)/(4c)`, which is what the margin slack pays for. The
amplification schedule only passes heights between consecutive rows, which are neighbours, so the
loss per pass is `a`, a constant when the slack is a constant fraction of `c`. The weak coupling
`a/r` between non-neighbours is used only to keep inactive rows above the firing threshold on the
reverse path, and it enters through a single additive `log(r/a)`.

## Where this leaves the growing-rank gap of PR #298

Family: `c = C_k(n)`, `n = 2^30·k⁴`, `ε = e^{−k³}`, `k → ∞`, so `L ≈ k³`.

- Staircase lower bound: slack at depth `r` is capped at `1`, so every level pays
  `log(2^22·r·c)`, about `2·log k`; the bound is `(L/(C·k·log k))^(k−2)`.
- This theorem at depth `r = k−s`: slack `≈ s`, per-level cost `log(48k/s)`. With
  `s ≈ k/log k` the cost is `log(48·log k)` and dropping `s` levels loses only
  `(L/k)^s = e^{O(k)}`. The bound is `(L/(C·k·log log k))^k·e^{−O(k)}`.
- Upper bound (`SeparableLogisticLossGDChargedRank`): `(A·L/k)^k` up to its own
  `log log` gain per level.

So `log k` per level is **not** necessary. The charged upper bound also gains about
`log log k` per level, and evaluating the two Lean budgets on the family the ratio per level is
flat: `e^9.39`, `e^9.41`, `e^9.21`, `e^9.22` at `k = 10³, 10⁴, 10⁵, 10⁶`. The bounds therefore
agree up to `A^k` with `A ≈ e^9.3` on this family, where before they differed by `(A·log k)^k`.
This is a numerical evaluation of the two formulas, not a formal statement. The `A^k` between
the constants (`400` here against about `11` in the upper bound) is still open.

Logarithm of the budget divided by `k−3`, on the family:

| `k` | upper bound | staircase LB | this LB |
|---|---|---|---|
| 100 | 10.76 | 0.29 | 1.27 |
| 300 | 12.76 | 1.96 | 3.36 |
| 1000 | 15.08 | 4.45 | 5.69 |
| 3000 | 17.24 | 6.58 | 7.84 |

## Generic margins

The same comparison away from the threshold, at `c = k + 1.5`, `n = 2^20·k`, with the upper
budget of `SeparableLogisticLossGDChargedRank` and this lower budget (both have exponent `k−1`
in `log(1/ε)` here). Logarithm of the ratio divided by `k−1`:

| `log(1/ε)` | `k = 30` | `k = 100` | `k = 300` |
|---|---|---|---|
| `k³` | (LB too small) | 9.07 | 9.08 |
| `k⁵` | 9.49 | 9.28 | 9.02 |
| `k⁸` | 9.75 | 9.19 | 9.09 |
| `k·e^√k` | (LB empty) | 9.14 | 9.20 |
| `k·e^(k^0.75)` | 9.49 | 9.19 | 9.00 |
| `k·e^k` | 9.75 | 9.34 | 9.09 |

The ratio per level stays between `e^9.0` and `e^9.8` while `log(1/ε)` ranges from polynomial to
exponential in `k`: the depth of the ring instance and the charging depth of the upper bound
adapt in the same way (per-level cost about `log log(L/k)` on both sides). In this range the
minimax call count is determined up to `A^k`; again this is an evaluation of the two proved
budgets, not a formal comparison theorem. At small accuracy (`L` below about `2·10⁴·k`) the lower
budget is empty because of its constants.

## Scope

- Lower bound for the stated setup and algorithm family only (one constant step, any value).
- The hard dataset depends on the public parameters, the step and the depth, not on a seed.
- Neither this bound nor the staircase bound dominates the other for all parameters: when
  `c−C_r ≤ 1` the staircase bound has no subtracted term.
- Non-vacuity: `c = 20`, `n = 2^30`, `r = 9`: `C_9 < 9.01`, `M_9 = 4`,
  per-level cost `400·9·log(48·20/10.99) ≈ 16092`, subtracted term `100·log(2^17·180) ≈ 1698`,
  so the budget is `(⌊(L−1698)/16092⌋−1)^8`, which is at least `2^8` once `L ≥ 49974`.
