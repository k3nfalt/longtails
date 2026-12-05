# Constant-step GD on separable logistic regression: paired counters, `c²·log³(1/ε)/log c`

Lean files:
[theorem](SeparableLogisticLossGDPairedRingLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[nested schedule](../Proofs/SeparableLogisticPairedPath.lean) (`nest`, `gain`, `nest_above`),
[Gram matrix and parameters](../Proofs/SeparableLogisticPairedRing.lean) (`pair4`, `paired`,
`pairedCount`, `paired_at`); the dynamics are those of
[SeparableLogisticLossGDRingLowerBound](SeparableLogisticLossGDRingLowerBound.md), whose witness
lemmas (`horizon`, `combined_list`) now take an arbitrary firing list.

This is a lower bound only. It is the first bound in this pull request whose power of `c` and
power of `log(1/ε)` multiply for `n ≥ 5`.

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with exact radius `R`
and exact margin `γ`, one positive step chosen from the public parameters; success means logistic
loss at most `ε`. Write `c = (R/γ)²`, `Λ = log(1/(2nε))`.

## Result

Put `E = Λ/24 − log(2048c)`, `M = ⌈10c⌉`, `a = ⌊c·E/336⌋`, `d = ⌊E/(6·log c)⌋`.

**Theorem (`result : NonConvergence spec budget`).** If `n ≥ 5`, `c ≥ 100` and
`50·M·log(1024·M·(4a²d+1)) ≤ Λ`, then for every positive step and every budget `b ≤ a²·d` there is
a dataset with exactly the public radius and margin on which GD still has loss `> ε` after `b`
queries. Otherwise the budget is `0`.

The last gate holds once `Λ ≥ C·c·log c` for a universal `C`, and then

`a²·d = Θ(c²·Λ³/log c)`.

## Idea

Four counter rows form two nearly antipodal pairs: inner product `−(1−14/c)` inside a pair and
`−1/c` across pairs, so every row sum is `12/c` and the helper rows fit with the exact margin.
A firing sent back and forth inside a pair loses only a factor `(1−14/c)²` per round, so one
pair supports `Θ(c·Λ)` rounds within the accuracy budget (this is the mechanism behind the
three-point `c·log(1/ε)` bound). Crossing between the pairs costs a factor `1/c²` per round and
supports `Θ(Λ/log c)` rounds. The schedule nests the three levels with different repeat counts
`(a, d, a)`; `nest_above` shows that the amplitude after the whole schedule is at least
`q^(2(2a+1))·b^(2d+1)` times the initial one, which the choice of `a, d` keeps above the
resolution `e^(−Λ/24)`.

## Comparison with the other bounds for this setup

For fixed `n ≥ 5`, large `c` and `Λ ≥ C·c·log c`:

| bound | order |
|---|---|
| thermal pair (three-point mechanism) | `c²·Λ` |
| ring / prefix families, depth `r` | `(Λ/O_r(1))^(r−1)`, no power of `c` |
| this theorem | `c²·Λ³/log c` |
| PR #298 upper bound | `c·log c·(c·Λ)^(n−2)` |

So at `n = 5` the gap in this regime shrinks from `c⁴·Λ³·log c` against `c²·Λ + Λ³` to a factor
`c²·log²c`. The bound uses four counters only; for larger `n` it does not yet combine with the
deeper `Λ^(n−2)` families, and the regime `Λ ≪ c·log c` is not covered.
