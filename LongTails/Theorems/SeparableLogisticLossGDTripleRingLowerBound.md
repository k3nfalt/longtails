# Constant-step GD on separable logistic regression: a triple and pairs, `c^j·log^(2j+2)(1/ε)`

Lean files:
[theorem](SeparableLogisticLossGDTripleRingLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[Gram matrix and parameters](../Proofs/SeparableLogisticTripleRing.lean) (`tripG`,
`tripG_coupled`, `triples`, `triplesCount`, `triples_at`); schedule and witness are those of
[SeparableLogisticLossGDPairedRingLowerBound](SeparableLogisticLossGDPairedRingLowerBound.md)
(`core` in `SeparableLogisticPairedRing.lean`).

This is a lower bound only. It is the odd-counter companion of the paired bound and is the
stronger of the two for even `n`.

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with exact radius `R`
and exact margin `γ`, one positive step chosen from the public parameters; success means logistic
loss at most `ε`. Write `c = (R/γ)²`, `Λ = log(1/(2nε))`.

## Result

Put `E = Λ/24 − log(2048c)`, `e = ⌊E/54⌋`. For an integer `j ≥ 0` (one triple and `j` pairs,
`r = 2j+3` counter rows) put `M = ⌈(2r+2)c⌉`, `a = ⌊c·E/(72r²)⌋`, `d = ⌊E/(9r·log c)⌋`.

**Theorem (`result : NonConvergence spec budget`).** For every valid parameter choice, every
positive step and every budget

`b ≤ max{ e²·a^j·d^j : 2j+3 < n, c ≥ 9r², 50·M·log(1024·M·(2^(2j+2)·e²·a^j·d^j + 1)) ≤ Λ }`

there is a dataset with exactly the public radius and margin on which GD still has loss `> ε`
after `b` queries. The budget is `0` when no `j` is admissible.

The last gate holds once `Λ ≥ C_j·c·log c`, and then

`e²·a^j·d^j = Θ_j(c^j·Λ^(2j+2)/log^j c)`,  `2j+4 ≤ n`.

Sample values (`Λ = 10⁵·c`): `n = 6, c = 300, j = 1`: `e = 23147`, `a = 208331`, `d = 4870`,
budget `≈ 5.4·10¹⁷`; `n = 4, c = 100, j = 0`: budget `e² ≈ 6·10⁷`.

## Idea

With non-positive off-diagonal Gram entries and equal row sums an odd number of counters cannot
be split into near-antipodal pairs; three rows with equal sums are forced to be a symmetric
triple. So the counters are one triple with mutual inner products `≈ −1/2` and `j` nearly
antipodal pairs (`−(1−(4r−2)/c)` inside a pair), with `−1/c` between different blocks; every row
sum is `3r/c`. The nested schedule has two levels inside the triple (`Θ(Λ)` rounds each, a
constant loss per round), `j` pair levels (`Θ(cΛ)` rounds) and `j` crossing levels
(`Θ(Λ/log c)` rounds).

## Comparison

For even `n = 2j+4`, large `c` and `Λ ≥ C·c·log c`:

| bound | order |
|---|---|
| paired theorem (uses `n−2` counters) | `c^((n−2)/2)·Λ^(n−3)/polylog c` |
| ring / prefix families | `(Λ/O_n(1))^(n−2)`, no power of `c` |
| this theorem | `c^((n−4)/2)·Λ^(n−2)/polylog c` |
| PR #298 upper bound | `c·log c·(c·Λ)^(n−2)` |

In this regime (`Λ ≫ c`) the new bound is the largest lower bound for even `n ≥ 6`; the power of
`Λ` matches the upper bound and the remaining factor is `c^(n/2+1)·polylog c`. At `n = 4` it is
`Λ²`, which the earlier families already give; `n = 4` stays open between `c²Λ + Λ²` and
`c³Λ²·log c`.
