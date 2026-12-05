# Constant-step GD on separable logistic regression: paired counters, `c^P·log^(2P−1)(1/ε)`

Lean files:
[theorem](SeparableLogisticLossGDPairedRingLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[nested schedule](../Proofs/SeparableLogisticPairedPath.lean) (`nest`, `gain`, `nest_above`,
`nest_length_le`),
[Gram matrix and parameters](../Proofs/SeparableLogisticPairedRing.lean) (`pairG`,
`pairG_coupled`, `tl`, `pairs`, `pairsCount`, `pairs_at`); the dynamics are those of
[SeparableLogisticLossGDRingLowerBound](SeparableLogisticLossGDRingLowerBound.md), whose witness
lemmas (`horizon`, `combined_list`) now take an arbitrary firing list.

This is a lower bound only. It is the first bound in this pull request in which a power of `c`
and a power of `log(1/ε)` multiply for `n ≥ 5`.

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with exact radius `R`
and exact margin `γ`, one positive step chosen from the public parameters; success means logistic
loss at most `ε`. Write `c = (R/γ)²`, `Λ = log(1/(2nε))`.

## Result

Put `E = Λ/24 − log(2048c)`. For an integer `j ≥ 0` (`P = j+1` pairs, `r = 2j+2` counter rows) put
`M = ⌈(2r+2)c⌉`, `a = ⌊c·E/(24r²)⌋`, `d = ⌊E/(3r·log c)⌋`.

**Theorem (`result : NonConvergence spec budget`).** For every valid parameter choice, every
positive step and every budget

`b ≤ max{ a^(j+1)·d^j : 2j+2 < n, c ≥ 9r², 50·M·log(1024·M·(2^(2j+1)·a^(j+1)·d^j + 1)) ≤ Λ }`

there is a dataset with exactly the public radius and margin on which GD still has loss `> ε`
after `b` queries. The budget is `0` when no `j` is admissible.

The last gate holds once `Λ ≥ C_j·c·log c`, and then

`a^(j+1)·d^j = Θ_j(c^P·Λ^(2P−1)/log^(P−1) c)`,  `P = j+1 ≤ ⌊(n−1)/2⌋`.

Sample values (`Λ = 10⁵·c`): `n = 5, c = 200, j = 1`: `a = 434021`, `d = 13106`, budget
`≈ 2.5·10¹⁵`; `n = 7, c = 400, j = 2`: budget `≈ 1.1·10²⁶`.

## Idea

The `2P` counter rows form `P` nearly antipodal pairs: inner product `−(1−(4r−2)/c)` inside a
pair and `−1/c` across pairs, so every row sum is `3r/c` and the helper rows fit with the exact
margin. A firing sent back and forth inside a pair loses only a factor `(1−(4r−2)/c)²` per round,
so one pair supports `Θ(c·Λ)` rounds within the accuracy budget (the mechanism behind the
three-point `c·log(1/ε)` bound). Crossing between pairs costs `c⁻²` per round and supports
`Θ(Λ/log c)` rounds. The schedule nests the `2P−1` levels with alternating repeat counts
`(a, d, a, …, a)`; `nest_above` shows that the amplitude after the whole schedule is at least
`q^(P(2a+1))·b^((P−1)(2d+1))` times the initial one, which the choice of `a, d` keeps above the
resolution `e^(−Λ/24)`.

Inside this family the power `c^P` cannot be raised: with all off-diagonal Gram entries
non-positive and positive row sums, every row has at most one entry near `−1`, so the strong
links form a matching.

## Comparison with the other bounds for this setup

For fixed odd `n = 2P+1 ≥ 5`, large `c` and `Λ ≥ C·c·log c`:

| bound | order |
|---|---|
| thermal pair (three-point mechanism) | `c²·Λ` |
| ring / prefix families | `(Λ/O_n(1))^(n−2)`, no power of `c` |
| this theorem | `c^((n−1)/2)·Λ^(n−2)/log^((n−3)/2) c` |
| PR #298 upper bound | `c·log c·(c·Λ)^(n−2)` |

So the power of `Λ` now matches the upper bound together with about half of its power of `c`;
the remaining factor is `c^((n−1)/2)·polylog c`. At `n = 5` it is `c²·log²c`. For even `n` the
bound uses `n−2` counters and has `Λ^(n−3)`; `n = 4` gets only the known `c·Λ`. The regime
`Λ ≪ c·log c` is not covered.
