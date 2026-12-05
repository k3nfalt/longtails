# Constant-step GD on separable logistic regression: pairs and a single row, `c^(n/2−1)·log^(n−2)(1/ε)` for even `n`

Lean files:
[theorem](SeparableLogisticLossGDMixedRingLowerBound.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
[Gram matrix, parameters and count](../Proofs/SeparableLogisticMixedRing.lean) (`mixG`,
`mix_linked`, `mix_numbers`, `mixed`, `mixedCount`, `mixed_at`),
[helper row for unequal row sums](../Proofs/SeparableLogisticRingHelper.lean) (`weighted_helper`),
[large-step and moderate-step parts](../Proofs/SeparableLogisticRingBudget.lean) (`hot_list`,
`combined_mod`); the schedule is that of
[SeparableLogisticLossGDPairedRingLowerBound](SeparableLogisticLossGDPairedRingLowerBound.md).

This is a lower bound only.

## Setup

Unchanged: constant-step gradient descent from zero on `n` separable samples with exact radius `R`
and exact margin `γ`, one positive step chosen from the public parameters; success means logistic
loss at most `ε`. Write `c = (R/γ)²`, `Λ = log(1/(2nε))`.

## Result

Put `E = Λ/24 − log(256c²)`. For `n = 2k+4` (so `J = k+1` pairs, one single row and one helper)
put `M = ⌈(4J+4)c⌉`, `a = ⌊c·E/(312J²)⌋`, `d = ⌊E/(6J·log c)⌋`.

**Theorem (`result : NonConvergence spec budget`).** For every valid parameter choice, every
positive step and every budget

`b ≤ a^J·d^J`  when  `n = 2k+4`, `c ≥ 4000(J+1)²`, `50·M·log(1024·M·(2^(2k+2)·a^J·d^J + 1)) ≤ Λ`

there is a dataset with exactly the public radius and margin on which GD still has loss `> ε`
after `b` queries. The budget is `0` when the gates fail (in particular for odd `n`).

The last gate holds once `Λ ≥ C_n·c·log c`, and then

`a^J·d^J = Θ_n(c^(n/2−1)·Λ^(n−2)/log^(n/2−1) c)`.

Sample values: `n = 4, c = 16000, Λ = 10⁹`: `a ≈ 2.1·10⁹`, `d = 717375`, budget `≈ 1.5·10¹⁵`
(triple theorem: `≈ 6·10¹¹`); `n = 6, c = 36000, Λ = 10¹⁰`: budget `≈ 1.6·10³³` (triple theorem:
`≈ 4·10²⁹`).

## Idea

The earlier constructions use counter rows with equal row sums of the Gram matrix and one
uniform helper. Then an even number of rows `n` leaves an odd number `n−1` of counters, which
forces a symmetric triple and loses one power of `c`. Here the row sums are unequal: `J` nearly
antipodal pairs (inner product `−(1−Θ(J)/c)`) with row sum `≈ (3J+1)/c`, and one single row with
inner product `−(7J+7)/c` to every pair row and row sum `≈ 1`. The helper is no longer the
uniform combination; its dual weights are `5/4` on pair rows and `≈ 1` on the single row, and
`weighted_helper` shows that it has norm at most one, the exact margin and a positive starting
score. The firing lemmas only need a lower bound on the row sums (`Linked`), so the nested
schedule of the paired theorem applies: `J` pair levels with `Θ(cΛ/J²)` rounds and `J` crossing
levels with `Θ(Λ/(J log c))` rounds. Moderate steps are handled by the symmetric construction of
the triple theorem on the same number of rows.

## Comparison

For even `n`, `c ≥ 1000n²` and `Λ ≥ C_n·c·log c`:

| bound | order |
|---|---|
| triple theorem | `c^((n−4)/2)·Λ^(n−2)/polylog c` |
| this theorem | `c^((n−2)/2)·Λ^(n−2)/polylog c` |
| PR #298 upper bound | `c·log c·(c·Λ)^(n−2)` |

At `n = 4` this is `c·Λ²/log c` against `c³·Λ²·log c`. The power of `Λ` matches the upper bound;
the remaining factor is `c^(n/2)·polylog c`. In the nested schedule every second level is a
crossing between blocks with only `Θ(Λ/log c)` rounds, while the upper bound allows `Θ(cΛ)` at
each of the `n−2` levels; which of the two is loose is open.
