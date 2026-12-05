# Constant-step GD on separable logistic regression: binomial call counts at arbitrary rank

Lean files:
[theorem](SeparableLogisticLossGDBinomialRank.lean),
[setup](../Setups/SeparableLogisticLossGD.lean),
step sizes ([threshold band](../Algorithms/SeparableLogisticBinomialGroupRate.lean),
[above the band](../Algorithms/SeparableLogisticLevelRate.lean)),
counting lemmas ([windows](../Proofs/SeparableLogisticBinomialCounting.lean),
[selection](../Proofs/SeparableLogisticBinomialSelection.lean),
[pulses](../Proofs/SeparableLogisticLevelPulse.lean),
[closed form](../Proofs/SeparableLogisticLevelPrice.lean)).

This result is built on PR #298 (`SeparableLogisticLossGD.lean` and its proof modules, at commit
`195b900b`). It changes the counting steps of that proof and reuses everything else.

## Setup

Unchanged: `n` samples with `‖x_i‖ ≤ R` and margin `γ`, logistic loss
`(1/n) Σ log(1+exp(-⟨w,x_i⟩))`, gradient descent from zero with one constant step `η > 0` chosen
from the public parameters `(n, ε, γ, R)`; the last iterate must have loss at most `ε`. Write
`c = (R/γ)²`, `r = ⌊c⌋ − 3`, `k = r + 2`, `C_k(n) = k + n²/((n−k)²−k)`, `Y = log(4(c+1)/ε)`,
`w = log(4(c+1))`, and `C(a,b)` for a binomial coefficient.

## Result

Regime: `6 < c` and `nε < log 2`, with any `n`. A constant step, given explicitly in the algorithm files,
reaches loss `ε` within `N` gradient calls, where `N` is as follows.

- Threshold band `2^30·k⁴ ≤ n` and `c ≤ C_k(n) + 1/(128n)`, with
  `X = Y/log(4/max{ε, c−C_k(n)})`:

  ```
  ⌈ 8(c+1)n + 8(1+w)·( C(⌊3Y⌋+r+1, r) + C(⌊15X⌋+r+2, r+1) ) ⌉
  ```

- Otherwise, with `s = r−1` if `c ≤ k+1+1/256` and `s = r` otherwise, and
  `X = Y/log(4/max{ε, c−(s+4)})`:

  ```
  ⌈ 8(c+1)n + 8(1+w)·( (1+3Y)·C(⌊2Y⌋+⌊11X⌋+s+3, s) + ((11X+5)(11X+1)+2+3Y)·C(⌊11X⌋+s+1, s) ) ⌉
  ```

The public budget is `min(N, B)` inside the regime and `B` outside it, where `B` is the budget of
PR #298: the algorithm uses the new step when `N < B` and PR #298's step otherwise. So the
statement is a `Convergence` result for the whole setup that is never worse than PR #298 and is
new only inside the regime. For `n < 2^30·k⁴` the comparison is with PR #298's general bound,
whose high-precision term is a binomial sum of rank `k−1` in `log(1/ε)`. For
`k+1 < c ≤ k+1+1/256` the bound here has rank `k−2` in `log(1/ε)` plus the `X`-refined rank
`k−1` term; for larger `c` it is `Y` times a rank `k−2` binomial, the same order in `log(1/ε)`
as the general bound. For `2k+2 ≤ n < 2^30·k⁴` the staircase lower bound on this branch applies
at every depth `ρ` with `C_ρ(n) < c` and has exponent `ρ−1`. When `C_k(n) < c` the exponents
agree; when `C_k(n) ≥ c > k+1+1/256`, which happens only for `n` of order `k`, the best depth is
below `k` and a polynomial gap in `log(1/ε)` remains.

## What was known and what is new

In this regime PR #298 proves the upper bound `⌈16cn + (2^25·L)^(k−2) + (2^25·X₀)^(k−1)⌉` and the
lower bound `⌊cn/2^44 + (L/v)^(k−2) + (X₀/v)^(k−1)⌋`, where `L = log(2/ε)`,
`X₀ = L/log(4/max{ε, c−C_k(n)})` and `v = 2^18·k·(1+log 4k)` (`SeparableLogisticGroupRange`).
The exponents match but the bases differ by `2^43·k·(1+log 4k)` per level; PR #298 lists this
growing-rank gap as open.

The bounds above put the `1/k` per level into the upper bound. Using
`C(m+j, j) ≤ (e(1+m/j))^j`, `Y ≤ 2L`, and the comparisons between the three `X`'s that PR #298
proves (`SeparableLogisticGroupLogs.shifts`), the new upper bounds are, for `L ≥ k`, at most a
factor `poly(k)·log c·(A(1+log 4k))^(k−1)` above the PR #298 lower bound, with `A` a universal
constant. Before, the factor was `(A·k·(1+log 4k))^(k−1)`. This last comparison is a hand
calculation from the Lean budgets; it is not itself formalized.

## A regime with no `log k` loss

In the threshold band with `C_k(n) < c` and `ε ≤ 1/(6n²)`, put `q = c − C_k(n)`,
`L' = log(1/(2nε))` and `x = L'/log(4/q)`. The staircase lower bound on this branch
([theorem](SeparableLogisticLossGDStaircaseLowerBound.lean), taken at depth `k`; PR #298 has an
equivalent term in `SeparableLogisticRepeatedBudget.term`) is
`(⌊L'/(400·k·log(2^22·k·c/q))⌋ − 1)^(k−1)`. In the band `2^22·k·c ≤ n ≤ 1/(128q)`, so
`log(2^22·k·c/q) ≤ 2·log(4/q)` and the lower bound is at least `(x/(800k) − 2)^(k−1)`. The second
binomial of the upper bound is at most `(e(2 + 45x/(k−1)))^(k−1)`, because `Y ≤ 3L'` when
`ε ≤ 1/(6n²)`. So for `x ≥ 3200k`

```
(x/(1600k))^(k−1)  ≤  calls needed,     X-term of the upper bound  ≤  (A·x/k)^(k−1)
```

with a universal constant `A`: the `X`-term is matched up to `A^(k−1)`, with no `log k` and no
`poly(k)` factor. Whenever that term dominates the first binomial `C(⌊3Y⌋+r+1, r)` (very small
`ε` relative to `q`), the whole bound is `Θ(cn) + (Θ(x/k))^(k−1)` up to the `log c` prefactor.
This comparison is a hand calculation from the two Lean budgets, not a formalized statement. The
`log k` per level remains for the first binomial (the rank-`k−2` term), where the lower bound
uses couplings of size `1/k` and the upper bound uses scale ratio `3/2`.

## Mechanism

PR #298 bounds the number of windows of the trajectory by recursions of the form
`N_{j+1} ≤ H·N_j`, with `H` the number of scales, which gives `H^r`. In all three places the
sub-problem at depth `j+1` only needs the scales still available to it, which gives a Pascal
recursion and a binomial coefficient.

1. `SeparableLogisticBinomialCounting.binomial_count` (band). Cut a window at the last minimal
   suffix in which every row of the active group is touched. By the contraction lemma of PR #298
   the mass before the suffix is smaller by a fixed factor, so the prefix has one scale fewer;
   the suffix minus its first window misses a row, so it has one row fewer. Hence
   `W(r, K) ≤ 2·C(K+r, r) − 1` instead of `2(K+1)^r`.
2. `SeparableLogisticBinomialSelection.select` (band). Variable-length sub-blocks in the
   nested-stretch selection give width `≤ 2·C(K+r+1, r+1)` instead of `(K+1)^r(K+2)`.
3. `SeparableLogisticLevelPulse.count` (above the band). PR #298 charges every "pulse" of a
   window the full cost of a lower-rank window. Here a window whose mass is below
   `m·(1/(16d))^(ℓ+1)` pays, for its `j`-th pulse level, only the cost of a lower-rank window at
   level `j`, so `G_{s+1}(ℓ) ≤ (spread cost) + Σ_{j≤ℓ} (1 + G_s(j))`.
   `SeparableLogisticLevelPrice.bound` solves this recursion in closed form with the hockey-stick
   identity.

The other new modules are the PR #298 modules `GroupWindows.count`, `GroupSpan`, `GroupHitting`,
`GroupFormula`, `GroupRate`, `GrowingWindow`, `GrowingHitting`, `GrowingFormula`,
`GrowingRate` with the window lengths replaced.

## Limitations

- The comparison with the lower bound requires `n ≥ 2^30·k⁴` and `c > 6`, as in PR #298; for
  smaller `n` only the upper bound is improved.
- A factor `1+log 4k` per level remains between upper and lower bounds, together with a `log c`
  and a `poly(k)` prefactor. Which side is loose is open.

## The remaining `log k` per level (analysis, not formalized)

On the family `c = C_k(n)`, `n = 2^30·k⁴`, `ε = e^{-k³}` the first binomial dominates and the
ratio of the Lean budgets is `(A·log k)^(k−2)` (upper about `(3e·k²)^(k−2)`, staircase lower
bound at depth `k−1` about `(k²/(400·log(2^22·k²)))^(k−2)`).

Where the two sides lose:

- Upper side. Inside a window with no dominant step the count is the plain chain count of
  PR #298 (`SeparableLogisticChainCount.depth`), which uses `‖v_j‖² ≤ 1` for each normalized
  displacement `v_j = (w_u − w_s)/M_j`; only the first element of such a window is charged for
  its capped steps (`SeparableLogisticChargedChain.extend`). In a window where all scores are nonnegative at the start
  and touched rows have score at most `τ`, one has
  `‖w_u − w_s‖² ≤ Σ_t ‖Δ_t‖² + 2τ·M ≤ Σ_t m_t² + 2τ·M`, where `m_t` is the weight of step `t`
  (expand the square step by step and use `⟨w_t − w_s, x_l⟩ ≤ τ` for touched rows). So
  `‖v_j‖²` is at most the participation ratio `Σ m_t²/(Σ m_t)²`, which is close to `1` only when
  one step carries almost all the weight of the chain element. A chain of length `q` therefore
  satisfies `Σ_j (1 − ‖v_j‖²) ≤ q(c−q)/c` up to thermal terms. Branching at two scales a factor
  `W` apart inside one window costs about `2/W` of this budget for the larger element.
  Turning this accumulated budget into a count is not done: splitting a window at a dominant
  step leaves two small windows (before the step, and between the step and the crossing), and
  the second one is not anchored at the chain's start, so a naive recursion doubles per scale.
- Lower side. The staircase uses equal couplings `a` between all active rows; positive
  semidefiniteness alone gives `a ≤ 1/(r−1)`, so its scale ratio per fire is at least `r−1`.
  A linear-programming search over Gram matrices with the same margin (3 to 5 rows, nested
  schedule with two repeats) found chain-like designs with all couplings nonpositive and about
  25% less log range than the uniform design, and no design with positive couplings.

Both point to the same trade-off: keeping `k−s` levels allows scale ratio about `2k/s`, which
suggests a count of the form `max_s (A·L/(k·log(2k/s)))^(k−s)`. If that is right, the `log k`
per level is necessary when `L/k` is super-polynomial in `k` and can be reduced to about
`log log k` on the family above (`s ≈ k/log k`), with both the present upper bound and the
present lower bound loose there. Neither direction is proved.
- Constants are large.
- The theorem imports PR #298's theorem and proof modules.

## Verification

`lake build LongTails.Theorems.SeparableLogisticLossGDBinomialRank` passes; `#print axioms` shows
`propext`, `Classical.choice`, `Quot.sound`. No `sorry`.
