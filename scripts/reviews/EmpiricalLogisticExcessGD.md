# Novelty review: `EmpiricalLogisticExcessGD`

[`OracleTemplate.EmpiricalLogisticExcessGD.result`](../../LongTails/Theorems/EmpiricalLogisticExcessGD.lean) proves the following. Start at zero and run constant-step GD with the stepsize from [`stepSize`](../../LongTails/Algorithms/EmpiricalLogisticExcessGD.lean). Each call returns the full gradient and the bit `F(w) ≤ ε`, and the iterate freezes once the bit is true. After the budget, the empirical logistic excess loss satisfies `F(w) − inf F ≤ ε`. The theorem covers every dataset of `n` rows in `ℝⁿ` with exact radius `R` and exact margin `γ` ([setup](../../LongTails/Setups/EmpiricalLogisticExcessGD.lean), [oracle/GD](../../LongTails/Setups/SeparableLogisticLossGD.lean)).

**Budget.** The parameters are:
- `n`: sample count.
- `R`: maximum row norm.
- `γ`: maximum unit-sphere margin.
- `ε ∈ (0, log 2)`: excess-loss tolerance.

For `γ > 0` the budget is

  `O(1 + (R/γ)² (log 2 − ε) · min{ max(n, ε^{-1/2}), log(2/ε)/ε })` full-gradient calls.

The theorem requires two conditions:
- `n ≥ 128(1 + ½log(1/ε))`;
- `(R/γ)² ≥ 2⁷⁶ (1 + ½log(1/ε))³`, so `R/γ ≳ 2.7·10¹¹`.

At `γ = 0` the budget is zero. It is valid only if `R = 0` or `ε ≥ (1 − 1/n)·log 2`, where both cases are trivial: the loss is constant, or `F(0) = log 2` and `inf F ≥ log 2/n`.

**Normalization.** Every prior result below assumes `‖x_i‖ ≤ 1`. Rescaling the rows by `1/R` turns their margin into `γ/R` and their `1/γ²` into `c = (R/γ)²`, with GD steps rescaled by `R²`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Musat–Boumal, [arXiv:2610.26748v1](https://arxiv.org/abs/2610.26748) (19 Oct 2026, preprint), Cor. 1.3 / Cor. 4.2, at `K = 2` | `O(c·max(n, ε^{-1/2}))` → `O(cΔ·min(max(n, ε^{-1/2}), log(2/ε)/ε))` | None for `n ≤ log(2/ε)/ε`: same order. For larger `n`, row 2 already gives the result's order. | None. The prior result covers every `γ > 0` and any dimension. | None. Both give a last-iterate guarantee for a constant step tuned using `γ` and `R`. | This result restricts `R/γ ≥ 2³⁸L^{3/2}` and `n ≥ 128L`. Its oracle must also supply the loss-threshold bit, which Musat–Boumal's plain GD does not need. |
| Wu–Bartlett–Telgarsky–Yu, [COLT 2024](https://proceedings.mlr.press/v247/wu24b.html), Thm. 1 (EoS average bound), combined with the freeze rule | Average loss over `t` steps is `≤ (1 + ln²(ηt/c) + η²/4)·c/(ηt)`. With `η ≍ log(2/ε)`, this gives `O(c log(2/ε)/ε)`. → `O(cΔ·log(2/ε)/ε)` when `n > log(2/ε)/ε`. | None: same order. | None | The prior bound controls the best iterate. The bit freezes GD at the first good iterate, so the stopped output inherits it. | Same restrictions as row 1. Without the bit, the classical last-iterate bound costs `O(c log²(2/ε)/ε)`. Cor. 2 of the same paper gives `O(c·max(n, ε^{-1/2}log(1/ε)))`, one log weaker than row 1. |
| Elementary descent from `w = 0` (step `1/(8R²)`, `‖∇F(0)‖ ≥ γ/2`) | Rows 1–2 give `O(c)` → `O(1 + cΔ)` for `Δ = log 2 − ε ≤ 1/32` | A factor of `1/Δ`, but only in the trivial window `ε > log 2 − 1/32` | None | None | Routine one-phase descent argument |

**Reductions.** For `γ > 0`, scaling a separator gives `inf F = 0`, so excess loss is just loss and the positive-margin branch is the PR #298 absolute-loss bound. The note itself calls those exponents "inherited". That bound in turn follows by composing three ingredients:
- Musat–Boumal's large-step corollary;
- Wu et al.'s Theorem 1 applied with the stopping bit, which converts their best-iterate bound into a guarantee for the stopped output (I derived this step; it is not stated by Wu et al.);
- a one-phase descent bound near `ε = log 2`.

No new mechanism is needed for the upper bound. The repository's substantive zero-margin content is the impossibility of a uniform budget. That content is in the separate [lower-bound theorem](../../LongTails/Theorems/EmpiricalLogisticExcessGDLowerBound.lean), not in this result.

**Search coverage (7 Dec 2026).** I searched arXiv and the COLT/ICML/JMLR literature on large-step and adaptive logistic GD: Wu et al. 2024, Zhang–Wu–Lin–Bartlett ([arXiv:2504.04105](https://arxiv.org/abs/2504.04105)), Musat–Boumal 2026, and Wu–Marion–Bartlett 2025.
- Musat–Boumal: Cor. 1.3 was read verbatim. The formal Cor. 4.2 constants (`T ≥ c·max{16n, 64log(4e)}`, `f ≤ 512c²/T²`) come only from an HTML summary.
- Wu et al.: Thm. 1 and Cor. 2 were read verbatim.
- Repository history: this theorem entered in commit `940b37c6` (7 Dec 2026). The same positive-margin budget appeared on the unmerged branch `agent/logistic-uniform-081825`, at commits `21e659db` (6 Dec 2026) and `5328e0b6` (7 Dec 2026). No public theorem on `main` competes with it.

The companion note correctly calls the positive-margin rates inherited. However, its framing that "the new conclusion concerns zero margin" applies to the lower-bound theorem: the upper theorem's zero-margin branch is the trivial `budget = 0` case.

## Conclusion

**No: this upper bound gives neither a better complexity nor any new nontrivial instances; it re-states known positive-margin rates as an excess-loss bound.**

For `γ > 0`, the excess loss equals the loss. The proved budget matches what prior constant-step GD results already give, up to universal constants:

| Regime | Prior (Musat–Boumal 2026; Wu et al. 2024 + freeze) | This result |
|---|---|---|
| `n ≤ log(2/ε)/ε` | `O(c·max(n, ε^{-1/2}))` | same order |
| `n > log(2/ε)/ε` | `O(c·log(2/ε)/ε)` | same order |

Here `c = (R/γ)²`. The prior bounds hold for every margin and dimension. This theorem additionally requires `R/γ ≳ 10¹¹` and `n ≳ log(1/ε)`. Its only gain is a `1/Δ` factor when `ε` lies within `1/32` of `log 2`, which elementary descent gives.

At `γ = 0`, the theorem covers only cases where zero calls trivially suffice. The genuinely new zero-margin statement, that no finite uniform budget exists below `(1 − 1/n) log 2`, belongs to the companion lower-bound theorem and should be assessed there.

What can be claimed is a formal Lean packaging of known positive-margin upper bounds under the excess-loss criterion, in a sharply restricted regime. That packaging serves as the upper half of a tight characterization whose novelty rests on the lower bound. One caveat on evidence: the Musat–Boumal formal corollary was checked through its verbatim informal statement, and its formal constants only through a summary.

**Verdict: ALREADY KNOWN OR STANDARD COROLLARY**
**Confidence: medium**
