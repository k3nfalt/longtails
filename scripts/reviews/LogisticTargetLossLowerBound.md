# Novelty review: `LogisticTargetLossLowerBound`

The [theorem](../../LongTails/Theorems/LogisticTargetLossLowerBound.lean) proves the following for every valid `(n, R, γ, ε)`, every constant step `η > 0` and every call count `b ≤ D`: some separable dataset in `ℝⁿ` with exact radius `R` and exact margin `γ` exists on which zero-initialized full-batch GD, frozen at its first iterate whose loss bit is set ([setup](../../LongTails/Setups/SeparableLogisticLossGD.lean), `gd`), still has empirical logistic loss `> ε` after `b` calls. The dataset may depend on `η` and `b`. The theorem is therefore a minimax lower bound on the first time constant-step GD reaches loss `ε`. Its validity conditions are `n ≥ 5`, `κ ≥ 64` and `0 < ε < ln 2`.

**Proved budget.** The parameters are `n` (sample count, which is also the dimension), `κ = (R/γ)²`, the target loss `ε`, `H = ε^{-1/2}` and `ℓ = ln ε^{-1/2}`. Up to the stated universal constants, the budget `D` is:

- `κ(ln2−ε)·min(n, ε⁻¹ln(2/ε))/2⁴²` if `n ≥ ε^{-1/2}`;
- `κε^{-1/2}/e^{10³⁴}` if `κ ≥ ε^{-1/2} > n`;
- `κε^{-1/2}/(2^{18000}e^{3·2⁴²})` if `ℓ³ ≤ κ < ε^{-1/2}` and `n, κ ≥ 2⁹¹ℓ`;
- `ε^{-1/4}/2^{18000}` if `2⁹¹ℓ ≤ κ < min(ℓ³, ε^{-1/2})` and `n ≥ 2⁹¹ℓ`;
- `exp(min(κ,n)/2⁹⁴)/2^{18000}` if `n, κ < ε^{-1/2}` and `min(κ,n) < 2⁹¹ℓ`.

All rows except the first are zero unless the parameters are astronomically large: for example, `κ/√ε > e^{10³⁴}`, or `min(κ,n) ≳ 2¹⁰⁷`. The paired [`LogisticTargetLoss.result`](../../LongTails/Theorems/LogisticTargetLoss.lean) has the same order on the low-accuracy row and the three `κ/√ε` rows. On the exponential rows, the upper bound is `exp(O((κ or n)·log(nκ log(1/ε))))`. On the `ε^{-1/4}` row, it is `exp(2κ+10)`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Wu–Bartlett–Telgarsky–Yu, [COLT 2024](https://arxiv.org/abs/2402.15926), Thm 3 (prior). Applies only to steps with monotone loss. | `Ω(c₀(γ)/ε)` on one fixed 2-D dataset, only when `L(w_t)` is nonincreasing → the table above for all `η > 0` | Not comparable: their bound excludes the large-step regime where Cor 2 gives `Õ(κ/√ε)`; this theorem covers that regime. | Monotone-step regime → every constant step, including the edge-of-stability regime | None | Hard data depend on `η` and `b` and live in `ℝⁿ`; the constants are astronomical |
| Crawshaw–Liu, [COLT 2026](https://arxiv.org/abs/2602.12471), Thm 3.10 (prior). Applies only to `d = 2` and large `η`. | `Ω(n√κ + κ)` steps to reach loss `O(1/η)`, for `η ≥ Ω̃(n+κ)` → `Ω(κ·min(n, ε⁻¹ln(2/ε)))` for every `η` when `n ≥ ε^{-1/2}` | Larger by a factor of about `√κ` when `ε^{-1/2} ≤ n ≤ ε⁻¹ln(2/ε)` | Large-`η` transition time → first hit of loss `ε`, minimized over all `η` | None | Needs dimension ≥ 3: in `d = 2`, their Thm 2.1 gives an `ε`-free upper bound `O(n√κ + κ log κ)` |
| Wen–Wen–Teng, [arXiv 2610.01459](https://arxiv.org/abs/2610.01459) (Oct 2026, prior). Applies to fixed `n` and `γ ≤ γ_n`, as `η → ∞`. | `sup_D τ_η = Θ((log η)^{min(n−2,d−2)})` → `exp(min(κ,n)/2⁹⁴)` for all `η`, uniformly in `n` and `κ` | Not comparable: their bound grows with `η` at fixed `(n, γ)`; this bound is uniform over `η` with explicit dependence on `n` and `κ` | Large-`η` asymptotics → every positive step, with explicit `κ`- and `n`-dependence | None | The exponent constant `2⁻⁹⁴` is loose; the paired upper bound is not matched up to constant factors |
| Musat–Boumal, [arXiv 2610.26748](https://arxiv.org/abs/2610.26748) (Oct 2026, prior), Thm 5.2 / App. E. Applies to `d = 3` and large `η`. | Transition time unbounded as `η → ∞` (qualitative) → quantitative first-hit bounds for every `η` | Not comparable (their result is qualitative) | Qualitative → quantitative | None | Summary-level reading only; not verified verbatim |

**Reduction check.** Taking the minimum over `η` of the per-step results above does not yield `D`, because each of them either fixes a step regime or uses a single dataset. The `κ/√ε` rows are the main new content. They show that the `Õ(κ/√ε)` large-step rate of Wu et al. (Cor 2) and the `O(κ·max(n, ε^{-1/2}))` upper bound of Musat–Boumal (proof of Cor 4.2) are worst-case optimal among constant steps. The `κ ≥ ε^{-1/2}` row for `κ > ε^{-3/2}` is proved by a Brouwer/Sperner shooting argument ([`LogisticTargetLarge`](../../LongTails/Proofs/LogisticTargetLarge.lean)), which does not appear in the papers I checked. This is method-specific. Zhang–Wu–Lin–Bartlett ([arXiv 2504.04105](https://arxiv.org/abs/2504.04105), Thm 2.1) reach loss `ε` in `O(κ)` steps using loss-adaptive steps, with a stronger oracle that reports loss values. The theorem is therefore not a lower bound for the problem class.

**Search coverage.** I searched on 2026-12-09 across arXiv, COLT/PMLR, JMLR and AAAI (Tyurin 2025, whose `n`-dependent lower bound concerns only `η → ∞`). Crawshaw–Liu Thm 3.10, Musat–Boumal Thm 5.2 and Gong–Li ([arXiv 2610.06675](https://arxiv.org/abs/2610.06675), which proves an upper bound only) were read partly through summaries. Git history dates the result to 2026-12-09 (`841889ba`), after all the papers listed above. The companion note's citations match these sources.

**Conclusion**

**Yes: this is a new lower bound for constant-step GD that holds for every step size, though it is not an advance in problem-class complexity.** Before this, the lower bounds for this method held only for monotone steps, for large steps in `d = 2`, or asymptotically as `η → ∞`. None bounded the best constant step for reaching loss `ε`.

The strongest baselines are Wu et al.'s large-step upper bound and Musat–Boumal's upper bound `O(κ·max(n, ε^{-1/2}))`. The new lower bound matches them in these regimes:

| Regime | Proved lower bound, every `η` | Matching upper bound |
|---|---|---|
| `n ≥ ε^{-1/2}` | `κ·min(n, ε⁻¹ln(2/ε))` | paired theorem, same order |
| `κ ≥ ε^{-1/2}`, or `n, κ ≥ 2⁹¹ℓ` with `ℓ³ ≤ κ` | `κ/√ε` | `2145κ/√ε` |

Against Crawshaw–Liu's `Ω(n√κ + κ)`, this is a `√κ`-factor gain when `ε^{-1/2} ≤ n ≤ ε⁻¹ln(2/ε)`. The exponential and `ε^{-1/4}` rows still leave gaps in their exponents.

There are two limitations. The `κ/√ε` rows are vacuous unless `κ/√ε > e^{10³⁴}`. And the bound concerns only constant-step GD: loss-adaptive GD reaches loss `ε` in `O(κ)` steps. Priority is supported by my search, but some theorem statements in the very recent papers were only partly verified.

The claimable contribution is this: the minimax first-hit time of constant-step GD on separable logistic regression is `Θ(κ·min(n, ε⁻¹log(1/ε)))` at low accuracy and `Θ(κ/√ε)` in the stated high-`κ` regimes, in dimension at least 3.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
