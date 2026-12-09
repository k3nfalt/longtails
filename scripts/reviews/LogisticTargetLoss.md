# Novelty assessment: `LogisticTargetLoss`

[`OracleTemplate.LogisticTargetLoss.result`](../../LongTails/Theorems/LogisticTargetLoss.lean) proves the following for every separable dataset of `n ≥ 5` rows with exact radius `R` and exact margin `γ`, where `κ = R²/γ² ≥ 64`. Full-batch GD from zero, with one constant step chosen from `(n, R, γ, ε)` only and frozen at the first query whose loss is at most `ε`, reaches empirical logistic loss `≤ ε` within `budget p` full-gradient calls ([setup](../../LongTails/Setups/SeparableLogisticLossGD.lean), [steps](../../LongTails/Algorithms/LogisticTargetLoss.lean), [rank step](../../LongTails/Algorithms/SeparableLogisticBinomialRate.lean)).

**Budget.** The parameters are `κ = (R/γ)²`, accuracy `0 < ε < ln 2`, `Δ = ln 2 − ε`, and `G = 2⁹¹ ln(ε^{-1/2})`. The selector in the Lean file gives, up to universal constants:

- `ε ≥ 1/n²`: `O(1 + κΔ·min(n, ln(2/ε)/ε))`.
- `ε < 1/n²`, and either `κ ≤ n < G` or `κ < G ≤ n` (rank count): `O(nκ + ln κ · Σ_{i=0}^{⌊κ⌋−2} C(⌊log₂(16κ/ε)⌋+1, i))`.
- `ε < 1/n²` and `n < κ < ε^{-1/2}`, `n < G` (sample count): `O(κ²(κ ln(16κ/ε))^{n−2})`.
- Otherwise: `⌈2144 κ ε^{-1/2}⌉`.

The budget never takes the minimum with the `2144κε^{-1/2}` bound. That bound is proved for every `ε < 1/n²` in `high_hit` ([LogisticTargetUpper.lean:38](../../LongTails/Proofs/LogisticTargetUpper.lean)).

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Musat–Boumal, [arXiv:2610.26748](https://arxiv.org/abs/2610.26748) v1 (19 Oct 2026), Cor. 4.2 with the binary reduction Prop. A.1, combined with the textbook smooth-GD comparator bound at `η = 4/R²`. Both steps are parameter-only and can be selected from `(n, κ, ε)`. | `O(κ·min(max(n, ε^{-1/2}), ln²(2/ε)/ε))` → for `ε ≥ 1/n²`, `O(1 + κΔ·min(n, ln(2/ε)/ε))` | Up to a `ln(2/ε)` factor when `ln²(2/ε)/ε ≤ n`. A factor `1/Δ` as `ε → ln 2` (one descent-lemma phase). For `ε < 1/n²`, either the same order or worse (last column). | None | None. Both are first-hit guarantees with the same oracle. | For `ε < 1/n²` the stated budget can be far worse than `κε^{-1/2}`. Example: `n = 10⁴`, `κ = 10³`, `ε = 10⁻¹⁰` gives the rank count `≈ 7.9·10¹⁵`, against `2144κε^{-1/2} ≈ 2.1·10¹¹`. |
| Gong–Li, [arXiv:2610.06675](https://arxiv.org/abs/2610.06675) v1 (5 Oct 2026), Thm 2.2 / Cor. 2.3. Step `η = 1/ε`. Valid only for `ε ≤ 1/η₀`, with `η₀ = Õ(κ + ln n)`. | `O(nκ² ln³κ · ln^p(1/ε))`, with `p = ν + ⌈ν ln(18κ⌈ln 16κ⌉/ν)/ln ν⌉` and `ν ≈ min(rank, κ) − 2 ≤ min(n, κ) − 2` → the rank or sample count above | The exponent of `ln(1/ε)` drops from `p` to `⌊κ⌋−2` (`κ ≤ n`) or `n−2` (`n < κ`). For `n < κ` the prefactor grows to `κ^{n}`. The asymptotic gain holds as `ε → 0` with `n, κ` fixed. | Removes the small-`ε` restriction `ε ≤ 1/η₀`. Covers every `ε < ln 2`. | None | Gong–Li's bound uses the data rank `r ≤ n`, but its step does not. Their unsimplified count in App. A/B was read only in summary, so constant-level comparison is unverified. |
| Wen–Wen–Teng, [arXiv:2610.01459](https://arxiv.org/abs/2610.01459) v1 (1 Oct 2026). Worst-case transition time `Θ((ln η)^{min(n−2, d−2)})` for fixed `n` and small margin. | `(ln(1/ε))^{n−2}` times unverified constants in `κ, n` → `O(κ²(κ ln(κ/ε))^{n−2})` | Not comparable: constants in `κ` unverified (abstract only). The `ln(1/ε)` exponent `n−2` is the same. | None | None | Their tight lower bound shows that the `n−2` exponent cannot be improved for small margins. |

**Reduction check and proof ancestry.** The `κε^{-1/2}` rows are Musat–Boumal's Cor. 4.2 rate in the binary case. The low-accuracy row combines a stable-step `O(κ ln(2/ε)/ε)` comparator argument, a `κΔ` descent count and Musat–Boumal's `κn`. That is a log-factor refinement, not a new mechanism. The polylog rows use the same idea as Gong–Li and Wen–Wen–Teng: with a huge step, the transition is counted by a binomial/rank hierarchy. Here that count is kept explicit (`Σ C(K, i)`, `(K+1)^{n−2}`), which lowers the polylog exponent. Gong–Li's summarized App. B count `(6⌈ln 16κ⌉κ ln η)^ν/ν!` suggests the repository's count is a sharper bookkeeping of the same hierarchy. No repository theorem predates this one on this setup; it was introduced in commit `841889ba` (2026-12-09), together with its sibling lower bound.

**Search coverage.** Searched on 2026-12-09: arXiv and PMLR/JMLR for large-step logistic GD. Sources were Wu–Bartlett–Telgarsky–Yu (COLT 2024), Zhang–Wu–Lin–Bartlett (JMLR 2026, adaptive steps η/L(w), which need loss values that this oracle does not return), Crawshaw–Liu (2026, d = 2), Gong–Li, Musat–Boumal and Wen–Wen–Teng. The appendices of Gong–Li and Musat–Boumal were read only partly. Only the abstract of Wen–Wen–Teng was read. The companion note's `O(κ max(n, H))` attribution to Musat–Boumal is not stated there. It follows only by inverting Cor. 4.2 (`T ≥ 16n/γ²`, loss `≤ 512/(γ⁴T²)`). The note also omits Wen–Wen–Teng's upper bound.

## Conclusion

**Mostly no: the theorem gives modest refinements of known constant-step GD rates, and only at astronomically high accuracy does it beat the simple `κ/√ε` rate.**

The closest baselines are Musat–Boumal's `O(κ·max(n, ε^{-1/2}))` and Gong–Li's `O(nκ² ln³κ · ln^p(1/ε))`. Both papers appeared in October 2026, before this result, and both use a step that depends only on the public parameters. The established gains are:

| Regime | Best prior | This result |
|---|---|---|
| `ε ≥ 1/n²` | `κ·min(n, ln²(2/ε)/ε)` | `κΔ·min(n, ln(2/ε)/ε)` |
| `ε → 0`, `n, κ` fixed | `ln^p(1/ε)`, `p > min(n, κ) − 2` | `ln^{min(⌊κ⌋, n)−2}(1/ε)` |

The first gain is at most a `ln(2/ε)` factor, or a `1/Δ` factor near `ε = ln 2`. The second matches the exponent order of Wen–Wen–Teng and removes Gong–Li's restriction to small `ε`.

The losses matter. The budget selector never falls back to the `κε^{-1/2}` bound that the proof already has. For `n = 10⁴`, `κ = 10³`, `ε = 10⁻¹⁰`, the budget is about 37,000 times larger than that bound. Even at the smallest allowed `κ = 64` with `n = 100`, the rank count wins only for `ε` below roughly `10⁻¹⁵⁵`. The polylog phenomenon, its hierarchy mechanism and its `n−2` exponent were already published.

What can be claimed is fully explicit constant-step GD budgets for every `ε < ln 2`, with a log-factor refinement at low accuracy and a sharper polylog exponent than Gong–Li. This is incremental bookkeeping on a known mechanism, and it worsens the budget in realistic regimes.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
