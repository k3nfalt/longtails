# Novelty assessment: constant-step GD on separable logistic loss

[`result`](../../LongTails/Theorems/SeparableLogisticLossGD.lean) proves the following. Take `n` signed rows in `ℝⁿ` with exact maximum norm `R` and exact maximum margin `γ`. Run full-batch GD from `0` with one constant step `η(n,R,γ,ε)`, and freeze it at the first iterate where the oracle's Boolean test reports `F(w) ≤ ε`. That frozen output deterministically satisfies `F ≤ ε` within `budget p` gradient calls ([setup](../../LongTails/Setups/SeparableLogisticLossGD.lean), [step choice](../../LongTails/Algorithms/SeparableLogisticUniformRates.lean)).

**Simplified bound.** Notation: `c=(R/γ)²` (squared radius-to-margin ratio), `ε∈(0, log 2)` (target loss), `n` (number of samples). Every branch of the budget is bounded by

`O(1 + (R/γ)² · min{max(n, ε^{-1/2}), ε^{-1}log(2/ε)})`.

The budget is smaller in four cases:
- It is exactly 1 call when `c < 2+2/(n−2)` (for `n≥3`) or `c < 9` (for `n=2`).
- For `n=2`: `O(1 + c(log2−ε)(1+log min(c,1/ε)))`.
- For `n=3`, `c ≥ 33/4+10⁻⁶` and `ε ≤ 1/9`: `O(c·min{ε^{-1/2}, c(1+log max(1, 1/(c√ε)))})`.
- For fixed `n`, a polylogarithmic branch `O(nc + c·(c log(cn/ε))^{n−1})`, obtained by bounding the budget's `J·K^{n−2}` term.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Musat–Boumal, [arXiv 2610.26748](https://arxiv.org/abs/2610.26748) v1 (19 Oct 2026), Cor. 4.2, multiclass with `K=2`. Wu–Bartlett–Telgarsky–Yu, [COLT 2024](https://arxiv.org/abs/2402.15926), Cor. 2, is the same up to `log²`. | `O(c·max(n, ε^{-1/2}))` → `O(1+c·min{max(n,ε^{-1/2}), ε^{-1}log(2/ε)})`. For `n=3`: `O(c·min{ε^{-1/2}, c log(e/(c√ε))})`. | For `n=3` and `ε^{-1/2} ≥ c·log(ec)`, a factor `ε^{-1/2}/(c log(1/(c√ε)))`. For general `n` and `ε ≥ log n/n`, the bound becomes `c log(2/ε)/ε` instead of `cn`. Classical small-step GD already gives `O(c log²(2/ε)/ε)` in that regime, so the gain there is one log factor. | None. Both apply to all separable datasets. | Last iterate at a fixed horizon → stopped iterate. | Uses the oracle's `F ≤ ε` test to freeze. Needs exact `R` and exact maximum margin `γ`; the prior result needs only bounds. |
| Crawshaw–Liu, [COLT 2026, PMLR 336](https://proceedings.mlr.press/v336/crawshaw26a.html), Thm 2.1. Applies to the planar case, here `n=2`. | `O(√c + c log c)`, taking `η = max(η₀, 1/(8ε))` → `O(1 + c(log2−ε)(1+log min(c,1/ε)))` | Only when `ε > 1/c`: `log c` becomes `log(1/ε)`, plus the `(log2−ε)` factor. Same order when `ε ≤ 1/c`. | None. | None. | Exact `R`, `γ`; Boolean stopping test. |
| Wen–Wen–Teng, [arXiv 2610.01459](https://arxiv.org/abs/2610.01459) v1 (1 Oct 2026), Thm 1, Cor. 3, with `n=3`. Gong–Li, [arXiv 2610.06675](https://arxiv.org/abs/2610.06675) v1 (5 Oct 2026), Thm 2.2 and Cor. 2.3, with rank 3. | WWT: `O_γ(log(1/ε))`, with `c`-dependence unspecified and `γ ≤ γ₃`. Gong–Li: `O(c² log³c·(log 1/ε)^{1+⌈log₂(18c⌈ln16c⌉)⌉})`, for `ε ≤ ε₀`. → `O(c²(1+log(1/(c√ε))))` | Same `ε`-shape as WWT, but with explicit `c²`. Against Gong–Li, the exponent of `log(1/ε)` drops from about `log₂ c` to 1. | WWT's `γ ≤ γ₃` and Gong–Li's `ε ≤ ε₀` are removed for `n=3`. | None. | Covers only three samples. Gong–Li's bound covers any `n` whose data have rank ≤ 3. |
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105](https://arxiv.org/abs/2504.04105), [JMLR 27 (2026)](https://jmlr.org/papers/v27/25-1941.html), Thm 2.1. Adaptive steps `η/L(w_t)`; this is a different oracle. | `⌈c⌉` steps with `η ≥ 4c·ln(1/ε)`, on the averaged iterate → selected bound above | Worse: `c` versus up to `c·ε^{-1/2}`. The paired lower bound shows that constant steps cannot close this gap in the `cH` regimes. | None. | Averaged iterate → GD stopped iterate. | The baseline needs loss values. This oracle returns only gradients and the bit `[F ≤ ε]`. |

**Standard reductions and proof ancestry.** I checked whether the result follows from known theorems:
- The general-`n` bound is the minimum of the large-step bound `c·max(n,H)` (Musat–Boumal; Wu et al.) and the classical smooth-convex bound with comparator `‖u‖ = log(2/ε)/γ`. It improves that minimum by at most one logarithm, plus threshold constants.
- The one-step threshold `c < 2+2/(n−2)` is a new, exact elementary statement.
- The `n=3` bound `c²log(H/c)` does not follow from any checked theorem. It needs the repository's new pair-stretch and return-charging argument ([ThermalGlobal](../../LongTails/Proofs/SeparableLogisticThermalGlobal.lean)).
- Proof ancestry: the Wu et al. stable-phase reciprocal-loss estimate and the Gong–Li-style dyadic and binomial counting supply tools only. They give no comparable `n=3` bound.

**Search coverage (4 Dec 2026).** I searched arXiv, COLT/PMLR and JMLR for constant- and adaptive-step GD on separable logistic data, and read the theorem statements above directly. Not verified:
- Gong–Li Proposition B.13. The note's claimed `c³log c·log η` bound for three rows was not found in the text I could read.
- Crawshaw–Liu's proof.
- Whether some gradient-only adaptive method attains `O(c)` under this exact oracle.

The note describes Crawshaw–Liu only as "planar data". In fact their Thm 2.1 directly covers the `n=2` case and nearly matches it. The note also omits Zhang et al. The theorem entered the repository on 2026-12-04 (commit `8cc85e9c`), after all the cited preprints.

## Conclusion

**The only polynomial gain is a sharper rate for constant-step GD on three-sample datasets; for general `n` the gain is at most a logarithm.**

The strongest constant-step baseline for full-batch GD is Musat–Boumal's `O(c·max(n, ε^{-1/2}))`. For other `n` the result essentially reproduces the minimum of that bound and classical GD, up to one logarithm. The `n=2` case is already nearly matched by Crawshaw–Liu. The genuine gain is at `n=3`:

| | calls |
|---|---|
| Musat–Boumal | `c/√ε` |
| this result (`n=3`) | `c²(1+log(1/(c√ε)))` |

The gain is polynomial whenever `1/√ε ≫ c log c`. Wen–Wen–Teng already knew the `log(1/ε)` shape for small enough `γ`, but left the `c`-dependence unspecified. The explicit `c²` factor and the regime without restrictions on `γ` or `ε` are new. The paired lower bound makes this sharp across all constant steps.

The result does not improve the problem class. With loss values available, adaptive-step GD needs only about `c` steps. Here the setup is also narrowed: it needs the exact radius and maximum margin, and a Boolean loss test for stopping. Whether a gradient-only method achieves `O(c)` under this exact oracle is unchecked.

What can be claimed is an explicit, jointly sharp complexity of constant-step GD for two and three samples, with a modest refinement elsewhere.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
