# Novelty review: PooledErrorFeedback

[`OracleTemplate.PooledErrorFeedback.result`](../../LongTails/Theorems/PooledErrorFeedback.lean) shows the following. Take a convex function on ℝᵈ with an L-Lipschitz gradient and a minimizer within distance R of 0. Gradients are reported through a deterministic, history-dependent error-feedback device that returns `∇f(yₜ) + rₜ₋₁ − rₜ` with `r₀ = 0`. The device must satisfy the prefix budget `∑_{t≤n}‖rₜ‖² ≤ nD²` for every query history ([setup](../../LongTails/Setups/PooledErrorFeedback.lean)). Under these conditions, the accelerated method with filtered blocks ([algorithm](../../LongTails/Algorithms/PooledErrorFeedback.lean)) returns a last iterate `x_N` with `f(x_N) − f* ≤ ε` on every execution.

**Complexity.** Here L is the smoothness constant, R the distance bound to a minimizer, D the root-mean-square residual budget and ε the target objective gap. The proved budget `2mN` with `N = ⌈8√(LR²/ε)⌉` gives

  calls = 0 if LR² ≤ 2ε, otherwise O( √(LR²/ε) + D·L^{1/4}R^{3/2}ε^{−5/4} ).

With K = √(LR²/ε) and A = DR/ε this is O(K + √K·A).

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Danilova–Gorbunov, [arXiv 2203.02383v2](https://arxiv.org/pdf/2203.02383v2), Thm 2.2/Cor 2.3 Eq. (9), µ=0, EC-SGD (2022). *Restriction: pointwise absolute compressor `E‖C(v)−v‖²≤Δ²`, here Δ=D, deterministic single worker.* | O(LR²/ε + √L R²D ε^{−3/2}) → O(√(LR²/ε) + D L^{1/4}R^{3/2}ε^{−5/4}) | At least a factor √K = (LR²/ε)^{1/4} for all LR²/ε ≥ 1 (acceleration plus batching) | Pointwise cap → prefix average budget; per-call errors up to √t·D become allowed | Weighted-average output, in expectation → last iterate, every execution | Deterministic residuals only, so their randomized compressors are not covered. They assume a unique minimizer; this result does not. |
| Gao–Rodomanov–Rack–Stich, [arXiv 2503.08427v2](https://arxiv.org/pdf/2503.08427v2) (Mar 2025; [AISTATS 2026](https://proceedings.mlr.press/v300/gao26c.html)), Thm 4.2 run with plain b-call block means. *Restriction: deterministic pointwise cap ‖rₜ‖≤D (derived reduction, checked below).* | O(√(LR²/ε) + D L^{1/4}R^{3/2}ε^{−5/4}) → same | None: same order | Pointwise cap → prefix average budget | None (both last iterate) | None on the overlap |
| Same Thm 4.2 with plain block means on the **full pooled class** (derived reduction; no published pooled-budget result found) | O(√(LR²/ε) + D²R²/ε²) → O(√(LR²/ε) + D L^{1/4}R^{3/2}ε^{−5/4}) | Factor ≈ A/√K = DR^{1/2}L^{−1/4}ε^{−3/4} when DR/ε ≥ (LR²/ε)^{1/4}. Otherwise both are O(√(LR²/ε)). Example: fixed L,R,D>0, ε^{−2} → ε^{−5/4} | Same class | None | None; the gain is over a derived baseline, not a published one |

**Reduction check.** Under a pointwise cap, a block mean has error `εᵢ₋₁ − εᵢ` with `‖εᵢ‖ ≤ D/b`. Take weights `aₜ = t/M` and `M = 24L`. Then the weights in Gao Thm 4.2 satisfy `wₜ ≤ 3` and `Eₜ ≤ 4t²D²/(b²M²)`, which gives `F_T ≲ LR²/T² + TD²/(Lb²)`. This is the selected bound, so on the standard absolute-compression model the rate is a routine corollary. The companion note concedes this.

On the pooled class, an adversary can place residuals of norm √b·D at block ends. Plain blocks then give `F ≲ LR²/T² + TD²/(Lb)`, which costs K + A². The only new mechanism is the deterministic filter `(1/m)∑ⱼ(2S_{m+j} − S_{2j})` ([filter proof](../../LongTails/Proofs/PooledFeedbackFilter.lean)). It keeps the telescoping error form while bringing `∑‖eᵢ‖²` down to `5ND²/m²`.

**Proof ancestry.** The momentum energy is standard AGD bookkeeping with Abel summation, the same accumulated-error mechanism as Gao Thm 4.2. Gao Thm E.2 (no error feedback) only reaches a floor `(LR⁴Δ²)^{1/3}` and is not a competitor.

The companion [`ThresholdErrorFeedbackLowerBound`](../../LongTails/Theorems/ThresholdErrorFeedbackLowerBound.lean) uses a pointwise-capped lazy threshold device. It requires LR²/ε ≥ 128² and d ≥ 2²⁰(Km+1)K⁵, and proves that Ω(K + √K·A) calls are needed. In that regime the bound is order-optimal, for this class and for the pointwise subclass. That lower bound was not assessed here.

**Search coverage (2026-12-19).** I searched arXiv and the proceedings of NeurIPS 2021 (Sahu et al.; Qian–Richtárik–Zhang), AISTATS 2026 (Gao et al.) and Danilova–Gorbunov, plus event-triggered and lazy-aggregation work (LAG, SQuARM-SGD). I did not find a result under a pooled residual budget. I read the theorem statements of Gao (Thm 4.2, E.2) and Danilova–Gorbunov. Thomsen et al. (ICML 2026) and the event-triggered papers were checked from abstracts only. All repository files involved, including the setup, date from commit 2c3b4b25 (2026-12-19). I found no discrepancy with the companion note's claims.

**Conclusion**

**The rate is not new on standard absolute compression; the gain is extending it to a residual budget that may spike.** The strongest baseline is Gao et al.'s accelerated inexact-gradient inequality (Thm 4.2). With plain gradient batching, it already gives the same bound for a deterministic error-feedback device with a uniform residual cap ‖rₜ‖ ≤ D:

  O( √(LR²/ε) + D·L^{1/4}R^{3/2}ε^{−5/4} ).

This is far better than Danilova–Gorbunov's non-accelerated O(LR²/ε + √L R²D ε^{−3/2}). That improvement belongs to acceleration plus batching, not to this result.

What is new is the model in which the device needs only an average squared residual budget over every prefix, so single residuals can be as large as √t·D. On that class, plain batching combined with Gao's inequality degrades to O(√(LR²/ε) + D²R²/ε²). The deterministic reconstruction filter restores the bound above. This saves a factor DR^{1/2}L^{−1/4}ε^{−3/4} when DR/ε ≥ (LR²/ε)^{1/4}; with L, R, D fixed, the cost drops from ε^{−2} to ε^{−5/4}.

That comparison is against a baseline I derived myself; no published result covers this class. The model's motivation, adaptive thresholds under contention, is plausible but modest, and the mechanism is a targeted averaging trick on top of known acceleration bookkeeping. The contribution that can be claimed: a tight accelerated bound for error feedback under a pooled residual budget, via a new deterministic block filter, together with a lower bound in high dimension.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
