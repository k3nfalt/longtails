# AsyncScheduleAdviceRate: is knowing the delay schedule in advance worth more than a constant?

[`result`](../../LongTails/Theorems/AsyncScheduleAdviceRate.lean) proves an `OnlineConvergence` statement: for every fixed delay trace, one method that sees delays only through replies ([algorithm](../../LongTails/Algorithms/ScheduleAdvice.lean)) has worst-case expected final excess loss at most `1658880·r` for every ceiling `r` achievable by any measurable randomized method designed for that trace, provided `d ≥ 2²⁶(T+1)⁵`; otherwise the factor is `32·4ᵀ` ([setup](../../LongTails/Setups/AsyncScheduleAdvice.lean)).

**Setting.** `f : ℝᵈ → ℝ` is convex with `L`-Lipschitz gradient and a minimizer within `R` of `x₀`. The oracle is unbiased with variance at most `σ²` and IID seeds. At round `t < T` the method submits `y_t` and receives the delay and a fresh gradient at `y_{s_t}`, `s_t ≤ t`; every round costs one call. The method uses `L, R, σ, x₀`, not the trace.

**Rate actually proved** ([`sandwich`, `price`](../../LongTails/Proofs/AdviceGuarantee.lean)). Phases have `u = 1, 2, 4, …` accelerated steps with batch `1 + ⌊σ²u³/(LR)²⌋`; a reply counts only if its source is not older than the current batch. With `k` the first phase unfinished after `T` rounds,

`LR²/(82944·k²) ≤ V ≤ U ≤ LR²·min(1/2, 20/k²)`, the left inequality needing `d ≥ 2²⁶(T+1)k⁴`.

Here `V` is the informed and `U` the blind risk. `k` depends on the whole trace, so no closed form in `L, R, σ, T` alone exists. Equivalently, accuracy `ε` needs `Θ(first T with k ≥ c√(LR²/ε))` calls: `Θ(1 + √(LR²/ε) + σ²R²/ε²)` for fresh replies, and `Θ(1 + (1+τ)√(LR²/ε) + σ²R²/ε²)` for constant delay `τ`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Upper bound, same model: [Attia–Gaash–Koren, ICML 2025, Alg. 2, Thm 3(ii)](https://arxiv.org/abs/2408.07503) (v2, June 2025) | `inf_q [192(1+2τ_q)²LR²/(qT)² + 72σR/√(qT)]` → `LR²·min(1/2, 20/k²)` | None established: same algorithm (doubling accelerated epochs, batch `≈σ²K³/(12L²R²)`, same staleness filter). The clock form is trace-wise sharper only in presentation; my one separating example is `s_t = ⌊t/2⌋`, `σ = 0`: vacuous `Θ(LR²)` → `LR²/log²T` | None | None: both blind, both return the last completed epoch | None |
| Upper bound plus conjectured optimality, worker-time model: [Tyurin, ICLR 2025, Thm H.8 and App. H preamble; Thm 5.1/5.3 for nonconvex](https://arxiv.org/abs/2408.04929) | Accelerated Rennala reaches `ε` once `8√(LR²/ε)` consecutive windows each contain `max(σ²R/(ε^{3/2}√L), 1)` complete computations; matching convex lower bound conjectured → same window count, lower bound proved | Upper: none, same order. Lower: conjecture → theorem | Lower bound covers all measurable randomized methods, not only zero-respecting ones | None: Rennala is already blind to computation powers | Needs `d ≥ 2²⁶(T+1)k⁴`; discrete delay-trace model. A trace embeds as one worker per reply, active only on `[s_t, t]`; this embedding is mine and not checked at round boundaries |
| Lower bound, any dependency graph: [Woodworth et al., NeurIPS 2018, Thm 1, §4.3](https://arxiv.org/abs/1805.10222) | `V ≥ c[min(σR/√D, LR²/D²) + σR/√T]`, `D` = graph depth → `V ≥ LR²/(82944k²)` | Larger necessary risk on irregular traces. For `√T` fresh rounds followed by replies from round 0 and `σ = LR`: `LR²/√T` → `LR²/T^{1/4}`, a factor `T^{1/4}`. None for fresh replies or constant delay with `σ²D³ ≥ (LR)²` | Noise: per-sample Lipschitz → bounded variance (my translation uses Lipschitz constant `σ/2`; their instance lives on a ball) | None | Comparable dimension (`max(T², D³T)·log` there). They flag a similar degenerate graph themselves as a case where depth and size are not tight |
| Lower bound, fixed speeds: [Tyurin–Richtárik, NeurIPS 2023, Thm B.4](https://arxiv.org/abs/2305.12387) | special case (constant per-worker times), zero-respecting | Not comparable as a rate: supplies the convex single-function hard instance | Fixed speeds → arbitrary trace | None | Dimension restriction as above |

**Reduction check.** Tyurin's preamble to Appendix H says the convex bounds are conjectured optimal and that "it is sufficient to use an appropriate 'difficult' function" in the proof of Thm 5.1; Thm B.4 of Tyurin–Richtárik does this for fixed speeds. I did not carry out that composition, and it would cover only zero-respecting methods. The ingredient not supplied by those proofs is the hidden-coordinate counting that handles unrestricted queries, which follows Woodworth et al. and costs the dimension condition.

**Proof ancestry.** Bernoulli-thinned gradients (Arjevani et al.; Tyurin–Richtárik) supply the link between batches and progress; the epoch clock is Attia et al.'s.

**Search coverage.** Searched 2027-01-02 (UTC): arXiv, ICML/ICLR/NeurIPS pages, and 2025–2026 follow-ups (Ringmaster/Ringleader ASGD, arXiv 2601.02523, 2601.19379, 2605.13434 — all nonconvex, no per-trace convex lower bound). I read Tyurin App. H and Thm 5.1–5.3 in the PDF; Attia et al.'s model, theorem statements and related-work section (late appendices unread); Woodworth et al. through §4.3 (appendices unread); the statement but not the proof of Thm B.4. The follow-up papers were checked from abstracts and partial text only. The result entered the repository in commit `16a90ddd` (2027-01-02); I found no later work and no earlier repository theorem on this question ([`DelayedStochasticConvex`](../../LongTails/Theorems/DelayedStochasticConvex.lean) is a bounded-delay upper bound). Companion-note mismatches: it describes Tyurin's paper as nonconvex only, omitting Thm H.8 and the conjecture; arXiv ID 2612.08506 is an unrelated SPDE paper, so the cited Peng–Wu proposition is unverified; "fixed dimension" holds in Lean only for `T ≤ (d/2²⁶)^{1/5} − 1`. The note's sections on histograms and advice bits are not in Lean and were not assessed. No build or axiom audit was run.

## Conclusion

**No faster method is obtained; what is new is a proved per-trace lower bound showing the known blind method cannot be beaten by more than a constant in very high dimension.**

The algorithm and its upper bound are those of Attia, Gaash and Koren, and Tyurin's Theorem H.8 gives the same window count in the worker-time model. Tyurin also proved the nonconvex analogue in both directions and conjectured the convex one, naming the required change to the proof.

| | informed minimax risk on a given trace |
|---|---|
| proved before (Woodworth et al.) | `≥ c[min(σR/√D, LR²/D²) + σR/√T]` |
| conjectured before (Tyurin, App. H) | the same window count, stated as elapsed time for zero-respecting methods in the worker model |
| this theorem | `LR²/(82944k²) ≤ V ≤ 20LR²/k²` if `d ≥ 2²⁶(T+1)k⁴` |

The comparison proves a gain over the earlier lower bound: on a trace whose useful replies are concentrated in a short prefix the necessary risk grows by a factor `T^{1/4}`. The search found no earlier proof of the convex two-sided statement, but it does not establish priority beyond the sources read.

The limits are concrete. The constant-factor claim needs `d ≥ 2²⁶(T+1)⁵` — about `7·10¹⁷` coordinates at `T = 100` — and below it the factor `32·4ᵀ` says nothing useful. The mechanism is the one the conjecture anticipated. What can be claimed is a confirmation, for unrestricted methods in the delay-trace model, of a rate already proved from above and conjectured from below.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**

**Confidence: medium**
