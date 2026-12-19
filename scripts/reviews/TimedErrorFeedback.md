# Novelty review: TimedErrorFeedback

[`LongTails.Theorems.TimedErrorFeedback.result`](../../LongTails/Theorems/TimedErrorFeedback.lean) is about two sites minimizing `f = f₀ + f₁`, where each `fᵢ` is convex and differentiable, `∇f` is `L`-Lipschitz on `ℝᵈ`, and some minimizer satisfies `‖u‖ ≤ R`. Each site reads its gradient through a device whose per-call error is `r_{t−1} − r_t`, with a prefix energy bound `Σ_{t≤n}‖r_t‖² ≤ nD²`. The sites share a half-duplex link that costs `b` seconds per bit, and each gradient call costs `h` seconds. Under these assumptions, the [setup](../../LongTails/Setups/TimedErrorFeedback.lean) and the [protocol](../../LongTails/Algorithms/TimedErrorFeedback.lean) give a deterministic last-iterate guarantee `f(x_N) − f(u) ≤ ε` within elapsed time `N(4mh + 2048(d+1)b)`.

**Bound.** Here `N = ⌈8√(LR²/ε)⌉` and `m = 1 + ⌊16DN^{3/2}/(LR)⌋`. If `LR² ≤ 2ε` the budget is 0. Otherwise the elapsed time is

`T = O( h√(LR²/ε) + h·D·L^{1/4}R^{3/2}/ε^{5/4} + b(d+1)√(LR²/ε) )`.

`D` is the RMS bound on the device residual, `d` is the dimension, `ε` is the objective accuracy, and `h` and `b` are the per-gradient and per-bit times. Write `K = √(LR²/ε)` below.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| DQ-AGD: Lin–Kostina–Hassibi, [arXiv 2002.02508v4](https://arxiv.org/pdf/2002.02508v4) (Apr 2022), Thm III.2, combined with regularization `μ = ε/R²` (so `κ ≈ K²`). Restriction: only one worker computes, the other site acts as a server, and `D = 0`. | `O((h + b·d·c)·K·log(LR²/ε))`, where `c = O(1)` bits per coordinate needs Rogers-efficient quantizers (`c = O(log d)` with scalar quantizers) → `O(hK + b(d+1)K)` at `D = 0` | A factor `log(LR²/ε)` in both terms, for every `LR² > 2ε`, on the overlap `f₁ ≡ 0`, `D = 0` | Single-worker, exact-gradient, strongly convex model with a bounded domain → split convex sum `f₀ + f₁` (neither part needs a minimizer), plus noisy devices with `D > 0` | Linear contraction toward `x*` → last-iterate objective gap. Both results are deterministic. | Per-round message length is variable and unbounded; only the total bit count is controlled. DQ uses a fixed `dR`-bit message per round. |
| Alistarh–Korhonen, [arXiv 2010.08222v3](https://arxiv.org/pdf/2010.08222v3) (NeurIPS 2021), Thm 11, with `N = 2` and the same regularization. Restrictions: `D = 0`, a bounded domain of diameter `W`. | `O(dκ log κ log(βW/ε))` bits over `O(κ log)` GD rounds, i.e. `O((h + b·d·log K)·K²·log(LR²/ε))` → `O(hK + b(d+1)K)` at `D = 0` | Polynomial: `K²·log²` → `K` | Bounded domain and exact local gradients → `ℝᵈ` and `D ≥ 0` | Same: deterministic, objective gap | Their model is a coordinator/point-to-point network for `N` machines; this result covers only 2 sites. |
| Direct reduction sketched in the companion note (not published): the accelerated block filter of repo PR 340 (`origin/agent/practical-f8b3`, commit `2c3b4b25`, 2026-12-19, not merged) plus side-information coding from A–K Cor 10 at relative precision `λ ≈ K^{−5/2}` | `O(h(K + √K·DR/ε) + bK(1 + d·log K))` → `O(h(K + √K·DR/ε) + b(d+1)K)` | A factor `log K` in the communication term only. It changes the total when `b·d ≳ h(1 + DR/(ε√K))`; otherwise the totals have the same order. | None | None | Same model. The computation term, including the `D` term, is identical. |

**Mechanism.** No standard reduction that I checked removes the `log K`. With a Lipschitz-only bound on gradient differences, the `i²`-weighted squared movement of the query points sums to `Θ(NR²)` in the worst case, so a fixed grid would need `Θ(log N)` bits per coordinate. The new step charges the second differences of the quantized cumulative gradients to the convexity remainder, giving `Σ i²‖Δv_i‖² ≤ 2592(LR)²`, and then encodes them with a unary code. It also uses a lattice coloring for the first message, so no bound on individual gradients is needed.

**Proof ancestry.** These pieces are inherited rather than new. The weighted-variation bound and the split through the previous primal iterate come from Gao–Rodomanov–Rack–Stich, ADEF ([arXiv 2503.08427v2](https://arxiv.org/pdf/2503.08427v2), AISTATS 2026); I did not verify the exact lemma numbers that the note cites. Side-information decoding is A–K Cor 10. The `D`-filter and the `√K·DR/ε` term come from PR 340. ADEF itself sends real-valued compressed vectors, so I give no bit bound for it.

**Search coverage.** Searched on 2026-12-19 (UTC): arXiv and proceedings on finite-bit and quantized accelerated methods, error feedback, and communication lower bounds. I read the A–K and DQ theorem statements myself. I did not read ADEF Thm 4.2, Ye–Xiao–Sun A-DEED-GD, Tsitsiklis–Luo (1987), or the control-theoretic finite-rate literature (zooming quantizers). I found no published accelerated smooth convex method with `O(dK)` total bits, but this search was not exhaustive. The companion note's description of the Lean statement matches. Its "direct reduction" baseline is the note's own construction, not a published theorem.

**Conclusion**

**The gain is a logarithmic factor in the communication term over a straightforward reduction; the computation side is inherited.**

The strongest applicable baseline combines the same-day repository filter (PR 340) with standard side-information quantization:

| | elapsed time |
|---|---|
| baseline reduction | `h(K + √K·DR/ε) + b·K·(1 + d·log K)` |
| this theorem | `h(K + √K·DR/ε) + b·(d+1)·K` |

The total improves by a factor of `Θ(log K)` only when communication dominates, roughly when `b·d ≳ h(1 + DR/(ε√K))`. Otherwise the two bounds have the same order. Against published methods (DQ-AGD after regularization, or Alistarh–Korhonen quantized GD) the gain is larger, but those apply only to the narrower exact-gradient, single-worker or bounded-domain overlap.

The bit-counting argument is a real technical step: it charges quantized second differences to the accelerated potential, and I did not find it published. What remains uncertain: optimality is open, because the known lower bound is only `Ω(d·log(1/ε))` total bits for quadratics, far below `dK`. The device model with a pooled residual budget was itself introduced earlier the same day in an unmerged repository branch.

What can be claimed is the first accelerated two-site protocol I found whose total bit count is `O(dK)` with no accuracy logarithm. This is a log-factor gain in one term, in a specialized two-site half-duplex model.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
