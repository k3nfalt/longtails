# Novelty review: LocalAcceleration

[`OracleTemplate.LocalAcceleration.result`](../../LongTails/Theorems/LocalAcceleration.lean) proves the following in the [paired-query intermittent-communication setup](../../LongTails/Setups/IntermittentPairedGradients.lean). For convex `L`-smooth `f` on a separable Hilbert space, the [two-stage accelerated local method](../../LongTails/Algorithms/LocalAcceleration.lean) outputs its last anchor `z_R` with `E[f(z_R) − f(r)] ≤ ε` after `2R` rounds. Each epoch has one pooled-batch round and one local round in which a single worker runs `K` accelerated steps.

**Complexity, in communication rounds.** Here `D ≥ ‖x₀−r‖`, `σ² ≥ E‖e(r,ξ)‖²` bounds the noise at the minimizer, and `V` bounds the noise difference, `E‖e(x,ξ)−e(z,ξ)‖² ≤ 2V·B_f(z,x)`. There are `m` workers and `K` fresh pairs per worker per round. Each round is either one average of `mK` gradients or `K` adaptive pairs on each worker. Expanding `√(a+b) ≤ √a+√b` in the proved `R` gives

  Rounds = O(1 + √(LD²/(K²ε)) + √(VD²/(Kε)) + √(σD/(√K ε)) + VD²/(mKε) + σ²D²/(mK ε²)).

The method uses `(m+2)KR` gradient evaluations in total. On convex `H`-smooth samples one can take `V = H`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Best of minibatch AC-SA and single-machine AC-SA ([Woodworth–Bullins–Shamir–Srebro, COLT 2021, Thm 2, Eqs. 12–13](https://arxiv.org/abs/2102.01583)). The σ-at-optimum form is [Woodworth–Srebro, NeurIPS 2021](https://arxiv.org/abs/2106.02720), transferred to this class via `E‖e(x)‖² ≤ 4V(f(x)−f*) + 2σ²`; that transfer is a reduction, not a verbatim theorem. | `1 + min{√(LD²/ε) + VD²/(mKε) + σ²D²/(mKε²), √(LD²/(K²ε)) + VD²/(Kε) + σ²D²/(Kε²)}` → the bound above | Polynomial gain when both baselines are bottlenecked. Example: `L=V=D=1`, `m=K=N`, `σ=N^{-3/2}`, `ε=N^{-3}` gives `Θ(N^{3/2})` → `O(N)`. **Worse** when `V > KL`, since then `√(VD²/(Kε)) > √(LD²/ε)`. The term `√(σD/(√Kε))` can also dominate for very large `m`. | None. The baselines also apply to this class through the same variance reduction step. | None (both give expected last-iterate objective gap, with known parameters) | Needs **two gradient queries on each fresh sample**. The COLT 2021 lower bound covers single queries with uniform variance, so it is avoided by the stronger oracle, not refuted. |
| Local MixVR ([Dahan et al., arXiv 2606.01128 v1 31 May 2026, v2 30 Sep 2026, Thm 2.2](https://arxiv.org/abs/2606.01128)). Prior; covers a subclass: convex `L`-smooth samples, uniform variance σ, Lipschitz noise σ_L. | `LD²/(Kε) + σ̃D/(√K ε) + σ̃²D²/(mKε²)`, with `σ̃ = σ + σ_L D` → the bound above with `V=L` | Uniformly no worse, up to constants and an additive 1: every term is at most `max(1, matching MixVR term)`. Example with `σ_L=0`: `L=D=1`, `m=K=N`, `σ=N^{-3/2}`, `ε=N^{-3}` gives `N²` → `O(N)`. The gain comes from acceleration and from depending on σ at the optimum instead of on `σ_L D`. | Uniform variance plus per-sample smoothness → variance at the optimum plus the `V` condition (strictly broader class) | None | Same paired access, and also two synchronizations per epoch. Only one worker does local work. |
| [Novoselov–Dorn–Dvinskikh–Gasnikov, arXiv 2610.38354 v1, 28 Oct 2026, Thms 4.3, 5.1](https://arxiv.org/abs/2610.38354). Prior; interpolation only (`σ=0`). | Reuse model: `O(J·[min{L,H/K}D²/N² + HD²/(mKN)])` with `J = log(KN)`. Fresh single gradients: the gap remains open. → For `σ=0` and `V=H ≥ L`, the error after `N` rounds is `O(LD²/(K²N²) + HD²/(KN²) + HD²/(mKN))`. | Removes the factor `J` and matches their reuse lower bound up to `log²(em)` when `H ≤ KL`. | Stored, reusable samples → two points per fresh sample. Also extends to `σ>0`, which the paper does not cover. | None | Paired access is stronger than their fresh single-gradient model, so their open question remains open. |

**Reduction check.** I found no composition of known theorems that gives this bound. Minibatch analyses cannot get below `√(LD²/ε)` rounds (the parallel lower bound). Streaming SVRG ([Frostig et al., COLT 2015](https://arxiv.org/abs/1412.6606)) uses the same batch-anchor, paired-difference structure, but it is not accelerated and it needs strong convexity. A Catalyst-wrapped version is unchecked and would at least add logarithms. The new mechanism is an accelerated inner energy that pays for a batch bias reused across the whole trajectory, through a pull toward `v`. Proof ancestry: L-Katyusha's variance condition ([Qian–Qu–Richtárik](https://arxiv.org/abs/1906.01481)), VRADA, and CE-LSGD ([Patel et al., NeurIPS 2022](https://proceedings.neurips.cc/paper_files/paper/2022/hash/56bd21259e28ebdc4d7e1503733bf421-Abstract-Conference.html); nonconvex, paired queries). None of them supplies this bound.

**Search coverage (2026-12-19).** I searched arXiv, COLT, NeurIPS and ICML sources for intermittent communication, local variance reduction, and paired or reused samples. I read the statements of Local MixVR and Novoselov et al. only partly from the HTML, and could not confirm Woodworth–Srebro "Theorem 5" verbatim (the v2 main theorem is Thm 1). The result was committed on 2026-12-19 (`9e84466e`). The companion note's claims match the Lean budget.

## Conclusion

**Yes: in the paired-query model, the proved round complexity beats every checked baseline in explicit regimes.** The strongest classical baseline is the better of minibatch and single-machine accelerated SGD (Woodworth et al. 2021). With `L=V=D=1`, `m=K=N`, `σ=N^{-3/2}`, `ε=N^{-3}`:

| Method | Rounds |
|---|---|
| best of minibatch / single-machine AGD | `Θ(N^{3/2})` |
| Local MixVR (2026) | `Θ(N²)` |
| this result | `O(N)` |

On the convex smooth-sample class, the bound is never worse than Local MixVR's, apart from constants. It loses to minibatch AGD when `V > KL`.

This is not a refutation of the single-query lower bound. The gain depends on evaluating each fresh sample at two points and on the difference-variance condition. The comparison proves the gain. The search supports priority but cannot establish it, because the competing work is from 2026 and a Catalyst-wrapped streaming-SVRG baseline remains unchecked; it could at best match the rate up to logarithms.

What can be claimed: the first checked accelerated local method that provably cuts communication rounds below both minibatch and single-machine AGD, given paired stochastic gradients.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
