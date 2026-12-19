# Novelty review: TimedLocalAcceleration

[`result`](../../LongTails/Theorems/TimedLocalAcceleration.lean) proves the following for the [setup](../../LongTails/Setups/TimedPairedGradients.lean). Take a convex, L-smooth population loss on ℝᵈ with a minimizer satisfying ‖x*‖ ≤ D, and an unbiased oracle. Its noise has variance ≤ σ², and the noise difference between two points on the same sample satisfies 𝔼‖e(x,ξ)−e(c,ξ)‖² ≤ S²‖x−c‖². Under these assumptions, the [local algorithm](../../LongTails/Algorithms/TimedLocal.lean) returns its last epoch point z_R with 𝔼[f(z_R)−f*] ≤ ε within the stated deadline. Execution is star-shaped, with one leader and m helpers. A job of k single gradients costs kh seconds, a job of k fresh-sample *pairs* costs 2kh, and every bit of a finite frame (including a 64-bit header) costs b seconds.

**Simplified deadline.** Here h is the time per gradient, b the time per bit, d the dimension and m ≥ 1 the number of helpers. The proved budget is R(3Kh+2C), with C = b(dw+64) and Kh ∈ (C, C+h]. Up to universal constants, it is

  T = O( H + h·D√(L/ε) + h^{1/4}H^{3/4}·D√(S/ε) + h·σ²D²/(mε²) ),  with H = h + b(1 + d·log(2+d+(L+S)D²/ε+σ²D²/ε²)).

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Accelerated minibatch SGD ([Fradin–Richtárik–Tyurin 2025, §2.4](https://arxiv.org/abs/2509.23207), citing Lan); stated with exact vectors in time τ; we grant τ = bd | (h+bd)D√(L/ε) + hσ²D²/((m+1)ε²) → T | Up to the bit-width factor in H, never worse when S ≤ L√(H/h) and LD²/ε ≥ 1. The speedup factor is up to min{H/h, D√(L/ε), (L/S)^{1/2}(H/h)^{1/4}} when the noise term does not dominate. Example: h=L=D=σ=S=1, bd=N², m=N³, ε=N⁻³ gives N^{7/2} → N³log^{3/4}N | None: same function class (homogeneous, convex, L-smooth, variance σ²) | None (both expected gap; last iterate here) | Needs the S-moment and two evaluations of the *same* fresh sample. Worse when S ≫ L√(H/h), e.g. at b=0 the S-term hD√(S/ε) is larger than hD√(L/ε) when S > L |
| Accelerated single worker ("Accelerated Hero SGD", [Fradin et al. §2.4](https://arxiv.org/abs/2509.23207)) | h(D√(L/ε) + σ²D²/ε²) → T | Better when hσ²D²/ε² ≫ H + h^{1/4}H^{3/4}D√(S/ε) + hσ²D²/(mε²). Same example: N⁶ → N³log^{3/4}N | None | None | Same oracle caveats. Loses the additive H when σ = 0 |
| Local MixVR ([Dahan et al., arXiv 2606.01128 v1 31 May 2026, v2 30 Sep 2026, Thm 2.2](https://arxiv.org/abs/2606.01128)). Gap LD²/(KR)+σ̃D/(√K R)+σ̃D/√(MKR), σ̃=Θ(σ+SD); paired same-sample queries | Minimized over K, at 2Kh+τ seconds per round: Θ(h+τ + hLD²/ε + √(hτ)(σ+SD)D/ε + h(σ+SD)²D²/(mε²)) → T | On their class (S ≤ L) T is never worse up to constants and the bit-width factor, because h^{1/4}H^{3/4}D√(S/ε) ≤ (H + √(hH)SD²/ε)/2. Strict gains: hLD²/ε → hD√(L/ε); the √(hτ)σD/ε term disappears; S²D⁴ disappears from the statistical term. Same example: N⁴ → N³log^{3/4}N | Per-sample convex and per-sample L-smooth losses → convex population loss with mean-square noise variation S (no per-sample convexity; S may exceed L) | Both give a single output point; theirs a worker-averaged anytime iterate, ours the last epoch point | Their bound is in rounds with exact vectors; ours pays finite bits (log factor in H). Ours needs one root-only path per round, during which helpers idle |

**Reductions and mechanism.** The paired oracle evades the min-max lower bound of [Woodworth et al. 2021, Thm 1](https://arxiv.org/abs/2102.01583). Their §5.3 notes that repeated same-datum access can beat it. Distributed SVRG (Woodworth et al. 2018, quoted there as Eq. 18) needs a reusable sample pool and Lipschitz losses, neither of which is available here. The per-round rate (L/K²+S/√K)D²/R² + σD/√(mKR) mirrors accelerated proximal point with an accelerated variance-reduced inner solver, as in Catalyst/Katyusha X or similarity sliding with δ ≈ S/√K. That composition is the proof ancestry, but I found no paper carrying it out with fresh samples and a fixed bias b₀ in the pooled anchor. The companion note says Lan–Li-type inner certificates leave an additive S²D²/(βK) term. I did not check this, so whether a routine composition already gives this rate is unresolved.

**Search coverage (2026-12-19).** I read the primary text of Fradin et al. (v1), Dahan et al. (v2), Woodworth et al. 2021 (v2) and Patel's 2025 thesis (CE-LSGD is nonconvex only). I also searched for accelerated local variance-reduction and statistical-similarity work. I did not verify Katyusha X, Lan–Li 2311.02814, Kovalev et al. 2022 or arXiv 2609.21878. The note's citations agree with what I read. The repository's earlier unmerged `OracleTemplate.LocalAcceleration` (branch `agent/localsteps-f3bc`, commit 9e84466e, same day) is a round bound under an incomparable Bregman-variation assumption and is not a direct competitor. Formula derivations here are mine and were not machine-checked.

## Conclusion

**Yes: in explicit regimes, the proved elapsed time beats every checked guarantee for this oracle, including the closest prior work, Local MixVR.**

With H = h + (time to send one quantized vector):

| | elapsed time (constants dropped) |
|---|---|
| Accelerated minibatch | H·D√(L/ε) + hσ²D²/(mε²) |
| Local MixVR (per-sample convex, smooth) | H + hLD²/ε + √(hH)(σ+SD)D/ε + h(σ+SD)²D²/(mε²) |
| **This result** | H + hD√(L/ε) + h^{1/4}H^{3/4}D√(S/ε) + hσ²D²/(mε²) |

The gain over accelerated minibatch requires communication that costs more than computation (H ≫ h), S ≲ L√(H/h), and enough helpers to make the statistical term small. It loses when S is large relative to L and communication is cheap. On Local MixVR's narrower class it is never worse, up to a log bit-width factor, and is polynomially better in the deterministic and noise terms. It also drops per-sample convexity and smoothness.

What is uncertain: the advantage requires paired evaluations of a fresh sample, which is stronger than the standard oracle. No lower bound shows the S-term is necessary. An accelerated-proximal-point-plus-variance-reduction composition might reproduce the rate, but I found no published instance.

The claimable contribution is an accelerated local-step guarantee for paired-sample oracles, with an elapsed-time bound that pays for every bit. It improves Local MixVR's bound and beats both accelerated baselines when communication is expensive.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
