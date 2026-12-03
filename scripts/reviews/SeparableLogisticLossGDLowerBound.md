# Novelty assessment: SeparableLogisticLossGDLowerBound

[`OracleTemplate.SeparableLogisticLossGDLowerBound.result`](../../LongTails/Theorems/SeparableLogisticLossGDLowerBound.lean) proves `NonConvergence` for full-batch GD started at zero with **any** constant step η>0 ([setup](../../LongTails/Setups/SeparableLogisticLossGDBelowInitial.lean), [GD family](../../LongTails/Setups/SeparableLogisticLossGD.lean)). On n separable points in ℝⁿ with exact radius R and margin γ, and for every 0<ε<log 2 and every b ≤ budget, there is an η-dependent dataset whose iterate after b exact-gradient/success-bit calls has empirical logistic loss >ε.

**Simplified necessary call count.** Write c=R²/γ², H=ε^{-1/2} and L=1+log H. The calls needed exceed universal-constant multiples of the maximum of the following terms. Each term counts only when its condition holds.

- c·min{n, log(1/(16ε))/ε}, if n≥512, ε≤1/512 and γ≤R/8.
- c(log 2−ε), if n≥2 and γ≤R/8.
- n(1−2γ²/R²), if nε<log 2 and 2γ²≤R².
- cH, if n≤H and 128L²≤n, plus one of the following:
  - c≥2⁷⁶L³ and H≥2¹⁰²⁴c²;
  - c≥2⁸⁰⁰L³ and H≥2⁴⁰⁹⁶c^{15/28};
  - 256L²≤n, 2⁴⁰⁹⁶≤H≤c and 2⁶⁴log c≤H^{3/4}.
- (m−1)^{n−2}, if 24(n−1)²≤c and c≥64, where m≈log(1/(2nε))/(400(n−1)log(2²²(n−1)c)).
- ⌊c/256⌋⁴, if 10 divides n, γ≤2⁻¹²⁸R and ε≤(γ/R)¹⁷/65536.

The constants in the cH term are 2⁻⁴⁴⁰ to 2⁻¹⁸⁰⁰⁰, so that term is purely asymptotic. The library's matching upper bound ([`SeparableLogisticLossGD.result`](../../LongTails/Theorems/SeparableLogisticLossGD.lean), same commit) is O(c·min{max(n,H), log(2/ε)/ε}) plus finite-sample branches. The two bounds therefore give Θ(c·min{n, log(1/ε)/ε}) when n²ε≥1, n≥512, ε≤1/512 and γ≤R/8.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105](https://arxiv.org/abs/2504.04105) (2025), Thm 3.2: holds for any first-order batch method, so it covers GD at every η. I did not read the statement verbatim. | Ω(min{c, log n}) calls to find a separator (implied by loss ≤ε<log 2/n) → Ω(c·min{n, log(1/ε)/ε}) | Larger by a factor of at least min{n, log(1/ε)/ε} when c≤log n. When c>log n the previous bound is only log n. | Problem-class bound → bound for one method only. The two classes are nested; the new bound covers less. | None | Applies to constant-step GD from 0 only. Their adaptive GD reaches loss ε in O(c) steps (Thm 2.1, averaged iterate), so the new bound separates the two step rules. |
| Wu–Bartlett–Telgarsky–Yu, [COLT 2024](https://proceedings.mlr.press/v247/wu24b.html), Thm 3 | Applies only to η keeping the loss monotone, on a fixed 2-point set with γ<0.1. It gives Ω(c₀(γ)/ε), with c₀ unspecified. → every η>0, explicit in c and n | Covers every step size. The c and n dependence is explicit. | Monotone-step restriction → all η>0 | None | The hard set depends on η. Monotone runs keep their 1/ε dependence; the new term grows only like log(1/ε)/ε. |
| Crawshaw–Liu, [COLT 2026](https://proceedings.mlr.press/v336/crawshaw26a.html) ([arXiv v2](https://arxiv.org/abs/2602.12471), Jun 2026), Thm 3.10. I did not fully read its statement verbatim. | Requires d=2 and η≥max{n, 32c·log(3/γ)}. It lower-bounds the time to F≤1/(8η) by Ω(√c·n+c), with R=1. → Ω(cn) at a fixed accuracy ε≥n⁻², for every η | Factor about √c in the n-term, but in a different metric and dimension | Large η and threshold 1/(8η) → every η and a fixed ε | Transition time → accuracy at a fixed ε | Needs ≥3 dimensions. Their d=2 upper bound O(n/γ+…) shows planar data is cheaper. |
| Wen–Wen–Teng, [arXiv 2610.01459v1](https://arxiv.org/abs/2610.01459) (1 Oct 2026), Thm 1/Cor 2 | Requires γ≤γₙ and η→∞. Gives Ω_{n,γ}((log η)^{min(n,d)−2}) for the transition time, with constants depending on n and γ. → (m−1)^{n−2} at a fixed ε for every η, with explicit constants | Same exponent n−2, now with explicit dependence on n and c | Asymptotic in η → every η, any fixed ε | Transition time → accuracy | Needs 24(n−1)²γ²≤R². The constants are poor. |

**Reduction check.** Transition-time bounds do not imply this result, because η may be chosen after seeing ε, so the targets 1/(8η) and ε are unrelated. The n(1−2γ²/R²) and c(log 2−ε) terms follow from routine two-row-type arguments; Tyurin's [AAAI 2025](https://arxiv.org/abs/2412.08424) Thm 5.1 gives Ω(n), but only in the limit η→∞. The c·min{n, log(1/ε)/ε} and cH terms rely on new mechanisms: a rare group in three dimensions combined with a persistent three-step majority oscillation, and relay-chain constructions realized exactly from zero. Their proof ancestry is the minority-group example of Crawshaw–Liu and the transition-time constructions of Wen et al. I did not run a build or comparator check; a grep found no `sorry` or `axiom` in the `SeparableLogistic*` proof modules.

**Search coverage.** On 2026-12-03 I searched arXiv, COLT/PMLR and AAAI for lower bounds on constant-step and large-step GD for logistic loss. I read Musat–Boumal [2610.26748v1](https://arxiv.org/abs/2610.26748) (19 Oct 2026): it has no lower bound valid for every η, and its Thm 5.2 is only a nonuniformity example. Gong–Li [2610.06675](https://arxiv.org/abs/2610.06675) states that it proves no lower bounds. Crawshaw–Woodworth–Liu [2506.13974](https://arxiv.org/abs/2506.13974) list a lower bound for GD on logistic regression as open; I did not read that paper's precise wording. Parts of the Zhang et al. and Crawshaw–Liu statements came only from summaries. The theorem was introduced on 2026-12-03 (commit `0498cb6c`), and all the cited works predate it. I found no later competing work. The companion note's citations match what I checked.

## Conclusion

**Yes: this is a new worst-case lower bound for constant-step GD at every step size, and it is tight in the many-sample regime.** It does not improve the problem-class complexity; it shows what one popular method cannot do.

Previous lower bounds covered only monotone runs, transition times at large η, the η→∞ perceptron limit, or planar data. Here a lower bound for every η>0 at a fixed accuracy matches the upper bound proved in the same commit:

| regime | constant-step GD (this + companion) | adaptive-step GD (Zhang et al.) |
|---|---|---|
| n≥512, n²ε≥1, ε≤1/512, γ≤R/8 | Θ((R²/γ²)·min{n, log(1/ε)/ε}) | O(R²/γ²) (averaged iterate) |

So constant-step GD is slower than adaptive-step GD by a factor of order min{n, log(1/ε)/ε} in the stated regime. The lower bound is restricted to zero initialization and exact gradients, and it uses hard datasets that depend on η.

Weaknesses: below ε=n⁻² the cH matching holds only for astronomically small ε, with constants as small as 2⁻¹⁸⁰⁰⁰. Between these ranges the gap is a factor of up to H/n. The finite-sample term reproduces the Wen et al. exponent rather than improving it.

The contribution that can be claimed is the first explicit, every-step-size lower bound for constant-step GD on separable logistic loss. It establishes the joint Θ(c·min{n, log(1/ε)/ε}) rate for n²ε≥1 and quantifies its separation from adaptive GD. Priority rests on a search, not on proof.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
