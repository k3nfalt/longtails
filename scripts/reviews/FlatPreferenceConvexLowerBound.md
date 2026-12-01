# Novelty assessment: FlatPreferenceConvexLowerBound

[`result`](../../LongTails/Theorems/FlatPreferenceConvexLowerBound.lean) proves the following. Fix any randomized adaptive algorithm and any query budget up to the stated one. Then some convex, G‑Lipschitz objective on the unit ball of ℝ^d, together with a comparison oracle, makes the returned point miss ε‑accuracy with probability greater than δ. The oracle returns one Bernoulli sign per pair of points, with mean ψ(f(x)−f(y)), and ψ lies between c·φ_q and C·φ_q, where φ_q(t)=t|t|^{q−1}. See the [setup](../../LongTails/Setups/FlatPreferenceConvexHard.lean) and the [hard instance](../../LongTails/Proofs/PreferenceLinearFamily.lean). This is a lower bound, so no algorithm module is involved.

**Proved necessary budget** (comparisons; q=k+1≥2 is the response order near a tie, c the lower response coefficient, d the dimension, ε the accuracy, δ the failure probability):

  N ≥ ⌊(d/(96 q ε²))^q · log(1/δ)/(32 c²)⌋ = Ω((d/(96qε²))^q · log(1/δ)/c²),

valid when 2ε ≤ G, c(4ε)^q ≤ 1/2, 0<δ≤1/4 (and c r^q≤1, c≤C). The parameters G, C and r do not appear. Because c(4ε)^q≤1/2, the budget is at least (d/(6q))^q·log(1/δ)/8, so it is nontrivial once d ≳ 6q.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Jamieson–Nowak–Recht, [NeurIPS 2012](https://proceedings.neurips.cc/paper_files/paper/2012/file/e6d8545daa42d5ced125a4bf747b3688-Paper.pdf), Thm 1 (prior; comparison oracle with P(correct) ≥ ½+min(δ₀, μ\|Δ\|^{κ−1}), κ=q+1) | Ω(d·ε^{−2q}) for expected error, with constants depending on τ, L, B, μ that are not made explicit → Ω((d/(96qε²))^q log(1/δ)/c²) | Dimension factor d → d^q/(96q)^q, a gain of order (d/96q)^{q−1} when d ≫ 96q. The confidence factor log(1/δ) is new. | None as a class. JNR's hard instances are strongly convex and smooth (a subclass), so their bound applies more broadly. | Expected error → error > ε with probability > δ for one returned point | The new bound does not apply to strongly convex classes, because its hard instances are linear. Constants carry (96q)^{−q}. Requires c(4ε)^q≤½. |
| Rajaraman–Han–Jiao–Ramchandran, [arXiv 2302.06025v3](https://arxiv.org/abs/2302.06025v3) / Ann. Statist. 52(6), 2024, Thm 2 (= weak Thm 8), Example 1 (prior; **related model only**: Gaussian N(0,1) noise, f(⟨θ,a⟩) with f(1)=1, θ on the sphere) | Burn-in Ω̃(d^p) for f=x^p (the lower limit √(c log T/d) costs log factors), reaching constant correlation with constant probability → the result above | Not comparable formally. The statement fixes the amplitude and uses Gaussian noise. A heuristic rescaling to amplitude c(4ε)^q gives the same d^q/(c²ε^{2q}) shape. | Gaussian real-valued rewards → Bernoulli pairwise comparisons from a convex-optimization oracle | Constant probability → explicit log(1/δ). No log T loss. | Exponent unchanged from the heuristic rescaling. The new bound is only for the linear-family/odd-link geometry. |
| Huang et al., [arXiv 2107.04518v1](https://arxiv.org/abs/2107.04518) Thm 3.24 (NeurIPS 2021; the companion note cites it as 3.19) (prior; **different class**: ∏ᵢθᵢᵀa with distinct sparse factors, Gaussian noise) | Ω(d^p/‖θ‖^{2p}) to reach ¾ of the optimal reward → the result above | Not comparable. Same dimension and amplitude exponents in a different model. | Their hard instances use distinct coordinate factors and do not cover symmetric ⟨v,a⟩^q → symmetric linear objective under comparisons | Constant fraction of optimal reward, constant probability → ε-gap with log(1/δ) | None beyond the model change |

**Standard-reduction check.** For the hard family f_v(x)=2ε⟨x,v⟩, a comparison reply depends only on a=(x−y)/2, with mean ½(1+c(4ε)^q φ_q(⟨a,v⟩)). Meeting ε‑accuracy is exactly the condition ⟨x,−v⟩≥½. So the result is the ridge-bandit "burn-in" problem with link x^q, signal amplitude c(4ε)^q and Bernoulli noise. That is the known mechanism, and the d^q exponent is expected. Rajaraman et al. Thm 8 does not cover it verbatim, though: it fixes f(1)=1 with N(0,1) noise, loses log T factors and has no δ. Getting there requires amplitude scaling, a Bernoulli KL bound and a confidence argument.

What the formalization adds in technique:
- a Rademacher moment bound for hypercube signs, in [PreferenceSignMoments](../../LongTails/Proofs/PreferenceSignMoments.lean);
- a log(1+(e^η−1)P) transcript-tree inequality that yields log(1/δ) without the log-T loss, in [PreferenceTranscriptBound](../../LongTails/Proofs/PreferenceTranscriptBound.lean).

These are careful but standard-type tools. The same-commit companion [upper bound](../../LongTails/Theorems/FlatPreferenceConvexUpperBound.lean) has the same d^q ε^{−2q} c^{−2} log(1/δ) shape for fixed q≥3, bounded C/c and bounded G/r. That match holds only up to constants exponential in q, such as 2^{60q}, a factor (max(1,2G/r))^{2q+1}, and an extra log d at q=2. The lower bound captures no G, C or r dependence. Repository precursors such as [`SphericalPreferenceLowerBound.result`](../../LongTails/Theorems/SphericalPreferenceLowerBound.lean) (2026‑11‑19; linear response, d(BR/ε)²) and [`LocalReferenceDuelingLowerBound.result`](../../LongTails/Theorems/LocalReferenceDuelingLowerBound.lean) (strongly convex) cover other regimes.

**Search coverage (2026‑12‑01).** I read the theorem statements in JNR 2012, Rajaraman et al. v3, Huang et al. v1 and Rajaraman–Han 2026 ([2602.17876](https://arxiv.org/abs/2602.17876), which has SGD upper bounds only). I found Saha–Koren–Mansour ([ICML 2025](https://proceedings.mlr.press/v267/saha25a.html)) only through the abstract and summaries, which report upper bounds only. I did not verify Kovalev et al. (Nov 2026) or the Huang et al. NeurIPS numbering. The companion note's citations are consistent with what I checked. It does mention the ridge-bandit and Huang results, but it understates that the ridge burn-in criterion is exactly this accuracy condition. The result was introduced in commit d343da85 on 2026‑12‑01.

**Conclusion**

**It strengthens the dimension dependence over the classical comparison lower bound, but by transposing an already-known ridge-bandit mechanism rather than through a new phenomenon.**

Against Jamieson–Nowak–Recht (2012), the strongest end-to-end comparison-oracle lower bound for convex optimization:

  Ω(d·ε^{−2q}) (expected error) → Ω((d/(96q ε²))^q · log(1/δ)/c²) (probability δ),

a polynomial gain of (d/96q)^{q−1} when d ≫ q, for Lipschitz convex objectives on the unit ball. JNR's hard instances, however, are strongly convex, a class the new bound does not reach.

On the hard family, the problem is exactly the burn-in phase of a ridge bandit with link x^q. Rajaraman et al. (Ann. Statist. 2024) already prove an Ω̃(d^q) burn-in cost there, in a normalized Gaussian model. What is genuinely added is the transfer to Bernoulli comparisons with amplitude c(4ε)^q, explicit constants without log‑T loss, and the log(1/δ) confidence factor. Together with the paired upper bound, this pins the order for fixed q, bounded C/c and bounded G/r.

The claimable contribution: the first explicit high-confidence d^q ε^{−2q} c^{−2} log(1/δ) lower bound for convex optimization with flat pairwise comparisons. It is a meaningful but largely expected adaptation of known ridge-bandit lower bounds.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
