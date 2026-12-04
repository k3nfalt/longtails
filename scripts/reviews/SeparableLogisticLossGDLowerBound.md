# Novelty assessment: `SeparableLogisticLossGDLowerBound`

[`result`](../../LongTails/Theorems/SeparableLogisticLossGDLowerBound.lean) proves the following. Take any positive constant step η chosen from the public data (n, ε, γ, R) for zero-initialized full-batch GD that stops at its first success ([setup and `gd`](../../LongTails/Setups/SeparableLogisticLossGD.lean)). Then for every budget b up to the displayed one, some dataset of n labelled points in ℝⁿ, with exact radius R and exact max-margin γ, keeps the empirical logistic loss above ε at every iterate. The dataset depends on η and b but not on any seed.

**Simplified bound.** Write c = (R/γ)², H = ε^{-1/2}, Δ = log 2 − ε, and κ = 1 for n = 3, κ = 2 for n ≥ 4. Here n is both the sample count and the dimension. The number of gradient calls GD needs satisfies

T ≥ Ω( 1 + 𝟙[n=2]·cΔ(1+log min(c,1/ε)) + 𝟙[n≥3, c≥κ(33/4+10⁻⁶), H≥3κ]·c·min{H, c(1+log max(1,H/c))} + 𝟙[n≥H]·(c−2)₊Δ·min{n, max(1,(1−2/c)₊ log(2/ε))/ε} ).

The first and third terms have reasonable constants (2⁻³⁴ and 2⁻⁴⁰). The middle term holds only with universal constants that are numerically vacuous:

- 10⁻⁹⁷ or 10⁻²¹⁵ when H² ≤ 10⁴⁵c;
- e^{−10³⁴} for the n ≥ 4 term c·min(c,H);
- exp(−10¹¹e^{2·10³¹}) when n = 3 and H² > 10⁴⁵c.

So that term is an asymptotic statement only. In one residual case, the budget also contains (log(1/(2nε))/(400n log(2²²nc)))^{n−2} when c ≥ 24(n−1)².

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Crawshaw–Liu, [COLT 2026](https://proceedings.mlr.press/v336/crawshaw26a.html) ([arXiv 2602.12471](https://arxiv.org/abs/2602.12471), Feb 2026; prior), Thm 3.10 / Lemmas 3.11–3.12 | Loss-ε lower bounds Ω(c) and Ω(n√c). The first needs η₁ ≤ η ≤ 2/ε, with η₁ = max(n, 32c log(3√c)); the second needs nε < log 2. → Ω(c·min(c,H)) for every η > 0 when n ≥ 4; Ω(cΔ(1+log min(c,1/ε))) when n = 2; Ω((c−2)Δn) when H ≤ n ≤ H² | Factor H (from c to cH) when 4 ≤ n and H ≤ c. Factor √c (from n√c to cn) when H ≤ n ≤ H². A factor 1 + log min(c,1/ε) when n = 2 | Steps restricted to η ≥ η₁ (and ≤ 2/ε) → every positive public step. Transition/classification time → hitting time of loss ≤ ε | None (deterministic GD in both; the failure is first-hitting, which is stronger than last-iterate) | Their instances work for any n in d = 2 (embeddable in any d ≥ 2); here d = n and margin/radius are exact. The cH constant is e^{−10³⁴} |
| Wen–Wen–Teng, [arXiv 2610.01459v1](https://arxiv.org/html/2610.01459v1) (1 Oct 2026; prior), Thm 1 and Cor 2 | τ_η = Θ_{n,γ}((log η)^{min(n−2,d−2)}) as η → ∞, for γ ≤ γ_n, with constants unspecified. This gives T_ε ≥ Ω_{n,γ}(log(1/ε))^{n−2} only for η ≥ max(η₀(n,γ), 1/(8ε)). → For every η: (log(1/(2nε))/(400n log(2²²nc)))^{n−2} in the residual case | Same exponent n−2; the explicit (n,c) dependence and the coverage of small η are new | Large η only → all η > 0. Implicit constants → explicit ones | None | Applies only in the residual branch and needs c ≥ 24(n−1)². Their result also gives the matching upper bound (Cor 3), which is absent here |
| Musat–Boumal, [arXiv 2610.26748v1](https://arxiv.org/abs/2610.26748) (19 Oct 2026; prior), Thm 5.2/E.1 (binary case) | For each N, large η, and some 3-point ℝ³ dataset with c ≤ 52: transition time > N. No loss-ε count. → n = 3: Ω(c·min{H, c(1+log max(1,H/c))}) for every η once c > 33/4 | Not comparable: the previous result has no ε-dependent count. This result gives an explicit c,H growth rate | Large η and transition time → every η and loss ε | None | For H² > 10⁴⁵c, the n = 3 constant is numerically vacuous |

**Upper-bound context.** The tuned constant step of Musat–Boumal (Cor 4.2) gives O(c·max(n,H)). Wu et al. ([COLT 2024](https://proceedings.mlr.press/v247/wu24b/wu24b.pdf)) gave Õ(cH). So when 4 ≤ n ≤ H ≤ c, the new Ω(cH) matches the known upper bound up to constants.

**Earlier lower bounds that do not apply.** Wu et al. 2024 (Thm 3, read only through secondary descriptions) bounds only runs whose loss is monotone. Zhang–Wu–Lin–Bartlett ([2504.04105](https://arxiv.org/abs/2504.04105)) prove Ω(min(log n, c)) for finding a separator with any first-order method.

**Constant step versus adaptive steps.** Their adaptive steps reach loss exp(−Θ(η)) after about c burn-in steps (abstract). So Ω(cH) is a limit of *constant-step* GD, not of the problem class.

**Repository precedence.** The repository has no prior competing theorem. The result entered in commit 8cc85e9c on 2026-12-04, together with the matching upper theorem [`SeparableLogisticLossGD`](../../LongTails/Theorems/SeparableLogisticLossGD.lean).

**Reduction check.** No substitution into the transition-time results gives these bounds:
- Those results fix η → ∞ or η ≥ η₁ and never bound the ε-hitting time at moderate η.
- The new mechanisms are a three-row "relay" construction controlling actual sigmoid weights at every stopping time, a Brouwer fixed-point calibration of exact margin and radius, and a padding transfer to n ≥ 4.

Crawshaw–Liu's minority-row idea is proof ancestry only.

**Search coverage (2026-12-04).** I searched arXiv, COLT/PMLR, and NeurIPS/ICLR-indexed work on large-step logistic GD.
- Read in detail: Crawshaw–Liu Thm 2.1 (verbatim); Wen–Wen–Teng Thm 1 and Cor 2–3 (verbatim); Zhang et al. Thm 2.2.
- Read only through summaries: Crawshaw–Liu Section 3, Musat–Boumal Thm 5.2, and Wu et al. 2024 Thm 3. Gong–Li ([2610.06675](https://arxiv.org/abs/2610.06675)) was seen only in snippets, which say they leave lower bounds to future work.
- Not checked: preprints after October 2026.

**Companion note.** It is consistent with the Lean statement and discloses the tiny constants. Its "Θ(cH)" and "Θ(c²log(H/c))" are true only in the formal universal-constant sense.

## Conclusion

**Yes. For constant-step GD on separable logistic regression, this is the first loss-ε lower bound I found that holds for every step size, and it matches the best known upper bound in a main regime.**

The strongest prior lower bound (Crawshaw–Liu, COLT 2026) covers only large steps η ≥ η₁ and gives Ω(c) or Ω(n√c). The fastest constant-step upper bound (Musat–Boumal; Wu et al.) is O(c·max(n,H)). The new theorem closes that gap when 4 ≤ n ≤ H ≤ c:

| | prior lower | new lower | known upper |
|---|---|---|---|
| 4 ≤ n ≤ H ≤ c | Ω(c), for some η only | Ω(cH), every η | O(cH) |
| H ≤ n ≤ H² | Ω(n√c) | Ω(cn) | O(cn) |

It also gives an explicit c,H rate for three samples. For two samples it adds a logarithmic factor showing that Crawshaw–Liu's log factor is necessary.

The limits are real. This is a lower bound for one popular method, not for the problem: adaptive-step GD needs roughly c steps. The cH constants are astronomically small, so the result is purely asymptotic. Gaps remain for fixed n ≥ 4 at very small ε.

The comparison establishes the gain. Priority is fairly but not fully secure, because three closely related preprints appeared in October 2026 and some theorem statements were read only through summaries. The contribution that can be claimed is this: for every public constant step, worst-case datasets force Ω(cH) calls in the 4 ≤ n ≤ H ≤ c regime, so large-step acceleration is tight for constant-step GD there.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
