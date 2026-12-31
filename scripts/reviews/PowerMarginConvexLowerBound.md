# Novelty assessment: PowerMarginConvexLowerBound

[`result`](../../LongTails/Theorems/PowerMarginConvexLowerBound.lean) is a lower bound (`NonConvergence`): for every valid parameter tuple and every randomized adaptive algorithm that queries pairs in the unit ball of ℝ^d (d ≥ 1) and returns any feasible point, some convex G‑Lipschitz objective and some admissible one‑bit comparison oracle keep the expected objective gap above ε at every call count below the budget. The [setup](../../LongTails/Setups/PowerMarginConvex.lean) lets the bit have signed mean ψ(f(x)−f(y)) with antisymmetric margin ≥ κt^β on (0,ρ] and angular increment ≤ K|t|^β on |t| ≤ z₀, 0<β<2; there is no algorithm restriction and no algorithm module (hard instances live in `LongTails/Proofs/PowerMargin*.lean`).

**Proved necessary number of comparisons.** Let b = min(β,1), A = min{G/5, ρ/6, (2κ)^(−1/β)/6}. For 8ε ≤ A, with universal constants suppressed (they are as small as 2^−119 … 2^−1304):

N = Ω( max{ d^(1+b)/(κ²ε^(2β)) · min{(A/ε)^(4b−2β), d^(1−β/(2b))},
 (b·d/log 8d)^(1+b/2) · min{d,(A/ε)²}^(1−β/2) / (κε^β),
 d^(1+b) · min{d, A/ε}^(1−2β) / (κ²ε^(2β) log^b 8d),
 [½≤β<1] min{d², d^(1+β)A² / (κ²ε^(2+2β) log^29 8d)},
 [β<½] d^(1+β) · min{d,(A/ε)²}^(1−β) / (κ²ε^(2β) · (β^−1 log(8d/(κ·min{ε√d, A}^β)))^96) } ).

For A/8 < ε < G the threshold is Ω(d^(1+b)·min{1−ε/G, A/G}^6); for ε ≥ G it is 0 (the origin already succeeds). K and z₀ do not appear. At fixed G, κ, ρ and small ε the first term reads min{d^(1+b)ε^(−4b), d^(3/2+β)ε^(−2β)} for β ≤ 1 and min{d²ε^(−4), d^(3−β/2)ε^(−2β)} for β ≥ 1.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Jamieson–Nowak–Recht, [NeurIPS 2012 / arXiv 1209.2434](https://arxiv.org/abs/1209.2434), Thm 1 (prior; comparison bit correct w.p. ≥ ½+min{δ₀, μ\|Δ\|^β}, their κ = β+1; hard instances are quadratics, a subclass of the present class for compatible link constants) | Ω(d·ε^(−2β)), d ≥ 8, constants in μ, τ not explicit → Ω(d^(1+b)ε^(−2β)·min{ε^(−(4b−2β)), d^(1−β/(2b))}/κ²) and the further terms above | Factor d^b·min{(A/ε)^(4b−2β), d^(1−β/(2b))} ≥ d^b for all 0<β<2 and 8ε ≤ A; same ε‑exponent 2β at fixed d | None as a class: JNR's bound also holds for strongly convex smooth objectives | None (both expected gap, any output) | New hard instances are nonsmooth and not strongly convex, so nothing is added on JNR's subclass |
| Rajaraman–Han, [arXiv 2607.18652v3](https://arxiv.org/abs/2607.18652v3) (v1 21 Jul 2026), Thm 1.1 (prior; **β = 1 only, via reduction**: 1‑Lipschitz convex, N(0,1) noisy values, d large; two values simulate one probit comparison) | Ω(min{d^(5/2)/ε², d²/ε⁴}) comparisons for probit‑compatible (κ,ρ,K) → at β=1: Ω(min{d^(5/2)/(κ²ε²), d²A²/(κ²ε⁴)}) | None: same order at β = 1. For β ≠ 1 not comparable: Gaussian values cannot simulate a bit with bias κ\|t\|^β | Gaussian values → Bernoulli comparisons with prescribed power response; β=1 → every β∈(0,2); "d sufficiently large" → every d ≥ 1; explicit κ, G, ρ | None | Astronomically small constants versus RH's unspecified ones; no regret statement |
| Zhang–Zhang–Qi–Lin, [arXiv 2607.16558v2](https://arxiv.org/abs/2607.16558v2) (v1 18 Jul 2026), Thm 6 (prior; exact values, success prob. ≥ ½; **via reduction**: two exact values plus a private coin simulate any link, Markov converts expected gap) | Ω(d·min{d,(G/ε)²}/log min{d,(G/ε)²}) for every β, no dependence on κ or β → the bound above | Adds the noise cost: e.g. β<½ gives extra factor (d/min{d,(A/ε)²})^β/(κ²ε^(2β)) up to log^96; for ½≤β<1 and d^(1−β) ≥ ε^(−2−2β), d·ε^(−2) → d^(1+β)ε^(−2−2β)/log^29 | None (reduction covers the same class) | None | Wins only once polynomial factors beat 2^1000‑type constants and high log powers; not uniform as β→0 |

Also checked: Kovalev–Stonyakin–Gasnikov, [arXiv 2611.19611v2](https://arxiv.org/abs/2611.19611v2) Thm 4 (prior, exactly linear link) gives Ω(d²/(λ²ε²)), weaker at β=1 than the Rajaraman–Han reduction. Repository lower bounds [`FlatPreferenceConvexLowerBound.result`](../../LongTails/Theorems/FlatPreferenceConvexLowerBound.lean) (2026‑12‑01, integer orders q ≥ 2, disjoint from β<2) and [`SphericalPreferenceLowerBound.result`](../../LongTails/Theorems/SphericalPreferenceLowerBound.lean) (2026‑11‑19, linear utilities, d/ε²) do not cover this setup. The paired [`PowerMarginConvexUpperBound.result`](../../LongTails/Theorems/PowerMarginConvexUpperBound.lean) (same commit) gives Õ(d^(1+β)ε^(−2−2β)) for β ≤ 1 and Õ(min{d^(2β)ε^(−4β), d²ε^(−4)+dε^(−8)}) for β>1, plus Õ(d^(7+12β)ε^(−2β)); the pair matches up to logs only for 1≤β<2 with d ≳ ε^(−4) and for ½≤β<1 with d^(1−β) ≥ ε^(−2−2β). Gaps remain: a factor ε^(−2β) for β<½, d^(3/2+β) versus d^(7+12β) at fixed d, and all G, K, ρ, z₀ dependence.

**Reduction check.** At β=1 the d,ε dependence follows from Rajaraman–Han by probit simulation and rescaling. For β≠1 I found no reduction: the first term has the shape one expects from re‑running their hidden‑matrix tube with a Hölder (β<1) or locally Lipschitz (β>1) link, but that requires a new Bernoulli proof; the terms for β<1 (random‑field tube, noisy adaptive maxima of Zhang et al.'s linear pieces with a quadratic charge) are not in either source. Proof ancestry: Rajaraman–Han supply the tube idea, Zhang et al. the max‑of‑random‑linear‑pieces family.

**Search coverage (2026‑12‑31 UTC).** Read theorem statements of the four papers above (Rajaraman–Han Sections 2–4 and Zhang et al. proofs only via truncated HTML); searched arXiv/proceedings for comparison, dueling and Tsybakov‑noise lower bounds, finding only d·ε^(−2β)‑type or linear‑link bounds; Saha–Koren–Mansour (ICML 2025) not re‑read. The companion note's citations agree with what I checked, and it concedes the β=1 precedent; its "matching" claims hold only in the regimes stated above. Introduced in commit f5360701 (2026‑12‑31); no later competing work exists yet. I did not build the 370 `PowerMargin*` proof modules or run the axiom audit (a text search found no `sorry`).

**Conclusion**

**Yes for β ≠ 1: the necessary number of noisy comparisons is polynomially larger than any earlier bound I could find; at β = 1 it is already known.**

The strongest earlier bounds are Jamieson–Nowak–Recht's Ω(d·ε^(−2β)) for power‑noise comparisons, the exact‑value bound Ω̃(d·min{d,ε^(−2)}) of Zhang et al. transferred by simulation, and, for β=1 only, Rajaraman–Han's noisy‑value bound. At fixed link and Lipschitz constants:

| | before | this theorem |
|---|---|---|
| β = 1 | min{d^(5/2)ε^(−2), d²ε^(−4)} | same |
| 1<β<2 | max{d·ε^(−2β), d·min{d,ε^(−2)}} | min{d²ε^(−4), d^(3−β/2)ε^(−2β)} |
| ½≤β<1, d^(1−β) ≥ ε^(−2−2β) | d·ε^(−2) | d^(1+β)ε^(−2−2β) up to logs |

For example, β=3/4 and d=ε^(−14) raise the requirement from about ε^(−16) to ε^(−28), which the paired upper bound attains up to logarithms. The comparison proves this gain; the literature search only fails to find a competitor, and the result is hours old.

The limits are real. The β=1 case is a corollary of Rajaraman–Han, and the leading term for β≠1 has the form their tube construction suggests, though no black‑box reduction exists. Tightness holds only in very high dimension for β ≥ ½, constants make the bound asymptotic only, and I did not rebuild the proof.

What can be claimed: the first dimension‑sharp lower bounds for convex optimization from power‑margin comparisons with β≠1, tight up to logs in high‑dimensional regimes for ½≤β<2.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
