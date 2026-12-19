# Novelty assessment: StochasticFullHessianSospLowerBound

[`result`](../../LongTails/Theorems/StochasticFullHessianSospLowerBound.lean) is a lower bound, so it has no algorithm file. It is stated in the setup [`StochasticFullHessianSosp`](../../LongTails/Setups/StochasticFullHessianSosp.lean), and its hard instances are built in `Proofs/Curvature*.lean`. The setup puts no restriction on the algorithm. The theorem says: every randomized algorithm that makes fewer than the stated number of joint calls fails, with probability more than `δ`, to output a point `x` with `‖∇f(x)‖ ≤ ε` and `∇²f(x) ⪰ −√(ρε) I`. The hard instance may depend on the algorithm and the call cap, but not on the seed. Each call returns the jet `(F, ∇F, ∇²F)(x, ξ)` of one C² random loss, drawn fresh and IID. The jet is unbiased, with gradient variance `≤ σ²` and operator-norm Hessian second moment `≤ τ²`.

**Bound.** With universal constants suppressed:

`N_required = Ω( Δ · min{ σ²√ρ/ε^{7/2}, τ²/(√ρ ε^{5/2}) } · log d )`.

The exact proved budget is `⌊D b² log d / 2^780⌋ + 1`, where `D = Δ√ρ/ε^{3/2}`, `A = σ/ε`, `H = τ/√(ρε)` and `b = min(A, H)`. The parameters are:
- `Δ`: the gap `f(0) − inf f`;
- `L`, `ρ`: the gradient and Hessian Lipschitz constants;
- `d`: the dimension;
- `δ`: the failure probability.

The bound holds when `δ ≤ 1/2`, `L ≥ 2^130√(ρε)`, `D ≥ 2^389`, `b ≥ 2^191` and `d ≥ D⁵b³`. This regime is nonempty: take `ρ = ε = 1`, `L = 2^130`, `σ = τ = b`, `Δ = D`, and `d = ⌈D⁵b³⌉`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Arjevani–Carmon–Duchi–Foster–Sekhari–Sridharan, [COLT 2020, arXiv:2006.13476](https://arxiv.org/abs/2006.13476), Thms 3 and 6, eq. (14) (prior) | `Ω(Δσ·min{σ√ρ/ε^{7/2}, τ/ε³} + Δτ²/(√ρε^{5/2}))` (using `L ≥ √(ρε)`), i.e. `Ω(D·A·min(A,H) + DH²)` → `Ω(D·min(A,H)²·log d)` | Gain factor `min(A,H)² log d / (A·min(A,H) + H²)`. This is `Θ(log d)` when `σ√ρ = Θ(τ√ε)`. A gain survives iff `σ√ρ/(τ√ε) ≪ log d` and `τ²ε/(ρσ²) ≪ log d`. Otherwise the result is **worse**, e.g. when `σ√ρ ≫ τ√ε·log d`. | Zero-respecting algorithms (proved formally; extension only claimed in footnote 3) → all randomized algorithms. Separately specified estimators → one common random loss. | None (both use constant success probability). | Dimension-free and valid in dimension `Θ(D)`. The new result needs `d ≥ D⁵b³` and huge constants. Its hard oracle's Hessian deviations reach order `b·τ` (rare multiplier `B ≈ b²/2^380`). |
| Wu et al., [arXiv:2609.28238 v2](https://arxiv.org/abs/2609.28238) (19 Oct 2026, preprint), Thm 3.4 / Thm F.2, (F.9)–(F.11) (prior) | `Ω(DH² / log²(D(1+H²)))`. Applies only if `H·√log(D(1+H²)) ≤ c·A`, `γ√log ≤ cτ` (with `γ = √(ρε)`), and further (F.10) conditions. → `Ω(DH² log d)` where both apply | Factor `log d · log²(D(1+H²))`, in the overlap `H√log(·) ≲ A ≲ H log d` | Their class requires a.s.-bounded Hessian noise and bounded value variance. The new hard instances lie outside that class, so this lower bound does **not** cover it. In the new class, Wu's bound needs `A ≳ H√log`; the new bound also covers `A ≈ H`. | None | For a.s.-bounded Hessian noise, a `log d` lower bound remains open. Wu also gives a common-loss first-order term, which this result lacks. |

**Upper-bound gap.** ACDFSS Thm 5 gives `Õ(DAH + DH²)` with full stochastic Hessians. Their Õ hides `log d` factors, and I did not verify the exact power. The note sketches a robust batched cubic method costing `O(D[A² log(D/δ) + H² log(dD/δ)])`. That sketch is unformalized, and I checked it only for plausibility. If it is correct, the lower bound is tight up to constants when `A ≍ H` and `log(1/δ) = O(log d)`. Elsewhere the gap is polynomial in `A/H` or `H/A`.

**Reduction check and proof ancestry.** I found no standard route to the product `D·b²·log d`:
- Rescaling the ACDFSS saddle chain gives only `DH²`.
- A single-saddle Fano argument over `d` hidden directions gives only `H² log d`.
- Combining them needs a direct-sum argument against adaptive, non-zero-respecting algorithms with full jet replies.

The proof supplies such an argument. It hides each stage's label behind a single sign that is only revealed by rare nonzero draws, and it counts the bits revealed. Proof ancestry:
- Carmon et al. and ACDFSS supply the saddle chains.
- Simchowitz–El Alaoui–Recht ([STOC 2018](https://arxiv.org/abs/1804.01221)) give `log d` lower bounds for deterministic matrix-vector queries. They are related, but a full-Hessian oracle defeats that construction.
- The repository's [`VarianceOnlySospLowerBound`](../../LongTails/Theorems/VarianceOnlySospLowerBound.lean) (2026-11) uses gradient-only oracles, so it is not a baseline. It supplies the escape-chain geometry.

**Search coverage.** I searched on 2026-12-19 across arXiv and COLT/PMLR, plus web searches for dimension-dependent lower bounds with stochastic Hessians. Wu et al. [arXiv:2610.22208](https://arxiv.org/abs/2610.22208) concerns deterministic gradient/Hessian tradeoffs and stationarity only, so it is not applicable. Caveats:
- For ACDFSS, I read the oracle definitions verbatim. Thms 3–6 and Appendix F (65)–(67) I read only through extracted summaries.
- For Wu et al. 2609.28238, I read Thm 3.4 and (F.9)–(F.11) verbatim.
- The result was introduced in commit `ed0523a7` (2026-12-19), after both Wu et al. preprints.
- The companion note agrees with these sources, but it does not emphasize that its witnesses violate Wu's bounded-noise assumption.

**Conclusion**

**Yes, but the gain is only logarithmic: the lower bound gains a `log d` factor when gradient and Hessian noise are nearly balanced.** The strongest prior bounds are:
- ACDFSS (COLT 2020): dimension-free, and formally proved only for zero-respecting algorithms;
- Wu et al. (2026 preprint): randomized algorithms with a common loss, but it loses `log²` and assumes `A ≳ H√log`.

| | Necessary joint calls |
|---|---|
| ACDFSS | `Ω(D·A·min(A,H) + DH²)` |
| Wu et al. (bounded noise) | `Ω(DH²/log²(D(1+H²)))` |
| This result | `Ω(D·min(A,H)²·log d)`, for `d ≥ D⁵b³` |

The comparison proves a gain only when `max{σ√ρ/(τ√ε), τ²ε/(ρσ²)} ≪ log d`. Under the note's unformalized upper bound, the result is then tight up to constants. When the noise levels are imbalanced, the bound falls below ACDFSS's, because it has no `DAH` term.

The gain is modest for concrete reasons:
- It is only a logarithmic factor, and since `d ≥ D⁵b³`, `log d` is at least of order `log(Db)`.
- It needs astronomically large constants.
- The witnesses use rare, large Hessian deviations. Whether `log d` is necessary under almost-surely bounded noise is still open.

My search found no earlier `log d` lower bound for full stochastic Hessians, but that does not establish priority. What can be claimed is the first lower bound I found showing that a full stochastic-Hessian oracle must pay `log d` at every saddle, in a balanced, high-dimensional, second-moment-only regime.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
