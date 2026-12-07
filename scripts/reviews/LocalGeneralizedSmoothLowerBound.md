# Novelty review: LocalGeneralizedSmoothLowerBound

The [theorem](../../LongTails/Theorems/LocalGeneralizedSmoothLowerBound.lean) shows a lower bound. Take any randomized algorithm that receives the **local germ** of `f` at each query, meaning `f` on a neighbourhood of the query point, which includes the value and every existing derivative. For every integer `b ≤ ⌊(√(L₀R²/ε)+L₁R)/2²⁶⌋`, there is a convex segment-(L₀,L₁)-smooth `f` with a minimizer within `R` of `x₀` on which the `b`-call output has expected gap `> ε` (or a non-integrable gap). The setup is in [LocalGeneralizedSmoothConvex](../../LongTails/Setups/LocalGeneralizedSmoothConvex.lean) and the condition `Regular` in [SegmentGeneralizedSmoothConvex](../../LongTails/Setups/SegmentGeneralizedSmoothConvex.lean). The hard family is in `Proofs/LocalOracleHardFamily.lean`. No algorithm is constructed, as is normal for a lower bound.

**Proved necessary complexity.** At least `1 + ⌊(√(L₀R²/ε)+L₁R)/2²⁶⌋` germ queries are needed, that is

  N = Ω(1 + L₁R + √(L₀R²/ε)).

The parameters are: `L₀, L₁` are the constants in `‖∇f(x)−∇f(y)‖ ≤ (L₀+L₁ sup_{[x,y]}‖∇f‖)‖x−y‖`, `R` bounds the distance from `x₀` to a minimizer, and `ε` is the target expected gap. The theorem requires `L₀,R>0`, `L₁≥0`, `0<ε≤L₀R²/16` and `d ≥ 16⌈2⁴⁴(1+L₁R+√(L₀R²/ε))⁵⌉`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repo `LongTails.Theorems.LogFreeGeneralizedSmoothLowerBound.result` ([file](../../LongTails/Theorems/LogFreeGeneralizedSmoothLowerBound.lean); commit f7a81b19, 2026-11-18, 13 days earlier) | Ω(1+L₁R+√(L₀R²/ε)) gradient calls, randomized, expected gap → Ω(1+L₁R+√(L₀R²/ε)) germ calls, randomized, expected gap | None: same order and same constant 2²⁶ | Oracle in the hardness statement: exact gradient → local germ (values, Hessians and all higher-order local information), so methods with more information are covered | None | Formal class: Hessian bound `‖D∇f‖≤L₀+L₁‖∇f‖` → the larger segment class. The old instances therefore also give a gradient-oracle bound on the new class, but the new theorem does not imply the old Hessian-class statement. Dimension requirement is 16× larger. |
| Rudomanov–Fomin–Gasnikov–Stonyakin, *Descending Everest I*, [arXiv 2610.21461](https://arxiv.org/abs/2610.21461) v2 (5 Nov 2026, preprint), Thm 4.10 | Ω(1+√(L₀R²/ε)+L₁R/√log(2+L₁R)), deterministic value+gradient → Ω(1+√(L₀R²/ε)+L₁R), randomized germ | Removes the factor √log(2+L₁R). Gain ≥ 2 once log(2+L₁R) > 4, i.e. L₁R ≳ 53 (asymptotic; constants are loose) | Same segment class (their Def. 2.1). Deterministic → randomized algorithms; value+gradient → germ | None | Polynomial dimension (degree 5) versus Everest's dimension 2n. Requires ε ≤ L₀R²/16. Most of this improvement is already in the repo theorem in row 1. |
| Diakonikolas–Guzmán, COLT 2019 ([PMLR 99](https://proceedings.mlr.press/v99/diakonikolas19c.html)): randomized local-oracle smooth lower bounds, ℓ₂ case | Ω(√(L₀R²/ε)) (high probability, L₁=0 subclass) → adds the L₁R term | Adds Ω(L₁R), which dominates when L₁R ≥ √(L₀R²/ε) | Special-case baseline: it covers only L-smooth functions (L₁=0) | None | Not checked: their exact theorem and constants (see coverage below) |

**Reduction check.** The gradient-oracle lower bound does not imply a germ-oracle bound by substitution alone. The upgrade instead follows the known robust-zero-chain pattern of Carmon–Duchi–Hinder–Sidford ([Math. Program. 184, 2020](https://arxiv.org/abs/1710.11606)): make the hidden-prefix identity hold on a neighbourhood, so that every local oracle is simulable. Here this is done by the neighbourhood lift `(B, θ) → (2B, θ/2)` and by matching values on the exterior. The hard chains (Everest I's conjugate chain and the repository's tail-ratio-entropy chain, which removes the logarithm) are inherited from row 1 and Everest I. They are proof ancestry, not new to this commit. Coding germ replies by representative injections is a modest technical extension of `FinitePrefixExpectation`.

**Coverage.** I searched on 2026-12-01: arXiv and the web for (L₀,L₁) lower bounds, Everest I v2 and II v2, Diakonikolas–Guzmán, Carmon et al., and the repository's `Theorems/*LowerBound*` files and Git history. I found no external randomized or local-oracle (L₀,L₁) lower bound. The only Everest I text I read verbatim was the introduction's statements of Thms 3.7/4.10; Section 5 came from a summary. For Diakonikolas–Guzmán I could not locate the note's "Theorem 12". The readable smooth results are high-probability bounds on ℓ_p balls (for example Table 1). That citation in the companion note is unverified and may be misnumbered. The note's statement that Everest I loses √log is consistent with the paper.

## Conclusion

**This adds no new rate; it strengthens the oracle model of a lower bound the repository proved 13 days earlier.** The closest baseline is `LogFreeGeneralizedSmoothLowerBound` (2026-11-18). It already proves the same log-free necessary budget against randomized exact-gradient methods in the same parameter and polynomial-dimension regime:

| | oracle | necessary calls |
|---|---|---|
| Everest I Thm 4.10 (external) | deterministic, value+gradient | √(L₀R²/ε) + L₁R/√log(2+L₁R) |
| LogFree (repo, Nov 18) | randomized, gradient | √(L₀R²/ε) + L₁R |
| **This theorem** | randomized, local germ | √(L₀R²/ε) + L₁R |

The new content is that the bound survives when the algorithm receives values, Hessians and every other piece of local information. Together with the companion `O(1+L₁R+√(L₀R²/ε))` gradient upper bound ([RadiusAdaptiveGeneralizedAcceleration](../../LongTails/Theorems/RadiusAdaptiveGeneralizedAcceleration.lean)), this shows that higher-order local information cannot improve the order in high dimension. The cost is a 16× larger dimension requirement.

This is a genuine but modest generalization. Making a chain robust on a neighbourhood so that it fools any local oracle is the established Carmon et al. technique. The hard chains are reused, and against the external Everest I baseline the log removal belongs to the earlier repository theorem. Priority against the literature looks plausible, since I found no randomized or local-oracle (L₀,L₁) lower bound. Some Everest I and Diakonikolas–Guzmán text was checked only through summaries.

What can be claimed is a formal extension of the tight Ω(L₁R+√(L₀R²/ε)) lower bound from randomized gradient methods to randomized local-germ methods.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
