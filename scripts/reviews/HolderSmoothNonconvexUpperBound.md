# Novelty assessment: HolderSmoothNonconvexUpperBound

[`result`](../../LongTails/Theorems/HolderSmoothNonconvexUpperBound.lean) shows the following on the [HolderSmoothNonconvex](../../LongTails/Setups/HolderSmoothNonconvex.lean) setup. Take any `f : ℝ^d → ℝ` with an `(H,ν)`-Hölder gradient, `0<ν≤1`, and `f(x⁰) − inf f ≤ Δ`. Fixed-step gradient descent ([HolderGd](../../LongTails/Algorithms/HolderGd.lean)) uses the step `η = (ε^{1−ν}/(2H))^{1/ν}` and freezes once `‖∇f‖ ≤ ε`. It returns a last iterate with `‖∇f(x̂)‖ ≤ ε` deterministically after

`N = ⌊2Δ(2H)^{1/ν} ε^{−(1+ν)/ν}⌋ + 1 = O(1 + Δ(2H)^{1/ν} ε^{−(1+ν)/ν})`

exact value-and-gradient queries. Only the gradients are used. The parameters are:

- `H`: the Hölder constant.
- `ν`: the Hölder exponent.
- `Δ`: the bound on the initial gap.
- `ε`: the target gradient-norm accuracy.

The bound holds in every dimension, including the boundary case `Δ = 0`, where `N = 1`. The step size requires `H`, `ν` and `ε`; it does not use `Δ`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Standard reduction: Nesterov, *Universal gradient methods*, Math. Program. 152 (2015), Lemma 2 / ineq. (2.5) ([DOI](https://doi.org/10.1007/s10107-014-0790-0)), followed by the textbook descent lemma for GD with step `1/M` | `O(1 + Δ H^{1/ν} ε^{−(1+ν)/ν})` (constant depends on `ν`) → `⌊2Δ(2H)^{1/ν}ε^{−(1+ν)/ν}⌋+1` | None: same order. The step `1/M` with `M = (2H)^{1/ν}ε^{(ν−1)/ν}` is exactly the Lean step. | None | None. Both need `H`, `ν` and `ε`, and both output the first point with gradient norm at most `ε`. | None |
| Cartis–Gould–Toint, OMS 32 (2017), [Thm 3.10(ii)](https://doi.org/10.1080/10556788.2016.1268136) with regularization power `r = 2` (adaptive steepest descent) | `O(κ Δ ε^{−(1+ν)/ν})` gradient evaluations plus `O(κ Δ ε^{−(1+ν)/ν} + |log ε|)` function evaluations, where `κ` depends on `H`, `ν` and the algorithm constants (not re-derived here) → `N` | None in `ε` or `Δ`. The H-dependence of CGT's constants was not checked. | None. CGT additionally requires their AS.4, a lower bound `κ_gl` on `‖g‖` above the target level; AS.4 holds with `κ_gl = 0`. | Worse: CGT's updates need neither `H` nor `ν`, whereas this result needs both. | This result saves the `|log ε|` count of unsuccessful function evaluations, which is a constant-level gain only. |
| Ghadimi–Lan–Zhang, J. Sci. Comput. 79 (2019), [arXiv:1508.07384](https://arxiv.org/abs/1508.07384) (2015), eq. (1.5) and Thm 4 / Cor. 5 (UPFAG) | `ε`-dependence `ε^{−(1+ν)/ν}` for `‖g‖ ≤ ε` (their criterion is the squared norm), with line-search evaluations → `N` | None in `ε`. The full Δ/H form was not verified verbatim. | Worse: GLZ also covers composite and constrained problems. | Worse: GLZ is parameter-free in `H` and `ν`. | GLZ's line search adds oracle calls. |

Standard-reduction check: Nesterov's inexact-oracle inequality gives

`f(y) ≤ f(x) + ⟨∇f(x), y−x⟩ + (M/2)‖y−x‖² + δ/2`, where `M = δ^{−(1−ν)/(1+ν)} H^{2/(1+ν)}`.

Choosing `δ ≍ ε²/M` makes each step with `‖∇f‖ > ε` decrease `f` by at least `ε²/(4M)`, which reproduces `N` up to a constant that depends on `ν`. The Lean proof ([HolderGd proofs](../../LongTails/Proofs/HolderGd.lean)) runs this argument directly through its `holder_upper` and `descent` lemmas. There is no new mechanism. Yashtini (Optim. Lett. 10, 2016, [DOI](https://doi.org/10.1007/s11590-015-0936-x)) gives the GD-specific analysis. Its full text was inaccessible, but citing work (Berger et al., JOTA 2020, [arXiv:2001.07946](https://arxiv.org/abs/2001.07946)) confirms it treats GD under exactly this Hölder upper bound.

Search coverage: searched on 2026-12-03 (arXiv, OMS/T&F, Springer). I read CGT 2017 Theorem 3.10 from the full text. I read Ghadimi–Lan–Zhang only partly verbatim. I did not access Yashtini 2016. The result entered the repository in commit `27e9076c` (2026-12-03), long after all of these sources. The [companion note](../../LongTails/Theorems/HolderSmoothNonconvexUpperBound.md) itself claims no novelty and calls the rate classical, which is consistent with these findings.

**Conclusion**

**No: this is the classical gradient-descent rate for Hölder-smooth nonconvex functions, not a new guarantee.** The strongest relevant baseline is the textbook reduction. Nesterov's 2015 inequality turns a Hölder gradient into an inexact quadratic upper bound, and plain GD with step `1/M` then gives exactly the same count:

| | Gradient queries for `‖∇f‖ ≤ ε` | Needs `H`, `ν`? |
|---|---|---|
| Known (Nesterov 2015 reduction; Yashtini 2016) | `O(1 + Δ H^{1/ν} ε^{−(1+ν)/ν})` | yes |
| Cartis–Gould–Toint 2017, Thm 3.10(ii) | `O(Δ ε^{−(1+ν)/ν})` plus `O(|log ε|)` value queries | no |
| This theorem | `⌊2Δ(2H)^{1/ν} ε^{−(1+ν)/ν}⌋ + 1` | yes |

The theorem does not improve any regime, and it does not cover additional instances. Adaptive methods (Cartis–Gould–Toint; Ghadimi–Lan–Zhang) reach the same `ε`-exponent without knowing `H` or `ν`, so this known-parameter variant is the weakest of the standard versions in terms of required information. Its only advantage is avoiding a logarithmic number of rejected function evaluations.

The comparison establishes that the result brings no gain. I verified priority directly from CGT 2017 and the standard reduction, although I did not read Yashtini's text. What can be claimed is a correct, explicit-constant formalization of a known bound. Its value lies as the upper half of the pair with the companion lower bound, which was not assessed here.

**Verdict: ALREADY KNOWN OR STANDARD COROLLARY**
**Confidence: high**
