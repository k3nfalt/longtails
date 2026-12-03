# Novelty review: FlatPreferenceConvexUpperBound

[`result`](../../LongTails/Theorems/FlatPreferenceConvexUpperBound.lean) proves the following. Take any convex, `G`-Lipschitz `f` on the Euclidean unit ball in `ℝ^d`. Feedback consists of IID one-bit comparisons of two feasible points `(x,y)`, with mean `ψ(f(x)−f(y))`. The unknown link `ψ` satisfies `|ψ| ≤ 1` and `ψ(0)=0`. On `[−r,r]` its increments lie between `c` and `C` times those of `φ_q(t)=t|t|^{q−1}`, for an integer `q ≥ 2`. Under these conditions, [`FlatPreferenceSearch.algorithm`](../../LongTails/Algorithms/FlatPreferenceSearch.lean) returns one point with `f(x̂)−min f ≤ ε` with probability at least `1−δ`. The setup is in [`FlatPreferenceConvex.spec`](../../LongTails/Setups/FlatPreferenceConvex.lean). The algorithm knows `d, q, G, c, C, r, ε, δ`.

**Complexity.** The proved budget is zero when `G ≤ ε`. Otherwise, with universal constants and factors `2^{O(q²)}` suppressed, it is at most

```
N = O_q( max(1,G/r)^{2q+1} (1+C/c)^6 / (c² ε^{2q}) ·
        [ d^q (1+𝟙{q=2}·log d)(1+log(max(1,G/r)/δ)+𝟙{q=2}·loglog(3d))
          + (1+C/c)^{8(q−1)} d² (1+log(max(1,G/r)/δ)) ] ).
```

For fixed `q ≥ 3` and bounded `G/r` and `C/c`, this is `O(d^q c^{-2} ε^{-2q} log(1/δ))`. The paired repository theorem [`FlatPreferenceConvexLowerBound.result`](../../LongTails/Theorems/FlatPreferenceConvexLowerBound.lean), from the same commit `d343da85` (2026‑12‑01), states a matching necessary budget `(d/(96qε²))^q log(1/δ)/(32c²)`. That bound applies when `2ε ≤ G`, `c(4ε)^q ≤ 1/2` and `δ ≤ 1/4`. I did not audit its proof.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Saha–Koren–Mansour, [ICML 2025](https://proceedings.mlr.press/v267/saha25a.html), Thm 2 (prior). *Special case:* β‑smooth convex `f` defined on all of `ℝ^d`. | With domain diameter 2 and `ε < ε̄ = 5β·min(4d, 2√d·r/G)`: `O_q(β^{2q} d^{2q+1} c^{-2} ε^{-4q} log(1/δ))` → `N` | Speedup `≳ β^{2q} d^{q+1} ε^{-2q} / (max(1,G/r)^{2q+1}(1+C/c)^{8q−2})`, up to `2^{O(q²)}`. Example: at `q=3` with `β, G/r, C/c` fixed, `d^7 ε^{-12} → d^3 ε^{-6}`. | β‑smooth → nonsmooth Lipschitz. Differentiable, globally monotone link → link constrained only on `[−r,r]`. | "Some iterate is ε‑optimal" → a single returned point. Their selection tournament is only sketched and its cost is not counted. | Needs the upper increment constant `C`, which excludes steeper links such as linear ones; cost grows as `(C/c)^{O(q)}`. Unit ball only, versus a general domain `D`. Their queries may leave `D`; here they may not. |
| Saha–Koren–Mansour, ICML 2025, Thm 4 (prior). *Special case:* α‑strongly convex, β‑smooth, global minimizer in `D`. | `Õ(β^{2q} d^{2q+1} c^{-2} α^{-2q} ε^{-2q})` → `N` | Factor `≳ d^{q+1}(β/α)^{2q} / (max(1,G/r)^{2q+1}(1+C/c)^{8q−2})`. The ε exponent is the same. | Strong convexity and an interior global minimizer are no longer needed. | None: both return one point with high probability. | Same `C` and unit-ball restrictions as the row above. |
| Repository [`LocalReferenceDueling.result`](../../LongTails/Theorems/LocalReferenceDueling.lean), committed 2026‑11‑19 (prior). *Special case:* μ‑strongly convex, L‑smooth `f` with odd `q` and an odd C¹ link. | `O_q(d²M²L²·max(1,G/r)^{8(q−1)} / (c⁴ μ^{4q−2} ε²))` in expectation → `N` with `δ = ε/(4G)`, i.e. `≈ d^q ε^{-2q} log(G/ε)` | **Worse on that overlap** for fixed `μ` and `q ≥ 2`: accuracy `ε^{-2} → ε^{-2q}`, and dimension `d² → d^q`. Better in `c` (`c^{-4} → c^{-2}`) and without its `μ^{-(4q−2)}` factor. | Strong convexity, smoothness, and an odd C¹ link are no longer needed. | Expected error → returned point with `1−δ` confidence. | Same `C` and unit-ball restrictions as above. |

**Not in the table.** [Jamieson–Nowak–Recht (NeurIPS 2012), Thms 1–2](https://arxiv.org/abs/1209.2434) use essentially the same flat oracle, with correctness probability `½+min(δ₀, μ|Δ|^{q})`. They treat only strongly convex, smooth, unconstrained objectives. Their upper bound is about `n^{2q+1}ε^{-2q}` and their lower bound about `n·ε^{-2q}`. [Kovalev–Stonyakin–Gasnikov, arXiv 2611.19611v1](https://arxiv.org/abs/2611.19611) (14 Nov 2026) is nonsmooth, but it requires a nonzero linear slope `λ > 0` at a tie, so flat links fall outside it. Online dueling OCO ([arXiv 2608.15050](https://arxiv.org/abs/2608.15050)) also assumes a nonzero slope.

**Reduction check.** I found no standard reduction:

- Regularizing to reach Thm 4 or `LocalReferenceDueling` would shift values *inside* the unknown `ψ`.
- Smoothing or averaging comparisons averages `ψ` values, not differences.
- Comparing against a fixed reference does not yield noisy function values.

The new mechanisms are the scout‑based reference scale with a `q`‑th‑moment certificate and the mixed‑opponent score whose slope is bounded below. The proof also restarts on homothetic images of the ball. Proof ancestry, which is not counted as a competing guarantee: sphere‑smoothing estimators, the normalized‑descent drift argument of Saha et al., and Nemirovski–Yudin‑style restarts.

**Search coverage.** On 2026‑12‑01 (UTC) I read theorem statements in Saha et al. (ICML 2025) and JNR (2012). For Kovalev et al. and arXiv 2608.15050 I read the abstracts and part of the HTML of 2611.19611; I did not read their theorem statements, and Kovalev's Assumption 2 was not read verbatim. I also checked the repository's comparison theorems. Rajaraman et al., Huang et al. and Xu et al. were not rechecked. The companion note's description of Saha Thm 2 and its overall claims agree with the Lean statement and the sources I read.

## Conclusion

**Yes: for convex objectives under flat comparison feedback, the proved complexity is polynomially better than the strongest prior guarantee I could check, and it covers nonsmooth objectives that guarantee excludes.**

That baseline is Saha–Koren–Mansour's ICML 2025 Theorem 2, which handles smooth convex objectives. On their common class (unit ball, fixed `β`, `G/r` and `C/c`, `q ≥ 3`):

| | comparisons | output |
|---|---|---|
| Saha et al. Thm 2 | `β^{2q} d^{2q+1} ε^{-4q} log(1/δ) / c²` | some iterate is good |
| this result | `d^q ε^{-2q} log(1/δ) / c²` | one returned point |

This result also drops smoothness and keeps every query inside the ball. A paired repository lower bound indicates the `d^q ε^{-2q}` order is tight in this regime.

There are costs. The link needs an *upper* increment constant `C`, so steeper links that Saha et al. allow are excluded. The constants grow like `2^{O(q²)}`, along with `(C/c)^{O(q)}` and `max(1,G/r)^{2q+1}`. On strongly convex instances, the earlier repository result `LocalReferenceDueling` is much faster, at about `d²/ε²` in expectation.

The comparison establishes the gain. Priority is supported by my search but not proved: the only nonsmooth competitor I found (Nov 2026) requires a nonzero slope at ties. What can be claimed is the first returned‑point, high‑probability guarantee for nonsmooth convex optimization from flat comparison feedback, with dimension and accuracy powers that match the paired lower bound for `q ≥ 3`.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
