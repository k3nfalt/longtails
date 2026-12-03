# Novelty review: stopped constant-step GD on separable logistic loss

[`OracleTemplate.SeparableLogisticLossGD.result`](../../LongTails/Theorems/SeparableLogisticLossGD.lean) proves that GD from `w₀ = 0` with one constant step chosen from `(n, ε, γ, R)` ([algorithm](../../LongTails/Algorithms/SeparableLogisticLossGD.lean)), which freezes at the first iterate where the oracle's success bit reports `F(w) ≤ ε`, returns a point with empirical logistic loss `≤ ε` within `budget p` calls. Every instance has `n` labelled rows in `ℝⁿ`, radius exactly `R` and margin exactly `γ` ([setup](../../LongTails/Setups/SeparableLogisticLossGD.lean); `allowedAlgorithm` requires this constant-step GD).

**Bound.** Write `κ = R/γ` and `ℓ = log(κ² max{n, 1/ε})`. The budget is 0 if `ε ≥ log 2`, 1 if `κ² ≤ 2`, `O(κ²(log 2 − ε))` if `log 2 − ε ≤ 1/32`, and `O(1 + n(1 − 2/κ²))` if `γ/R ∈ [0.7, 1/√2)` and `nε < log 2`. Otherwise, with universal constants `C`, it is

`N = O( min{ κ²·min(max(n, ε^{-1/2}), log(2/ε)/ε),  nκ² + (Cκ²ℓ)^{8κ²+2},  max(nκ², κ⁴)·(Cκ²ℓ)^{n−2} } )`.

The second and third terms bound the first iterate with `F ≤ ε` (lemma `SeparableLogisticSparseHorizon.reaches` proves only `∃ j < T`). They therefore depend on the success bit, which is an extra oracle beyond gradients.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Wu–Bartlett–Telgarsky–Yu, [COLT 2024, Thm 1, Cor 2](https://arxiv.org/abs/2402.15926) | `O(κ² max{n, log(1/ε)/√ε})`, and `O(κ² log²(1/ε)/ε)` with a small step → first term of `N` | Removes one `log(1/ε)` factor in each branch | None | None | Bit-stopped output is no worse here: these branches have a last-iterate guarantee |
| Musat–Boumal, [arXiv 2610.26748 v1 (19 Oct 2026), Cor 4.2 with K=2, Remark 1.1](https://arxiv.org/abs/2610.26748) | `O(κ² max{n, ε^{-1/2}})`, last iterate → first term of `N` | None: same order (gain only from the known `κ² log(2/ε)/ε` branch when `n > log(2/ε)/ε`) | None | None | None |
| Gong–Li, [arXiv 2610.06675 v1 (5 Oct 2026), Thm 2.2, Cor 2.3](https://arxiv.org/abs/2610.06675) | `O(κ⁴ log κ (n + log²κ)·log^p(1/ε))` with `p = Θ(min{r, κ²}·log κ)` for rank `r` → `nκ² + (Cκ²ℓ)^{8κ²+2}` | Worst-case superpolylogarithmic gain when `64κ² log log n ≤ log n` and `ε ≥ e^{-(log n)²}`, where `N ≤ 20κ²n` (note's proof). Example: at `ε = n⁻³`, `κ² = (log n)^{2/3}`, the bound changes from `≥ nκ⁴(3 log n)^{κ²−O(1)}` (for `r ≥ κ²`) to `O(nκ²)`. Worse when `r ≪ κ²` or `κ²` is large | None | None | Some-iterate result made usable only by the success bit; Gong–Li's loss is monotone after the hit, which gives a last-iterate bound without any bit |
| Wen–Wen–Teng, [arXiv 2610.01459 v1 (1 Oct 2026), Cor 2–3](https://arxiv.org/abs/2610.01459) | `O_{n,γ}((log 1/ε)^{n−2})` with unspecified `(n,γ)` constants → third term of `N` | Not comparable: the prior constants are implicit. Here they are explicit, with the same exponent | None | None | Uses the success bit |

**Reductions and ancestry.** The first term is Musat–Boumal's (or Wu et al.'s) large-step tail plus a classical small-step bound, recombined with the step tuned to the regime. The `κ²√ε`-tail ancestry follows Crawshaw–Liu ([COLT 2026, proof of Thm 2.1](https://arxiv.org/abs/2602.12471)), which is planar only. The finite-sample exponent `n−2` is Wen–Wen–Teng's. The genuinely new mechanism is the margin-dependent count: a separator norm drops by `1/2` at each nesting level, which caps the depth at `8κ²+1` and gives an additive `nκ²` cost. No reduction yields it.

**Problem-class context.** Adaptive-step GD ([Zhang–Wu–Lin–Bartlett, arXiv 2504.04105, Thm 2.1](https://arxiv.org/abs/2504.04105), JMLR 2026) reaches `F ≤ ε` for the *averaged* iterate in `O(κ²)` steps, with base step `≈ κ² log(1/ε)`. It needs loss values, which this oracle does not provide. It is therefore not a same-oracle row, but it shows the restriction to constant steps is what makes `n` or `ε` appear. I did not check whether a gradient-only variant (for example, recovering `F` from `F(0) = log 2` by line integrals of the gradient) is robust.

**Search coverage (2026-12-03).** I searched arXiv, COLT and JMLR for large-step logistic GD from 2018 to 2026. I read the theorem statements of the six papers above in their HTML versions. Musat–Boumal Cor 4.2 and the Crawshaw–Liu lower bounds come from a partial summary and are unverified verbatim. I did not read the appendices. The result was introduced in commit `0498cb6c` (2026-12-03), after all the cited preprints. The companion note's citations match these sources. Its tightness claims rest on the separate [lower-bound theorem](../../LongTails/Theorems/SeparableLogisticLossGDLowerBound.lean), not on this result.

## Conclusion

**Only partly: the selected upper bound is new in one narrow regime and otherwise reproduces existing constant-step GD bounds.** For generic accuracy it equals Musat–Boumal's October 2026 bound `O(κ² max{n, ε^{-1/2}})`, up to the known small-step branch. Its explicit `(log 1/ε)^{n−2}` branch restates Wen–Wen–Teng's exponent.

The new part is the margin-dependent budget. The strongest relevant baseline there is Gong–Li's (2026) polylogarithmic bound for constant-step GD:

| | Gong–Li (worst case over rank) | This result |
|---|---|---|
| bound | `κ⁴ log κ (n + log²κ)(log 1/ε)^{Θ(κ² log κ)}` | `nκ² + (Cκ² log(κ² max{n,1/ε}))^{8κ²+2}` |

When `64κ² log log n ≤ log n` and `e^{-(log n)²} ≤ ε < n⁻²`, this result gives `O(nκ²)`. For example, at `ε = n⁻³` and `κ² = (log n)^{2/3}` it improves on Gong–Li by a superpolylogarithmic factor. The gain disappears for large `κ²` or low-rank data, and it relies on the success bit to stop at a some-iterate hit.

The comparison proves this regime-specific gain. The literature search found no prior result giving it. Still, the result is confined to fixed constant-step GD, which adaptive-step GD beats on the same problem class with `O(κ²)` steps, using loss values and averaged output. The claimable contribution is an explicit, margin-controlled iteration count for bit-stopped constant-step GD on separable data with many samples. It is not a better optimization guarantee for the problem.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
