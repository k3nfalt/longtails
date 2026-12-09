# Novelty assessment: LogisticTargetLoss

[`OracleTemplate.LogisticTargetLoss.result`](../../LongTails/Theorems/LogisticTargetLoss.lean) proves the following. Take separable binary data in ℝⁿ with exact maximum row norm `R` and exact margin `γ`. Full-batch GD starts at 0, uses one constant step computed from `(n,R,γ,ε)` alone ([step rule](../../LongTails/Algorithms/LogisticTargetLoss.lean)), and freezes at the first query whose success bit is set. The returned iterate then has empirical logistic loss ≤ ε within the stated number of full-gradient calls ([setup](../../LongTails/Setups/LogisticTargetLoss.lean), [base setup](../../LongTails/Setups/SeparableLogisticLossGD.lean)).

**Proved budget.** Notation: `κ=(R/γ)²`, `H=ε^{-1/2}`, `Δ=log2−ε`. The theorem assumes `n≥5`, `κ≥64` and `0<ε<log 2`. Universal constants are suppressed. The bound depends on the regime:

| Regime | Proved full-gradient calls |
|---|---|
| `H≤n` | `1+κΔ·min(n, log(2/ε)/ε)` |
| `n<H`, `κ≤n`, `κ<2⁹¹log H` | `nκ + log κ·Σ_{i=0}^{κ−3} C(⌈log₂(16κ/ε)⌉, i)` |
| `n<H`, `n<κ<H`, `n<2⁹¹log H` | `κ²(9κ·log(16κ/ε))^{n−2}` |
| all other `n<H` | `κH` |

The constant 2⁹¹ is real, so in practice the second and third rows cover every case with `n<H` and `κ<H`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Musat–Boumal, [arXiv 2610.26748v1](https://arxiv.org/abs/2610.26748) (19 Oct 2026), Thm 4.1, Cor 4.2, Prop A.1 (`K=2`). Constant step `η=γ²T/32`, a function of the margin and budget only; last-iterate guarantee; same algorithm family. | `κ·max(n,H)` → table above | **Better** when `H≤n` and `n>log(2/ε)/ε`, by the factor `nε/log(2/ε)`. **Same order** `κH` on the `κH` rows. **Worse** on the rank row when `log(16κ/ε)≲κ`: there the binomial sum equals `2^K≥16κ/ε`, so the budget is about `κ log κ/ε`. Example: `n=100`, `κ=64`, `ε=10⁻⁶` gives `2.4·10¹⁰` calls versus `7.2·10⁵`. The rank row wins only when `log(1/ε)≳6κ` (numerically about 370 at `κ=64` and 6260 at `κ=1000`). The sample row wins only at similarly tiny ε (`log(1/ε)≳85` at `n=5`, `κ=100`). | None | None. Their last iterate at T carries over to freeze-on-success. | The piecewise budget does not take the minimum with `κ max(n,H)`, so it is worse in the practical rank regime. |
| Gong–Li, [arXiv 2610.06675v1](https://arxiv.org/abs/2610.06675) (5 Oct 2026), Thm 2.2, Cor 2.3(i). Step `η=1/ε` with `R=1`; first-hit time. | `κ²log κ(n+log²κ)·log^p(1/ε)`, with `p≈ν(1+log(18hκ/ν)/log ν)`, `ν≈min(r,κ)`, `h≈log 16κ`, valid only for `ε≤ε₀≈1/(κ polylog κ)` → rows 2–3 | The polylog exponent drops from `p` to about `min(κ,n)−2`. Example: `κ=64`, `r≥κ` gives `p≈135` versus 61. The `n`-dependence becomes additive. This only matters in the extreme-ε regime above. | Requirement `ε≤ε₀` → any `ε<log 2`, with explicit constants | None | Gong–Li adapt to the unknown rank `r≤n`. The selected result uses the public `n` instead. |
| Wen–Wen–Teng, [arXiv 2610.01459v1](https://arxiv.org/abs/2610.01459) (1 Oct 2026), Thm 1, Cor 3 | `C_{n,γ}·log^{min(n,d)−2}(1/ε)` for `T≥T₀(n,γ)`, with unspecified constants → row 3 (or row 2 when `κ<n`) | Not comparable at the level of constants, because theirs are unspecified. The selected result's exponent `κ−3<n−2` is better when `κ<n`. | Unspecified constants → explicit dependence on `κ` and `n` | None | None beyond the regime restriction |
| Textbook GD with `η=1/R²` and comparator `u=log(2/ε)w*/γ` (standard convex-GD comparator bound; I did not verify whether sharper small-step analyses exist) | `κ log²(2/ε)/ε` → `κ log(2/ε)/ε` (row 1 with `n>log(2/ε)/ε`) | A factor `log(2/ε)`, in the low-accuracy regime only | None | None | None |

**Reduction check and proof ancestry.** I did not find a substitution that yields the low-accuracy row from the cited bounds. The two-phase transition analysis (Wu et al. 2024, Musat–Boumal) gives the `κH` rows up to constants, with `n<H` absorbing their `η≥n/2` condition. The rank and sample rows rest on the same hierarchy and polylog mechanism as Gong–Li and Wen–Wen–Teng. In the selected proofs, the binomial counting and the length parameters `J` and `K` closely mirror Gong–Li's `ν` and `h`. The new ingredients are sharper counting and explicit endpoint constants. Problem-class context: Zhang–Wu–Lin–Bartlett ([JMLR 27, 2026](https://arxiv.org/abs/2504.04105), Thm 2.1) reach any ε in `O(κ)` steps. Their method, however, uses loss-adaptive steps (it needs loss values, not just the success bit) and outputs the averaged iterate, so it is not a direct competitor to constant-step GD.

**Search coverage.** On 2026-12-09 I searched arXiv and JMLR/COLT sources on large-step logistic GD. I read the theorem statements of Musat–Boumal, Gong–Li, Wen–Wen–Teng and Zhang et al. The Crawshaw–Liu COLT 2026 PDF was unreadable (`d=2` only, so a narrower scope), and I did not check Wu et al. 2024's theorem numbering directly. The companion note's citations are accurate. However, the note never says that the rank row is worse than Musat–Boumal's `κ max(n,H)` across the practical regime. The result entered the repository in commit `ecc5eb82` (2026-12-09), after all three October 2026 preprints.

**Conclusion**

**Only marginally: the gains are confined to low accuracy and to astronomically small ε, and the bound loses elsewhere.** The strongest comparable baseline is Musat–Boumal's parameter-only constant-step bound for GD:

| Regime | Musat–Boumal | This result |
|---|---|---|
| `H≤n` | `κn` | `κΔ·min(n, log(2/ε)/ε)` |
| `n<H`, `log(1/ε)≳6κ` | `κH` | `polylog(1/ε)^{min(κ,n)−2}` (explicit) |
| `κ≤n<H`, `log(16κ/ε)≲κ` | `κH` | `≈κ log κ/ε` (worse) |

The first row is a real gain when `n>log(2/ε)/ε`: a factor `nε/log(2/ε)` over Musat–Boumal, and a single `log(2/ε)` factor over textbook small-step GD. The polylog rows sharpen Gong–Li's exponent and make Wen–Wen–Teng's constants explicit. However, they win only for something like `ε<e^{−370}`, and the stated table uses them even where they lose by about a factor `H`.

The comparison does establish these regime-specific gains. Priority for the low-accuracy row was not verified beyond the checked sources. Relative to the problem class, constant-step GD remains far behind the `O(κ)` adaptive-step methods.

What can be claimed is a single parameter-only step rule with explicit constants, a low-accuracy improvement, and sharper constants and exponents for existing polylog analyses. This is limited because the main practical regime is unimproved or worse.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
