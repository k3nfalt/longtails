# Novelty assessment: PermutationSweeps

[`LongTails.Theorems.PermutationSweeps.result`](../../LongTails/Theorems/PermutationSweeps.lean) proves that random-permutation coordinate descent (RPCD, fresh uniform permutation per sweep, exact coordinate minimization, last iterate) on `xᵀAx/2` with unit diagonal and `λ_min(A) = σ` reaches `E‖x_out‖² ≤ ε‖x₀‖²` within a stated number of coordinate queries `(Ax)_i`; the [setup](../../LongTails/Setups/PermutationCoordinateDescent.lean) defines the method `rpcd` itself and enforces it through `allowedAlgorithm` (`alg = rpcd p.x0`).

**What is proved.** Parameters: dimension `n`, `σ ∈ (0,1]`, `a = 1−σ`, relative accuracy `ε`, any nonzero start. The minimizer is the origin and is public, so an unrestricted solver needs zero calls; the result is meaningful only as an analysis of RPCD (or of the translated system `Ax = b`). For `ε < 1` the budget is `n·K` with four branches, which combine to

$$
N = O\!\Big(n\Big[1+\tfrac1\sigma\log\frac{1+n(1-\sigma)^2/\sigma}{\varepsilon}\Big]\Big).
$$

- `σ ≥ 0.9`, `(n−1)a > 1/4`: `K = 2 + ⌈log((1+10na²)/ε)/log(1/q)⌉`, `q = M² + 10a/(1+31a) ∈ [0.084, 0.334]`. This is the only branch with new content.
- `σ < 0.9`, `(n−1)a > 1/4`: `K = ⌈log((1+na/σ)/ε)/(−log(1−min(σ,½)))⌉`. This is exactly the energy bound of Li–Sun converted by `σ‖x‖² ≤ xᵀAx ≤ (σ+na)‖x‖²` (`Model.base_bound`).
- `(n−1)a ≤ 1/4`: a near-identity perturbation bound valid for every order (`Model.near_bound`); routine.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Li–Sun, [arXiv:2612.09654](https://arxiv.org/abs/2612.09654) v1 (6 Dec 2026, preprint; prior by 27 days), Thm 3.2 / Cor. 3.7: same RPCD, `E‖x_K‖²_A ≤ (1−min(σ,½))^K‖x₀‖²_A`; distance by the two-sided energy conversion | `n⌈(1/min(σ,½)) log((1+na/σ)/ε)⌉` → for `σ ≥ 0.9`: `n(2+⌈log((1+10na²)/ε)/log(1/q)⌉)`; for `σ < 0.9`: identical | For `σ ≥ 0.9`: prefactor `1+na → 1+10na²`, saving about `log₂ min(na, 1/a) ≤ ½log₂ n` sweeps, plus a constant `log 2 → log(1/q)` (1.6–3.5×) on `log(1/ε)`. Order gain only if `na → ∞` with `a → 0`. None for `σ < 0.9` or `a = 0.1` fixed | None (same class) | None (same last iterate; Li–Sun's energy criterion has no prefactor at all) | Gain exists only in Euclidean distance and only for `σ ≥ 0.9` |
| Uniform RCD with replacement: Leventhal–Lewis 2010 / Nesterov 2012 Thm 2 energy rate `1−σ/n`, converted; lower bounds Kim–Lee–Yun, [ICML 2025](https://proceedings.mlr.press/v267/kim25x.html) Thm 3.1 and repo lemma `flat_example` | `(n/σ) log((1+na/σ)/ε)` → as above | Same logarithmic saving for `σ ≥ 0.9`; the repo lemma shows RCD needs `Ω(log(na))` sweeps on `σI+a𝟙𝟙ᵀ` from ones when `na² = O(1)`. Asymptotic root `q ≤ 0.334 <(1−1/n)ⁿ` for `n ≥ 6`, i.e. below the RCD root lower bound (a.e. start) | None | None | Different method; none for `σ < 0.9` |
| Accelerated coordinate descent (Nesterov–Stich 2017; repo `AcceleratedCoordinateStronglyConvex.result`), objective gap converted to distance; applies to the translated problem | `(n/√σ) log((1+na)/(σε))` → as above | `σ ≥ 0.9`: same logarithmic saving against this proved bound (no lower bound for ACD checked). **Worse** by `1/√σ` as `σ → 0` | None | None | ACD is not RPCD; needs `σ` in the updates |
| Kim–Lee–Yun Thm 3.3 (special case: `A ∈ 𝒜_σ`, block `σI+(1−σ)𝟙𝟙ᵀ` with sign flips) | Asymptotic root `≤ max{(1−1/n)ⁿ,(1−σ/n)^{2n}}` only, no finite budget → explicit finite budget | Not comparable as budgets | `𝒜_σ` → all unit-diagonal `A` with `λ_min = σ ≥ 0.9` (nested; covers non-permutation-invariant matrices), with root `≤ q` | Limit statement → finite-`K` bound with explicit prefactor | Restricted to `σ ≥ 0.9`; KLY cover all `σ` on their class |

Reduction check: the `σ < 0.9` branch is Li–Sun plus the energy conversion; the `1+10na²` prefactor and rate `q` for `σ ≥ 0.9` do not follow from it (the conversion necessarily loses `1+na`), and rest on a deletion-variance bound and a Poissonized mean-path argument (`RpcdOrders`, `RpcdFlow`, `RpcdTransfer`) that I did not find in the literature. Proof ancestry: Li–Sun's Moreau-envelope inequality supplies the energy contraction only.

Search coverage (2 Jan 2027 UTC): Li–Sun (full HTML v1), Kim–Lee–Yun (main text, Apps. A–B; Apps. C–G including the finite-epoch App. G not retrieved), and search-level checks of Sun–Luo–Ye 2020, Lee–Wright 2019, Wright–Lee 2020, Gürbüzbalaban et al. 2018–2020; no build or axiom audit was run. Companion-note mismatches: its resolution of Kim–Lee–Yun Conjecture 4.1 for `σ ≥ 0.9` (`Model.high_limit`) and its matching obstruction (`matched_witness`) are proof-module lemmas, not the public theorem; the public budget alone implies the conjectured root bound only when `q ≤ (1−1/n)ⁿ` (`n ≥ 6`, or small `(n−1)a`). The note's "Theorem 3.4" citation for Li–Sun is a 3-dimensional lower instance, not an order in `n`.

## Conclusion

**The proved gain is a logarithmic initialization term, for very well-conditioned matrices only, and for one fixed method.** The strongest baseline is Li–Sun's December 2026 RPCD energy contraction, converted to squared distance. For `σ ≥ 0.9` the comparison in sweeps is

$$
\log_2\frac{1+n(1-\sigma)}{\varepsilon}\ \longrightarrow\ 2+\frac{\log\big((1+10n(1-\sigma)^2)/\varepsilon\big)}{\log(1/q)},\qquad q\le 0.334 .
$$

With `n = 10⁶`, `σ = 0.9999`, `ε = 0.01` this is 14 sweeps against 4. The saving is at most about `½log₂ n` sweeps plus a constant factor on `log(1/ε)`; it vanishes when `1−σ` is a fixed constant, and it exists only because accuracy is measured in Euclidean distance, since in the energy norm Li–Sun already have no prefactor. For `σ < 0.9` the budget is Li–Sun's bound, and accelerated coordinate descent is better by `1/√σ` on the translated problem.

What is established: for `σ ≥ 0.9` the bound beats every checked proved bound (RPCD, RCD, accelerated CD) by that logarithm, and RCD provably cannot match it on the equicorrelated example. The per-sweep rate `q` also lies below the RCD root lower bound for every such matrix when `n ≥ 6`, which is real progress toward Kim–Lee–Yun's conjecture beyond their permutation-invariant class. I found no prior source for this, but absence in a search is not proof of priority, and Kim–Lee–Yun's Appendix G was not read.

What can be claimed is a new, non-routine finite-sweep distance analysis of RPCD for `λ_min ≥ 0.9`, with a logarithmic and constant-factor saving; not a new problem-class complexity.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**. **Confidence: medium**.
