# Novelty assessment: `SeparableLogisticPublicDataGD`

[`result`](../../LongTails/Theorems/SeparableLogisticPublicDataGD.lean) proves that, for every valid separable binary logistic dataset, constant-step GD from `0` ([setup](../../LongTails/Setups/SeparableLogisticLossGDPublicData.lean), [algorithm](../../LongTails/Algorithms/SeparableLogisticPublicCertificate.lean)) with a step chosen from the full public data reaches `F(w) ≤ ε` within `K(D,ε)` exact gradient-plus-test calls. Here `K(D,ε)` is the smallest such call count over all positive constant steps.

**Budget in original parameters.** The data are `D = (xᵢ, yᵢ)`, i ≤ n, with `zᵢ = yᵢxᵢ ∈ ℝⁿ`. The other parameters are the loss `F(w) = n⁻¹Σ log(1+e^{−⟨w,zᵢ⟩})`, radius `R = maxᵢ‖xᵢ‖`, margin `γ > 0` and target `ε`. The setup requires `n ≥ 512`, `10γ ≤ 7R` and `n⁻² ≤ ε ≤ 1/512`. By `excluded_of_miss` and `miss_of_excluded` ([Separation](../../LongTails/Proofs/SeparableLogisticPublicSeparation.lean)), the certificate-defined budget is exactly

  K(D,ε) = min_{η>0} min{ t : F(w_t^η) ≤ ε },  where w_0 = 0 and w_{t+1}^η = w_t^η − η∇F(w_t^η).

The theorem gives no closed form in `n, R, γ, ε`. Tuning is free and uses exact reals. The only explicit property it uses is finiteness, which comes from step `η = 1` (`unit_step_hits`).

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Musat–Boumal, [arXiv:2610.26748 v1](https://arxiv.org/abs/2610.26748) (19 Oct 2026), Thm 1.4/5.1, binary case K=2 (GD on `w₁−w₀` is binary GD with doubled step) | data-dependent large constant step; `O(1 + nR²/γ²)` calls for every ε → `K(D,ε)` | None proved. `K ≤ O(1+nR²/γ²)` holds only because `K` is defined as the optimum over steps, which includes the Musat–Boumal step. The companion note gives examples where `K` is strictly smaller, but these are instances, not a bound. | None: the Lean setup is binary, has `n ≥ 512` and requires `d = n`; Musat–Boumal also cover multiclass. | None: both use data-dependent constant steps and give a last-iterate loss guarantee. | Gives no explicit rate. Uses exact-real preprocessing with unbounded cost. Has extra parameter restrictions. |
| Gong–Li, [arXiv:2610.06675 v1](https://arxiv.org/abs/2610.06675) (5 Oct 2026), Thm 2.2 / Cor 2.3 | `η = 1/ε`, which needs no data; `C·ln^p(1/ε)` calls, with `C = Õ(R⁴n/γ⁴)`, for `ε ≤ ε₀` → `K(D,ε)` | None proved. The bound `K ≤` theirs holds by definition. | None | Worse: their step uses only ε, while here the step depends on the whole dataset. | Requires full data access to choose the step. |
| Wu–Bartlett–Telgarsky–Yu, [COLT 2024](https://proceedings.mlr.press/v247/wu24b.html), Thm 1 (large step, Õ(1/T²) loss) | parameter-tuned `η = Θ(T)`; polynomial in `1/ε` → `K(D,ε)` | None proved. The bound `K ≤` theirs holds by definition. | None | Worse: their step is tuned from `(n, γ, ε)` only. | Same as above. |

**Reduction check and mechanism.** The upper theorem is definitional. Once `K` is unfolded to `min_η τ_η`, the proof picks a minimizing step. This needs only the fact that some step reaches the target in finitely many steps (here `η = 1`, a standard result for separable logistic GD, e.g. Soudry et al. 2018 and Ji–Telgarsky 2018). The barrier-type interval certificates and the mesh lemma only re-express `K`. Their converse direction follows the same pattern as converse barrier-certificate results (e.g. [Liu, IEEE TAC 2022, §IV](https://arxiv.org/abs/2007.11086)), so they are proof ancestry, not a complexity bound. With public data and free preprocessing, an unrestricted algorithm can output `c·u*` (u* a max-margin direction) with **zero** oracle calls. All content therefore comes from the GD-with-constant-step restriction. The arithmetic obstruction is in the separate lower-bound theorem and its proofs, not in this result.

**Search coverage (2026-12-03).** I read the arXiv listings and theorem statements of Musat–Boumal and Gong–Li. Musat–Boumal Thm 5.1 was checked only through a summary of its later section. I also checked Tyurin ([AAAI 2025](https://ojs.aaai.org/index.php/AAAI/article/view/35389)) and the Wu et al. COLT page; their exact rates were not re-derived. PR 295 was not accessible (gh was not authenticated). The companion note's comparison with Musat–Boumal matches their theorem, but it compares a sufficient horizon with a pointwise optimum that is defined to be no larger. Both arXiv papers predate the result's introduction in commit `b09b17d4` (2026-12-03).

**Conclusion**

**No: the theorem gives no new complexity bound; it restates the optimum of constant-step GD as a certificate formula.** The strongest baseline is Musat–Boumal's binary specialization:

  Musat–Boumal: O(1 + nR²/γ²) calls for every ε  vs.  this result: K(D,ε) = min_{η>0} τ_η(D,ε).

`K` is never larger than any constant-step GD bound, but only because it is defined as the best step's hitting time. The theorem proves no explicit bound in `n, R, γ, ε` and no regime where an explicit bound improves. Its step choice also uses exact-real preprocessing of the full dataset with unbounded cost. Choosing the step from the same full data, an unrestricted algorithm already succeeds with zero oracle calls.

What is established is the following. The certificate characterization is exact, and the upper and lower theorems together pin down the integer optimum on each dataset. The interesting mathematics, the arithmetic obstruction to any definable estimate, belongs to the companion lower-bound file. My literature search did not find this exact certificate characterization. However, the upper-bound guarantee itself follows from the definition of `K` plus the known fact that GD with a unit step eventually reaches the target.

The contribution that can be claimed is a formal, exact restatement of the optimal constant-step hitting time. It is not an improved oracle-complexity guarantee or a broader setup.

**Verdict: ALREADY KNOWN OR STANDARD COROLLARY**
**Confidence: high**
