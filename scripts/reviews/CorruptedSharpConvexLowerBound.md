# Novelty assessment: CorruptedSharpConvexLowerBound

[`CorruptedSharpConvexLowerBound.result`](../../LongTails/Theorems/CorruptedSharpConvexLowerBound.lean) proves `NonConvergence` on [`HighDimensionalCorruptedSharpConvex.spec`](../../LongTails/Setups/HighDimensionalCorruptedSharpConvex.lean), with the class defined in [`CorruptedSharpConvex`](../../LongTails/Setups/CorruptedSharpConvex.lean). The class has convex, `L`-Lipschitz `f` on `ℝ^d` with a minimizer within `D` of `x₀` and global weak sharpness `f(x) − f* ≥ μ·dist(x, argmin f)`. The oracle returns one vector per query; on every reachable history, at most `k` replies fail the subgradient inequality, and the faults may depend on the queries. Accuracy is the expected objective gap `≤ ε`. The theorem shows that every randomized algorithm fails on some instance and oracle, chosen before the seed is drawn, at every budget `b` up to

  `⌊(κ²(1 + log(μD/ε)) + κk)/2¹³⌋`,  so `N_req = Ω(κ²(1 + log(μD/ε)) + κk)` subgradient calls are necessary,

where `κ = L/μ`, `k` is the fault count, and `D` is the initial distance bound. The theorem assumes `L ≥ 96μ`, `0 < ε ≤ μD`, and `d ≥ 2¹⁰(1 + κ²(1 + log(μD/ε)))⁶(LD/ε)²`. The `κk` family itself needs only `d ≥ ⌊κ/12⌋`; the huge dimension comes from the clean family. Per Git history, the theorem was introduced in commit `b6acfc85` (2026-12-01), together with the upper bound [`CorruptedSharpRestart.result`](../../LongTails/Theorems/CorruptedSharpRestart.lean), which uses [this algorithm](../../LongTails/Algorithms/CorruptedSharpRestart.lean) with `O(κ²(1 + log(1 + μD/ε)) + κk)` calls.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Repo [`SharpLipschitzConvexLowerBound.result`](../../LongTails/Theorems/SharpLipschitzConvexLowerBound.lean) (2026-11-20), clean oracle; **special case `k = 0`**. Wang, [arXiv 2512.13863v1](https://arxiv.org/abs/2512.13863) (Dec 2025), Thm 2/Cor. 1, proves the same order for span methods only | `Ω(κ²(1 + log(μD/ε)))` → `Ω(κ²(1 + log(μD/ε)) + κk)` | New necessary term `κk`; it is larger than the old bound when `k ≥ κ(1 + log(μD/ε))` | Exact subgradient and value → `k` adaptive faulty vector replies (a new fault model, not a broader objective class) | None (both use expected gap and allow randomized algorithms) | Same dimension and `κ ≥ 96` conditions; faults may depend on the query |
| Derived trivial reduction: waste the first `k` replies, then run the clean hard instance | `Ω(κ²(1 + log(μD/ε)) + k)` → `Ω(κ²(1 + log(μD/ε)) + κk)` | Fault term grows by a factor `κ`; this matters when `k ≥ κ(1 + log(μD/ε))` | None (same class) | None | None found |
| Zhang–Cutkosky, [ICML 2025](https://proceedings.mlr.press/v267/zhang25o.html) ([arXiv 2506.12781v1](https://arxiv.org/abs/2506.12781)), Thm 5.2: regret `Ω(‖u*‖(√T + k))` with `k` corrupted rounds | Not comparable: their bound is online regret on time-varying linear losses `z_t⟨q,·⟩`, with the first `k` gradients zeroed; as an optimization bound it gives only additive `k` wasted calls | Not comparable | Theirs is online and non-sharp; here a single sharp function | None | None |
| Gösgens–Van Parys, [arXiv 2510.03072v1](https://arxiv.org/abs/2510.03072) (Oct 2025), Thm 1 | Not comparable: their model is an energy budget `Σ‖e_t‖² ≤ γ²` for cone-condition methods (eq. 12), no sharpness, and a PEP-valued bound | Not comparable | Different error model; here, unrestricted randomized algorithms | None | None |

Standard-reduction check: neither prepending `k` uninformative replies nor converting Zhang–Cutkosky's regret bound gives more than an additive `k`. The extra factor `κ` comes from a new construction in [`CorruptedSharpFacets`](../../LongTails/Proofs/CorruptedSharpFacets.lean) and [`CorruptedSharpMask`](../../LongTails/Proofs/CorruptedSharpMask.lean). It hides one of `m = ⌊κ/12⌋` deleted-facet instances. The faulty replies are genuine subgradients of a common surrogate. Averaging over `i` then forces about `m(k+1)/4` probes. I checked that the oracle's faults are counted correctly (`fault_limit`) and that the budget split in [`CorruptedSharpLower`](../../LongTails/Proofs/CorruptedSharpLower.lean) works. The clean term is inherited from the repository's hidden-coordinate chain (proof ancestry), projected to vector-only replies.

Search coverage (2026-12-01): web searches on corrupted, faulty, and Byzantine subgradients and on lower bounds for sharp and error-bound problems. I read Zhang–Cutkosky Thm 5.2 with its proof, Gösgens–Van Parys §2.2 and Thm 1, and Wang Thm 2/Cor. 1. I did not check Rényi–Ulam "search with lies" literature or older inexact-oracle work (e.g., Robinson). The companion note's citations and claims agree with the Lean statement. The note itself concedes that it is unresolved whether `κk` is needed under oblivious fault times.

## Conclusion

**Yes: the result proves a new necessary cost, `κk`, for faulty subgradients on sharp problems.**

The strongest baseline is the clean lower bound for unrestricted randomized algorithms, which is the special case `k = 0`. Adding an obvious `k` wasted calls to it gives:

  `Ω(κ²(1 + log(μD/ε)) + k)`  →  `Ω(κ²(1 + log(μD/ε)) + κk)`,  `κ = L/μ`.

The gain is a factor of `κ` in the fault term. It changes the total order when `k ≥ κ(1 + log(μD/ε))`. Together with the same-commit upper bound `O(κ²(1 + log(1 + μD/ε)) + κk)`, it fixes the minimax order up to universal constants (for `ε ≤ μD`, the two log factors agree up to constants). It also shows that the companion algorithm's charging of faults is optimal.

Some limits remain. The adversary may choose faults depending on the queries, and the stated regime needs `L ≥ 96μ` and polynomially large `d`. Whether `κk` is needed under oblivious or random fault times is open. I found no prior lower bound of this form, but the search was not exhaustive (Rényi–Ulam lie-search and older inexact-oracle work were not checked), so priority is likely but not certain.

What can be claimed: the first lower bound I found, matching the upper bound in high dimension, showing that `k` adaptive subgradient faults cost `Θ(κk)` extra calls for sharp Lipschitz convex minimization.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
