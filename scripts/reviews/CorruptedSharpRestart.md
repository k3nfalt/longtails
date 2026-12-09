# Novelty assessment: CorruptedSharpRestart

The theorem [`result`](../../LongTails/Theorems/CorruptedSharpRestart.lean) covers convex, globally `L`-Lipschitz, weakly `μ`-sharp `f` on `ℝ^d` with a minimizer within `D` of `x0`. The oracle returns subgradients only, and at most `k` replies on any reachable history may be arbitrary non-subgradients. For every execution, the deterministic restart–validation method in the [algorithm module](../../LongTails/Algorithms/CorruptedSharpRestart.lean) outputs its last accepted center with `f(x̂) − f⋆ ≤ ε` ([setup](../../LongTails/Setups/CorruptedSharpConvex.lean)).

**Complexity.** Here `κ = L/μ` is the condition number and `L,μ,D,ε,k` are the Lipschitz constant, sharpness modulus, initial radius, accuracy, and fault budget. The proved budget `⌈2¹⁹(κ²(1+log(1+μD/ε)) + κk)⌉` is

  `O( (L/μ)²·(1 + log(1 + μD/ε)) + (L/μ)·k )` subgradient calls, all parameters known, dimension-free.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Clean restarted subgradient, repo [`SharpLipschitzConvexRestartedSubgradient.result`](../../LongTails/Theorems/SharpLipschitzConvexRestartedSubgradient.lean) (2026-11-20). **Special case `k = 0`** | `⌈4κ²⌉(⌈log₂⌈μD/ε⌉⌉+1)` → `O(κ²(1+log(1+μD/ε)))` | None: same order (constants worse) | exact subgradients → up to `k` arbitrary, adaptively placed faulty replies | expected gap → gap `≤ ε` on every execution (the clean method is deterministic too) | Clean oracle also returns `f(x)`; not used by either method |
| Derived reduction: geometric-radius restarts, each phase being clipped projected subgradient on a radius-`r` ball, which gives `O(Lr/√N + Lrk/N)`; each phase must tolerate all `k` faults | `O((κ² + κk)(1+log(μD/ε)))` → `O(κ²(1+log(1+μD/ε)) + κk)` | Factor `Θ(1+log(μD/ε))` when `k ≥ κ(1+log(μD/ε))`; factor `Θ(k/κ)` when `κ ≤ k ≤ κ(1+log(μD/ε))`; same order when `k ≤ κ` | None (same class) | None | None found; same oracle and information |
| Gösgens–Van Parys, [arXiv 2510.03072 v1](https://arxiv.org/abs/2510.03072) (Oct 2025), Lemma 2/(6). Requires that errors satisfy `Σ‖e_t‖² ≤ γ²` and does **not** exploit sharpness | Clipping makes `γ ≤ 2L√k`. One stage costs `O(L²(1+k)D²/ε²)`; restarted under sharpness, `O(κ²(1+k)(1+log(μD/ε)))` → this result | Factor `Θ(κ)` or more whenever `k ≥ 1` and `k ≥ log(μD/ε)` | Theirs: arbitrary convex Lipschitz `f` (broader); here: sharp `f` only | None | Their bound needs no sharpness; this result does |

**Reduction check and mechanism.** No restart reduction that I could check reaches `κ²H + κk` (with `H = 1+log(μD/ε)`). A burst of faults can make one phase fail silently, and no standard scheme detects this using subgradients alone. The new ingredient is a validation step that integrates clipped directional subgradients along a chord. It lets the method accept or reject a step and double or halve the radius. A potential `(Δ + μr/2)²/(μr)` then charges the *total* number of faults across scales. The proof ancestry is restarts under sharpness (Yang–Lin, [arXiv 1512.03107](https://arxiv.org/abs/1512.03107)) and the corruption-robust online bound on bounded domains ([Zhang–Cutkosky, ICML 2025](https://proceedings.mlr.press/v267/zhang25o.html)). These sources supply the per-phase estimate but neither the validation step nor the amortization.

**Search coverage (2026-12-01).** I searched arXiv and PMLR for corrupted, adversarial, or faulty subgradients combined with sharpness, restarts, or linear convergence. I read the Gösgens–Van Parys error model and main bounds; it has no sharp case. I checked the Zhang–Cutkosky abstract, but not its theorem text. Turan et al. ([2009.13725](https://arxiv.org/abs/2009.13725)) study randomly located corruptions, and Stonyakin et al. and Nedić–Bertsekas study per-step bounded errors; I did not read these fully. None treats a worst-case total count of faults. The companion note's claims agree with the Lean statement. The sibling [`CorruptedSharpConvexLowerBound.result`](../../LongTails/Theorems/CorruptedSharpConvexLowerBound.lean), introduced in the same commit (b6acfc85, 2026-12-01), matches this bound up to constants. It applies only when `κ ≥ 96`, `ε ≤ μD`, and `d` is at least a large polynomial. I did not audit its proof.

## Conclusion

**Yes: when many faults are allowed, the proved total complexity improves on the natural robust-restart baseline.**

The strongest applicable baseline I could construct combines a clipped, fault-tolerant subgradient phase with standard restarts. Each phase must survive all `k` faults, because a corrupted phase cannot be detected. This result pays for the faults only once over the whole run:

  `O((κ² + κk)·(1+log(μD/ε)))  →  O(κ²(1+log(1+μD/ε)) + κk)`,  `κ = L/μ`.

The gain is a factor of `log(μD/ε)` once `k ≥ κ(1+log(μD/ε))`. It shrinks to `k/κ` for intermediate `k` and disappears when `k ≤ κ`. Without faults (`k = 0`), the bound is the known clean rate. Methods built for energy-bounded errors, such as Gösgens–Van Parys, cost at least a factor `κ` more on this class.

The gain comes from a new mechanism: the method certifies progress using subgradients only and adjusts its radius, which lets it charge faults to the whole run rather than to each phase. A same-commit lower bound shows the bound is order-optimal in high dimension, which makes the result complete rather than incremental. Some uncertainty remains. I found no prior paper that treats a worst-case count of faults under sharpness, but I did not read every robust-optimization paper in full. The baseline is my own reduction, not a published theorem.

What can be claimed is a new, order-optimal (in high dimension) oracle complexity for sharp Lipschitz minimization under `k` adversarial subgradient faults. It improves the robust-restart reduction by up to a `log(μD/ε)` factor.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
