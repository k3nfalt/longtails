# PointwiseHessianSosp: novelty assessment

[`result`](../../LongTails/Theorems/PointwiseHessianSosp.lean) proves the following. Let f be a C³ function on ℝ^d with ‖∇³f(x)‖ ≤ L₀ + L₁‖∇f(x)‖ for every x, and with f(0) − inf f ≤ Δ. Given exact joint (f, ∇f, ∇²f) calls, the deterministic method in [the algorithm module](../../LongTails/Algorithms/PointwiseHessianSosp.lean) ends at a point with ‖∇f‖ ≤ ε and λ_min(∇²f) ≥ −δ. It returns its last state. The setup is [`Setups/PointwiseHessianSosp.lean`](../../LongTails/Setups/PointwiseHessianSosp.lean).

**Complexity.** The proved budget is ⌊8·10⁶ Δ max{√(L₀+L₁ε)/ε^{3/2}, (L₀+δ√L₁)²/δ³}⌋ + 2. Up to universal constants this is

  N = O(1 + Δ(√L₀ ε^{−3/2} + √L₁ ε^{−1} + L₀² δ^{−3} + L₁ δ^{−1})).

Here L₀ and L₁ are the third-derivative growth constants (L₀, L₁ ≥ 0 with L₀ + L₁ > 0), Δ is the initial gap, and ε and δ are the gradient and curvature tolerances.

The updates use all of L₀, L₁, ε and δ; no bound on ‖∇f(0)‖ is required. The public `valid` predicate also requires d ≥ 2⁴⁰⁰(1 + ⌈S + εB/δ²⌉)⁴ in the shared setup, so the public theorem formally covers only those dimensions. The execution lemma `PointwiseSospExecution.success` uses only `regular` and holds in every dimension.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Fang–Marumo–Takeda, [arXiv:2607.10741v1](https://arxiv.org/abs/2607.10741) (12 Jul 2026, preprint), Assumption 1, Thm 2, Cor. 1 (eq. 130), k₀ in eq. (105). Prior work; same pointwise class, but stated for L₀ > 0. | Cor. 1 gives O(Δ(√L₀ε^{−3/2} + √L₁/ε + L₀²/δ³ + L₁/δ) + k₀ + log₊((L₀+L₁^{3/2}Δ)/σ_init)). With known parameters, σ_init = L₀ + L₁^{3/2}Δ removes the last term, leaving O(1 + Δ(…) + log(1 + L₁‖∇f(0)‖/(L₀+L₁^{3/2}Δ))). This result: O(1 + Δ(…)), with the same four leading terms. | Removes only the additive log(1 + L₁‖∇f(0)‖/(L₀+L₁^{3/2}Δ)) term. The gain is unbounded only when that log exceeds the main term. Example: L₀ = L₁ = Δ = ε = δ = 1, with ‖∇f(0)‖ → ∞ along stiff quadratics (Δ fixed). Otherwise: None, same order. | L₀ > 0 → L₀ ≥ 0. This is not a real scope gain: any L₀ = 0 instance satisfies Assumption 1 with L₀ = η = min{L₁ε, δ√L₁}, and Cor. 1 then gives the same order. No bound on ‖∇f(0)‖ is needed by either result. | FMT is parameter-free. This method needs L₀, L₁, Δ, ε and δ in its updates, so it loses adaptivity. Output: FMT guarantees "some iterate"; with exact Hessians, checking ‖g_k‖ ≤ ε and λ_min ≥ −δ at each queried point turns that into a stopped output for free. So output: None. | Joint Hessian at every call, versus one Hessian per outer FMT iteration plus (f, ∇f) backtracking trials. Exact matrix-exponential flow, hitting times and a certified ball-constrained cubic solution, versus FMT's inexact subproblem conditions (53)–(54). The public theorem is limited to astronomically large d. |
| Repository: `LongTails.Theorems.PointwiseHessianModelFlow.result` ([file](../../LongTails/Theorems/PointwiseHessianModelFlow.lean), 2026-11-25). Special case: first-order stationarity only (δ = ∞). | O(1 + Δ√(L₀+L₁ε)/ε^{3/2}) → this result restricted to its ε-part. | None on the overlap; this result adds the curvature terms needed for δ < ∞. | First-order stationary point → (ε, δ)-SOSP. | Adds the curvature certificate. | Extra δ-dependent terms. |

**Reduction check and technique.** Leading terms, the L₀ = 0 case and the selected-iterate output all follow from FMT Cor. 1 by monotonicity in L₀ and an exact-Hessian check. The only gap left is the additive initial-gradient log. That gap is closed by composing two pieces:
- the repository's stopped quadratic-model flow (proof ancestry: `PointwiseHessianModelFlow`), which already removed this log for first-order accuracy;
- a standard fixed-regularization capped cubic escape step, with radius δ/(1000(L₀+δ√L₁)) chosen so that L₁r² is small.

These are joined by a per-call potential with a credit term. I found no new mechanism beyond this combination. Gratton–Jerad–Toint, Semenov–Jaggi–Doikov and Xie et al. ([arXiv:2310.17319](https://arxiv.org/abs/2310.17319), stochastic, two-point condition) are weaker or first-order only, according to FMT's Table 1 and the searches. [arXiv:2503.04712](https://arxiv.org/abs/2503.04712) uses gradient oracles under a different regularity assumption, so it is not comparable.

**Search coverage (2026-12-19).** I searched arXiv and the web for (L₀,L₁)/pointwise third-derivative growth together with SOSP, cubic Newton and trust-region methods. I read FMT v1 in HTML (no v2 was found); I did not read the GJT or Xie et al. theorem statements directly.

Discrepancies with the companion note:
- The note places k₀ in FMT eq. (41); it is defined in eq. (105).
- The note presents covering L₀ = 0 as part of the gain; the monotone reduction above shows it adds no instances.
- The note's "matching minimax law" and its link to FMT §7 concern the separate lower-bound theorem. That theorem is not assessed here; FMT §7 asks whether the √L₁/ε and L₁/δ terms are necessary.

**Conclusion**

**No: the upper bound only removes an additive logarithm in the initial gradient from the strongest prior analysis.**

The strongest baseline is Fang–Marumo–Takeda's parameter-free cubic Newton method (arXiv:2607.10741, Cor. 1). It works in the same pointwise third-derivative class, with the same SOSP criterion and exact Hessians. With known parameters it gives

  FMT: O(1 + Δ(√L₀ε^{−3/2} + √L₁/ε + L₀²/δ³ + L₁/δ) + log(1 + L₁‖∇f(0)‖/(L₀+L₁^{3/2}Δ)))
  this: O(1 + Δ(√L₀ε^{−3/2} + √L₁/ε + L₀²/δ³ + L₁/δ)).

The gain is real but appears only when the initial gradient is so large that this log exceeds the main term, for example stiff quadratics at fixed Δ and tolerances. In exchange, the method needs every problem constant in its updates and an exact flow and cubic solver at each call, where FMT is parameter-free and tolerates inexact subproblems. The claimed coverage of L₀ = 0 is not new: those functions also satisfy FMT's assumption with a tiny positive L₀, at no change in order.

The proof combines the repository's earlier model-flow step, which already removed this log for first-order accuracy, with a standard capped cubic escape step; I found no prior paper that removes this term for SOSP. What can be claimed is a known-parameter SOSP bound that keeps FMT's four leading terms and drops their initial-gradient logarithm. The paired lower bound, which is not assessed here, is where any substantive contribution would lie.

**Verdict: LIMITED OR INCREMENTAL NOVELTY**
**Confidence: medium**
