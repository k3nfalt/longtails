# BatchedOrderConvex: convex optimization from capped minibatch comparison bits

[`BatchedOrderConvex.result`](../../LongTails/Theorems/BatchedOrderConvex.lean) proves the following ([setup](../../LongTails/Setups/BatchedOrderConvex.lean), [algorithm](../../LongTails/Algorithms/BatchedOrderSearch.lean)). Let f be convex and L-Lipschitz on the ball of radius R in ℝ^d. Assume the centered paired sample increments have L^q norm at most G‖x−y‖. Each query returns one bit comparing the two loss sums on up to B fresh shared IID samples. If B^{1−1/q} ≥ 2^28·GR/ε, a randomized adaptive method returns a point with f(x̂) − min f ≤ ε with probability at least 1−δ.

**Complexity**, in raw samples (each is one paired comparison of two loss evaluations). Write T = GR/ε, ℓ = 1+log(LR/ε) and e = max(2, q/(q−1)). The budget is 0 if LR ≤ ε. Otherwise:

- Coordinate branch, when B^{1−1/q} ≥ 2^27√d·T (always the case for d ≤ 4):
  N = O(d⁴ℓ² · (1+√d·T)^e · log(dℓ/δ)).
- Net branch, when 2^28T ≤ B^{1−1/q} < 2^27√d·T:
  N = O(d²·5^d·ℓ·(5^d+ℓ) · (1+T)^e · (d+log(ℓ/δ))).

If G = 0, the factor (1+κT)^e·log is replaced by 1, where κ = √d in the coordinate branch and κ = 2 in the net branch. Here d is the dimension, R the ball radius, L the Lipschitz constant of f, G the increment-moment constant, q ∈ (1,∞] the moment order, B the cap, ε the accuracy, and δ the failure probability. The output is one of the recorded centers, picked by a final tournament. Running time is not bounded and involves enumerating a net.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Kovalev–Stonyakin–Gasnikov, [arXiv:2611.19611v1](https://arxiv.org/abs/2611.19611) (14 Nov 2026), Thm 1. Prior, but only for the special case B = 1. | Impossible at every N when ε < 3LR/32 → finite N (above) once B^{1−1/q} ≥ 2^28T | Not comparable: their result is an impossibility for B = 1, and the selected theorem never covers B = 1 when ε < 2^-28·GR | Single-sample order → capped sums of up to B shared samples, under general skewed L^q increments | None | Requires the cap B^{1−1/q} ≳ GR/ε. Grouped sums are a stronger oracle. |
| Same paper, Thm 2(a) (probit model, B = 1). Special-case overlap: Gaussian linear noise, which gives q = 2 and G = σ. | Expected gap: O(C(L/σ)²·d²σ²R²/ε²) → coordinate branch O(d⁵ℓ²(σR/ε)²·log(dℓ/δ)) with probability 1−δ | Worse by about d³ℓ² on the overlap, if C(L/σ) = O(1). Their C(L/σ) is not explicit, so the comparison is unresolved. | Exact probit calibration → arbitrary (skewed, tied, uncalibrated) increments with a moment bound | Expectation → high probability with log(1/δ) cost (Markov conversion of theirs costs poly(1/δ)) | Needs a cap B ≥ (2^28σR/ε)², while theirs works with B = 1 |
| Kornilov et al., [arXiv:2502.07923v1](https://arxiv.org/abs/2502.07923v1) (Feb 2025), Remark 2 (Minibatch-CompSGD) | Õ((d/ε)^{(4κ−2)/(κ−1)}) function calls for an average gradient norm → not comparable | Not comparable: their class is smooth nonconvex with a stationarity criterion | Their objective is smooth, κ ≤ 2, and uses independent samples per side → nonsmooth convex, any q > 1, shared samples | Stationarity → objective gap | Batch-size exponent κ/(κ−1), the same as the 1/a scale here |

**Reductions and mechanism.** Standard batching does not reproduce the result, as the checks below show.

- For q ≤ 2, standard moment-contraction batching already makes each batch bit informative at cap B^{1−1/q} ≳ T.
- For q ≥ 2, Chebyshev with a cap B ≳ dT² makes every batch bit reliable. Combined with this localization scheme, it would give the same total N. So the total sample count alone is not the improvement.
- What is new is (i) an end-to-end nonsmooth-convex localization from order bits alone, and (ii) for q > 2, operating at the smaller cap T^{q/(q−1)} instead of T². Step (ii) uses weakly informative bits whose margin is controlled by truncation and Berry–Esseen ([BatchedOrderSign](../../LongTails/Proofs/BatchedOrderSign.lean)).
- I found no prior end-to-end guarantee for this oracle under general L^q noise.
- Proof ancestry, which supplies ingredients but not this guarantee: centerpoint cutting planes, random-grid subgradient approximation (van Apeldoorn et al.), and majority boosting.
- Repository comparison theorems such as [`ComparisonOrthConvex`](../../LongTails/Theorems/ComparisonOrthConvex.lean) assume exact, noiseless comparisons of smooth functions, so they do not apply.

**Search coverage (1 Dec 2026).** I searched arXiv and the web for order, comparison, dueling and ranking oracles; read the statements of Kovalev et al. Thms 1–3, Kornilov et al. v1 §3, and Jamieson–Nowak–Recht 2012 Thms 1–2 (calibrated-margin model, smooth strongly convex, not applicable); and checked repository comparison setups. Limitations:

- I did not read Saha–Koren–Mansour (ICML 2021), Chayti et al., or the OpenReview CompSGD version that the companion note cites.
- The companion note describes Kornilov's same-batch, distance-scaled increment assumption. That description matches neither arXiv v1 (independent ξ₊ and ξ₋, value moments) nor v2. This is an unverified discrepancy.
- The theorem was introduced in commit 6f66b5e4 on 1 Dec 2026, 17 days after Kovalev et al.

## Conclusion

**Yes: this is a new guarantee for a meaningful oracle where the prior literature gives only an impossibility result or calibrated special cases.** The closest baseline is Kovalev–Stonyakin–Gasnikov (Nov 2026). They show that comparing two points on a single sample can never reach accuracy below a constant fraction of LR, and they recover rates only under exact probit calibration.

The theorem shows that comparisons of sums over at most B shared samples suffice once B^{1−1/q} ≳ GR/ε, with general skewed noise and a nonsmooth convex objective. The companion lower bound shows this cap is necessary up to constants. For q > 2 the required cap, (GR/ε)^{q/(q−1)}, is polynomially below the variance-based cap (GR/ε)².

| | ε-dependence | dimension | cap needed (q > 2) |
|---|---|---|---|
| This theorem | (GR/ε)^{max(2,q/(q−1))}, matching the lower bound | d⁵ (coordinate branch) or 25^d (net branch) | (GR/ε)^{q/(q−1)} |
| Naive Chebyshev batching combined with the same search | same | same | d(GR/ε)² |

The total sample count is not an improvement: batching already gives the same order when large caps are allowed. On the probit overlap, the dimension dependence looks worse than Kovalev et al.'s d². Computation is unbounded, and the novelty is very recent, so missed concurrent work is possible.

What can be claimed is the first high-probability nonsmooth-convex guarantee from capped minibatch order bits under skewed L^q noise, at a cap that the companion lower bound shows is necessary up to constants.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
