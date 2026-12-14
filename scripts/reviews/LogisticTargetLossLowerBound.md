# Novelty assessment: `LogisticTargetLossLowerBound`

## Budget review on 14 December 2026

The [current lower bound](../../LongTails/Theorems/LogisticTargetLossLowerBound.md) keeps the exact radius, margin, first-hit criterion and public constant step. Put $\kappa=(R/\gamma)^2$, $H=\varepsilon^{-1/2}$, $L=\log H$, $G=2^{91}L$ and $x=\min(n,\kappa)$. For $n<H$ the new [first-hit comparison](../../LongTails/Proofs/LogisticTargetTable.lean) gives $T\ge 1+\lfloor D\rfloor$ with $D$ as follows. The public budget retains its original middle-row expression $\exp(\kappa^{1/3}/2)$ before rounding.

| Range | Quantity |
|---|---|
| $\kappa\ge H$ | $\kappa H/2^{720}$ |
| $\kappa<H$, $x<G$ | $\exp(x/2^{99})/2$ |
| $\kappa<H$, $x\ge G$, $\kappa<L^3$ | $\exp(L/2)$ |
| $\kappa<H$, $x\ge G$, $\kappa\ge L^3$ | $\kappa H/\exp(2^{44})$ |

In the third range, $2^{91}L\le\kappa<L^3$ already implies $L\ge2^{45}$. Thus the existing estimate $\exp(3L/4)/2^{18000}$ gives $\exp(L/2)$ directly. The [paired upper bound](../../LongTails/Proofs/LogisticTargetTable.lean) is at most $2145\exp(2L)$ there. This closes the gap in the order of $\log T$. The power of $1/\varepsilon$ remains open. The proof still uses the paired construction from [PR 313](https://github.com/k3nfalt/longtails/pull/313). The new estimate for the admissible scale takes logarithms and compares $2^{40}(\gamma/R)\sqrt{1+L}$ with $1/64$.

## Original review of 9 December 2026

The following assessment records the earlier budgets and literature search. The updated comparisons above refer to the sharper results for the optimal first-hit time.

[`result`](../../LongTails/Theorems/LogisticTargetLossLowerBound.lean) proves the following. Take separable data in ℝⁿ with exact radius R and margin γ, n ≥ 5, R²/γ² ≥ 64, and 0 < ε < log 2. Run full-batch GD from 0 with any positive constant step η chosen from (n, R, γ, ε). The algorithm freezes at the first query whose loss is at most ε. Then for every budget b ≤ D, some dataset keeps the empirical logistic loss above ε through update b. The dataset may depend on η and b. Setup: [`SeparableLogisticLossGD`](../../LongTails/Setups/SeparableLogisticLossGD.lean); the algorithm is `gd`, enforced by `allowedAlgorithm`.

**Proved necessary number of full-gradient calls** (minimax over public constant steps; first-hit time ≥ D+1). Notation: κ = R²/γ², H = ε^{-1/2}, L = log H.

| Regime | Proved necessary calls |
|---|---|
| ε ≥ 1/n² | 2⁻⁴²·(R²/γ²)·(log 2 − ε)·min(n, log(2/ε)/ε) |
| ε < 1/n², R²/γ² ≥ ε^{-1/2} | e^{-10³⁴}·R²/(γ²√ε) |
| ε < 1/n², n ≥ 2⁹¹L, L³ ≤ R²/γ² < ε^{-1/2} | 2⁻¹⁸⁰⁰⁰e^{-3·2⁴²}·R²/(γ²√ε) |
| ε < 1/n², n ≥ 2⁹¹L, 2⁹¹L ≤ R²/γ² < L³ | 2⁻¹⁸⁰⁰⁰·exp((R/γ)^{2/3}/2) |
| ε < 1/n², all other cases with R²/γ² < ε^{-1/2} | 2⁻¹⁸⁰⁰⁰·exp(min(R²/γ², n)/2⁹⁴) |

The table is a direct reading of the eight-branch `budget`. The proof of the fourth row actually gives exp(L/2)/2¹⁸⁰⁰⁰; the public budget weakens this. The constants are astronomically small. Every row except the first is 0 unless κ or n exceeds about 10³², or κH exceeds e^{10³⁴}. The first row is nontrivial once κΔ·min(n, log(2/ε)/ε) exceeds about 4·10¹².

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Wu–Bartlett–Telgarsky–Yu, [arXiv 2402.15926](https://arxiv.org/abs/2402.15926) (COLT 2024), Thm 3 | Ω(c₀(γ)/ε) steps, only for runs with nonincreasing loss, on a fixed 2-point set, c₀ inexplicit → the table above for **every** η > 0 | The prior bound does not cover non-monotone (EoS) runs, so it gives no bound over all η; that bound is new. At ε ≥ 1/n² the 1/ε dependence is replaced by an explicit κ·min(n, log(1/ε)/ε) | Monotone runs only → all positive constant steps | None | The dataset may depend on η and the budget. Wu's dataset is fixed |
| Crawshaw–Liu, [arXiv 2602.12471](https://arxiv.org/abs/2602.12471) (COLT 2026), Thm 3.10 (special case: d=2, η ≥ max(n, 32κ log(3√κ)), different target) | Time to loss 1/(8η) ≥ (n√κ+κ)/118 → for every η and fixed ε ≥ 1/n²: 2⁻⁴²κΔ·min(n, log(2/ε)/ε) | Not directly comparable (different target). When log 2 − ε ≥ 1/2 and n ≤ log(2/ε)/ε, the n-term grows by a factor of order √κ (n√κ → nκ), up to 2⁻⁴² | Large η only → all η > 0. Target tied to η → fixed ε | None | Hard instances may use up to n dimensions, not only 2 |
| Wen–Wen–Teng, [arXiv 2610.01459](https://arxiv.org/abs/2610.01459) v1 (1 Oct 2026; earlier than this result), Thm 1 / Cor 2 | Worst-case transition time Θ_{n,γ}((log η)^{n−2}) as η → ∞, γ ≤ γₙ, with inexplicit constants → exp(min(κ,n)/2⁹⁴)/2¹⁸⁰⁰⁰ for every η at fixed ε | Not comparable: theirs is asymptotic in η with unspecified n,γ dependence. This result gives explicit exponential dependence on min(κ,n) but no growth in 1/ε | Fixed n,γ with η → ∞ → explicit, uniform over all parameters | None | This result's exponential rows do not grow with ε |
| Musat–Boumal, [arXiv 2610.26748](https://arxiv.org/abs/2610.26748) v1 (19 Oct 2026), Thm 5.2 / App. E | For each N, there are η ≥ η_N and a 3-point set in ℝ³ needing more than N steps to become stable (qualitative) → quantitative ε-hitting bounds for all η | Not comparable (qualitative result; n = 3 lies outside this setup's n ≥ 5) | Qualitative → quantitative | None | Their data-dependent steps (Thm 1.4) reach any ε in O(nκ) steps. This lower bound needs η to be fixed before the data are chosen |

**Gap to upper bounds.** Wu et al. Cor. 2 and Musat–Boumal Cor. 4.2 give O(κ·max(n, ε^{-1/2})) with a public step, up to ln² in Wu. Gong–Li ([arXiv 2610.06675](https://arxiv.org/abs/2610.06675), Cor. 2.3) give C·ln^p(1/ε) with η = 1/ε and p ≈ min(rank, κ)·log κ. The paired [`LogisticTargetLoss`](../../LongTails/Theorems/LogisticTargetLoss.lean) matches rows 1–3 up to universal constants; those constants differ by as much as e^{10³⁴}. In the exponential rows the upper exponents are (κ+4) or (2n+4) times log(512nκ(1+L)), against κ/2⁹⁴ or n/2⁹⁴ here. In the fourth row the gap is exp(κ^{1/3}/2) versus min(e^{2κ+10}, O(κH)).

**Problem-class context.** These are statements about constant-step GD only. Adaptive-step GD (Zhang–Wu–Lin–Bartlett, [arXiv 2504.04105](https://arxiv.org/abs/2504.04105), Thm 2.1) reaches loss ε in about κ steps with an averaged iterate. So the result separates constant from adaptive steps; it is not a lower bound for the problem.

**Reduction and mechanism.** I found no derivation from known lower bounds: none of them quantifies over all η at a fixed ε. The mechanisms are new to this repository: retargeting hard instances between accuracy levels, a "thermal" construction, and a Brouwer/Sperner shooting argument for κ > H³. Their relation to the constructions of Wen et al. and Musat–Boumal was not checked in detail.

**Search coverage (9 Dec 2026).** I searched arXiv and COLT/PMLR for lower bounds on constant- and large-step GD for separable logistic regression. Theorem statements were read through partly summarized full-text fetches. Not verified: Tyurin's perceptron-limit paper (ID not resolved), the appendices of Gong–Li and Wen et al., and any work from Nov–Dec 2026. The result was introduced in commit d6f958d3 on 2026-12-09. The companion note matches the Lean statement. It describes matching "in order" in four rows without mentioning the astronomically different constants.

## Conclusion

**Yes: this is a new lower-bound statement, but it applies only to constant-step GD, and most rows are only asymptotic.**

The strongest prior results bound the transition time only for large η or fixed n (Crawshaw–Liu; Wen–Wen–Teng), or cover only monotone runs (Wu et al.). None bounds the minimax first-hit time to a fixed ε over all public constant steps. This theorem does, in every parameter regime:

| Regime | Proved necessary steps | Best known public-step upper bound |
|---|---|---|
| ε ≥ 1/n² | Ω(κ(log 2 − ε)·min(n, log(1/ε)/ε)) | matched up to constants |
| ε < 1/n², R²/γ² ≥ ε^{-1/2} | Ω(R²/(γ²√ε)) | O(R²/(γ²√ε)) (Musat–Boumal Cor. 4.2; Wu et al. up to ln²) — tight |
| remaining small-ε cases | exp(Ω(min(κ, n))), or exp(Ω(κ^{1/3})) in one band | exp(O(min(κ,n)·log(nκ log(1/ε)))) |

The second row shows that the accelerated Wu et al. rate cannot be beaten by any public constant step when κ ≥ ε^{-1/2}. The third row shows that exponential dependence on min(κ, n), as in Gong–Li, cannot be avoided.

The limits are serious. The universal constants (down to e^{-10³⁴}) make every row except the first vacuous for any realistic parameters. The exponents leave gaps, especially the κ^{1/3} versus κ gap in the fourth row. The bounds fail once the step may depend on the data, and adaptive steps solve the problem class in about κ steps. Priority rests on preprints from October 2026, and a later or missed preprint remains possible.

What can be claimed: the first explicit, regime-complete minimax lower bound on the steps public constant-step GD needs to reach a target logistic loss, tight up to universal constants in several regimes.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
