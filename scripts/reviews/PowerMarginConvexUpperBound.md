# Novelty review: PowerMarginConvexUpperBound

[`result`](../../LongTails/Theorems/PowerMarginConvexUpperBound.lean) proves the following. Let `f` be convex and `G`-Lipschitz on the Euclidean unit ball of `ℝ^d` (any `d ≥ 1`, nonsmooth allowed). Each query compares two feasible points and returns one IID bit with signed mean `ψ(f(x)−f(y))`. The unknown link satisfies `|ψ| ≤ 1`, the margin `(ψ(t)−ψ(−t))/2 ≥ κt^β` on `(0,ρ]`, and `|arcsin ψ(t) − arcsin ψ(0)| ≤ K|t|^β` on `|t| ≤ z₀`, with `0<β<2`, `ρ ≤ 1`, `z₀ ≤ 2`. Then [`PowerMarginPolicy.optimize`](../../LongTails/Algorithms/PowerMarginPolicy.lean) returns one feasible point with expected objective gap at most `ε` ([setup](../../LongTails/Setups/PowerMarginConvex.lean)). The algorithm knows `d,G,β,κ,K,ρ,z₀,ε`; the setup has no `allowedAlgorithm` restriction, which is appropriate here.

**Complexity.** The budget is `0` if `G ≤ ε`. Otherwise write `r = min(1, ρ/(2G))`, `m = min(ε,ρ)`, `ℓ = log(2dG/(rε))`. Then `N = O(min{N_cut, N_rank, N_chord})`, where `N_chord` is available only for `β > 1`:

```
N_cut   = d^(7+12β) ℓ⁴ / (κ² r^(1+2β) ε^(2β))
N_rank  = ℓ^(4+4max(β,1)) / (r κ²) · [ (G√d/ε)^(2max(β,1)) d^β / m^(2β) + G² d / (ε² (rε)^(2β)) ]
N_chord = log^19(d/(c α² ε)) · [ d² / (α⁵ c^118 ε⁴) + d / (α⁹ c^204 ε⁸) ]
          α = min(1, min(ρ,z₀)/(2G)),  c = min{1/64, κ/16, κ/(8K), (κ/(16K))^(1/(β−1))/8}
```

At fixed link and Lipschitz constants this reads `Õ(min{d^(7+12β)ε^(−2β), d^(1+β)ε^(−2−2β)})` for `β ≤ 1`, and `Õ(min{d^(7+12β)ε^(−2β), d^(2β)ε^(−4β), d²ε⁻⁴ + dε⁻⁸})` for `β > 1`. `K` and `z₀` enter only `N_chord`, whose constant degenerates as `β ↓ 1`.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| Kovalev–Stonyakin–Gasnikov, [arXiv 2611.19611v2](https://arxiv.org/abs/2611.19611) (16 Dec 2026, prior), Thm 5 / Table 1. *Special case `β = 1`:* link `λt` plus remainder `≤ LT²`, `λ > 0`. | `O(d³/ε⁴)` (Table 1 rate `d^(3/4)N^(−1/4)`, other constants fixed) → `Õ(min{d²/ε⁴, d¹⁹/ε²})` | Factor `d/ℓ⁸` for all `ε ≤ ρ`; accuracy exponent `4 → 2` once `ε ≤ d^(−8)`, up to logs. | Linearizable link → any link with a local linear margin and envelope (oscillation allowed). Queries in an enlarged domain → feasible queries only. | Averaged iterate → one returned point; both expected gap. | Needs the envelope constant `K` only for `N_chord`. Their Thm 3 on *exactly linear* links gives `Õ(d³/ε²)`, better than this result on that subclass whenever `ε < d^(−1/2)`, by a factor `min{1/(dε²), d¹⁶}`. |
| Saha–Koren–Mansour, [ICML 2025](https://proceedings.mlr.press/v267/saha25a.html), Thm 2 (arXiv 2210.02562v1 Thm 3; prior). *Special case:* `L`-smooth convex `f`, differentiable odd link with `ρ′ ≥ cp\|t\|^(p−1)`, `1 ≤ p = β < 2`. | `O(d^(2β+1) L^(2β) /(c² ε^(4β)))` at diameter 2 → `Õ(min{d^(2β)ε^(−4β), d²ε⁻⁴+dε⁻⁸, d^(7+12β)ε^(−2β)})` | At least a factor `d` up to logs; `ε^(−4β) → ε^(−4)` when `d ≥ ε⁻⁴`; `ε^(−4β) → ε^(−2β)` when `ε^(2β) ≤ d^(−6−10β)`. | Smooth → nonsmooth Lipschitz; differentiable odd link → pointwise conditions; orders `β < 1` become covered. | "Some iterate is good" → a single returned point. | Adds the upper envelope `K`; unit ball only. |
| Jamieson–Nowak–Recht, [NeurIPS 2012](https://arxiv.org/abs/1209.2434), Thm 2 (prior). *Special case:* strongly convex, smooth, unconstrained; same lower margin with `β = κ_JNR − 1 > 0`. | `Õ(d^(1+2β) ε^(−2β))` → `Õ(d^(7+12β) ε^(−2β))` at small `ε` | **Worse on that class:** same accuracy exponent, dimension power `1+2β → 7+12β`. | Strong convexity and smoothness removed; boundary minimizers covered. | Their method adapts to unknown order; here `β,κ` are inputs. | Domains differ (unconstrained vs ball), so the overlap is informal. |

Repository results: [`LocalReferenceDueling.result`](../../LongTails/Theorems/LocalReferenceDueling.lean) (2026‑11‑19) gives `O(d²/ε²)` for strongly convex smooth objectives with slope‑bounded links (order 1), which beats this result on that overlap. [`FlatPreferenceConvexUpperBound.result`](../../LongTails/Theorems/FlatPreferenceConvexUpperBound.lean) (2026‑12‑01) covers integer orders `q ≥ 2` with two‑sided increment control: a disjoint order range, not comparable.

**Scope example.** `f(x) = G·max_i |x_i|` and `ψ(t) = κ·sign(t)|t|^β` for `|t| ≤ ρ`, zero outside, with `κρ^β ≤ 1`: the margin holds with equality, and `arcsin(κ|t|^β) ≤ (π/2)κ|t|^β` gives `K = πκ/2`. For `β ≠ 1` this instance lies outside every table row.

**Reduction check.** Amplifying a comparison at gap `e` costs about `log/(κe^β)²` bits, so `N_cut` would follow from an exact‑comparison cutting‑plane method for *nonsmooth* convex functions that tolerates wrong answers at gaps below `e`; the comparison cutting planes I found ([Richtárik–Mahran, arXiv 2611.29533](https://arxiv.org/abs/2611.29533), Prop. E.1; Karabag et al.) need smoothness, and I could not verify whether Protasov (1996) is comparison‑only or tolerant. The rank and chord rates have no reduction I could construct: regularization shifts the argument of the unknown `ψ`, and averaging comparisons averages `ψ`, not gaps. Proof ancestry: centroid/volume cutting planes, multilevel randomized estimators, sphere/grid smoothing.

**Search coverage.** 2026‑12‑31 UTC: arXiv and proceedings searches on dueling/comparison convex optimization; the theorem was introduced in commit `f5360701` the same day. Read via HTML: JNR statements, Saha v1 (ICML numbering and footnote 3 unverified), Kovalev v2 definitions and Table 1 (the text of Thm 5 was only summarized; the note quotes `dN^(−1/4)` as displayed, Table 1 says `d^(3/4)N^(−1/4)`, and I used the stronger). The companion note omits JNR, the natural precedent for the `ε^(−2β)` exponent. I did not audit the paired [lower bound](../../LongTails/Theorems/PowerMarginConvexLowerBound.lean) or run a build.

## Conclusion

**Yes: it covers nonsmooth convex objectives under power‑margin comparison feedback of any order below two, and improves the proved bounds of the closest prior methods where they apply.**

The strongest prior guarantee for nonsmooth objectives is Kovalev–Stonyakin–Gasnikov (December 2026), which needs a link with a positive linear slope. On that class, at fixed constants:

| | comparisons | output |
|---|---|---|
| Kovalev et al., linearizable link | `d³/ε⁴` | averaged iterate |
| this result, `β = 1` | `min{d²/ε⁴, d¹⁹/ε²}` up to logs | one returned point |

For orders `β ≠ 1` I found no earlier guarantee without smoothness. Saha–Koren–Mansour need a smooth objective and `β ≥ 1`, and their `d^(2β+1)ε^(−4β)` is improved here by at least a factor `d`. A simple example, a maximum of coordinates observed through a signed‑power link, shows such nonsmooth instances satisfy every assumption.

The result loses in two places. On strongly convex smooth problems, Jamieson–Nowak–Recht already had the `ε^(−2β)` accuracy exponent with dimension power `1+2β` instead of `7+12β`, and the repository's `LocalReferenceDueling` gives `d²/ε²` at order one. For exactly linear links, Kovalev et al.'s `d³/ε²` is better whenever `ε < d^(−1/2)`.

The comparisons prove the gains; priority rests on a search, not a proof. The open point is whether the `ε^(−2β)` term follows from amplification plus an existing noise‑tolerant comparison cutting plane for nonsmooth functions; I found none, but could not read Protasov's method. What can be claimed is the first expected‑gap guarantee for nonsmooth convex optimization from feasible comparisons under a local power margin with `0<β<2`, with rates improving Saha et al. and Kovalev et al. on their classes by polynomial factors.

**Verdict: SUBSTANTIVE NOVELTY SUPPORTED**
**Confidence: medium**
