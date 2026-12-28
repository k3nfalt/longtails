# Why coarse loss reports increase the cost of corrupted gradients

The [lower theorem](CoarseValueStationarityLowerBound.lean) proves a necessary query budget for a single point with gradient norm at most $\varepsilon$. It matches the [upper theorem](CoarseValueStationarity.lean) up to universal factors. The main obstruction is that coarse values can conceal an entire family of different objectives, even if the algorithm can choose arbitrary query locations and repeat them.

## Quantifiers and range

The [high-dimensional setup](../Setups/HighDimensionalCoarseValueStationarity.lean) imports the [joint oracle model](../Setups/CoarseValueStationarity.lean). The algorithm knows $d,x_0,L,\Delta,\varepsilon,k,\eta$ and a failure allowance $\delta\in[0,1/4]$. The unknown function on $\mathbb R^d$ has $L$-Lipschitz gradient, finite infimum and initial objective gap at most $\Delta$. A clean call at $x$ returns any scalar within $\eta$ of $f(x)$ together with a repeatable $g(x)$ satisfying $\|g(x)-\nabla f(x)\|\le\varepsilon/8$. Up to $k$ joint calls may be replaced arbitrarily along any reachable history. Each repetition costs one call. The lower constructions use exact clean gradients. They therefore also establish hardness when only the scalar field is ordinarily inexact.

Write $T=L\Delta/\varepsilon^2$ and $s=\sqrt{L\min\{\eta,\Delta\}}/\varepsilon$. For $L,\varepsilon>0$, $\eta\ge0$, any integer $k\ge0$ and
$$
T\ge2^{26},\qquad
d\ge2^{32}\left(1+\left\lfloor T/2^{25}\right\rfloor\right)^4,
$$
every randomized adaptive algorithm fails on some instance at every integer call count strictly below
$$
1+\max\left\{k+\left\lfloor T/2^{25}\right\rfloor,
                \left\lfloor ks/128\right\rfloor\right\}.
$$
Failure means outer probability greater than $\delta$ of returning a point with gradient norm greater than $\varepsilon$ under the joint seed law. The objective and oracle can depend on the method and budget, independently of the realized seed. This includes zero calls, arbitrary output selection and queries outside the span of all prior answers. Both hard oracles are deterministic.

For example, $L=\varepsilon=1$, $\Delta=2^{26}$ and $d=2^{32}\cdot3^4$ permit every $k,\eta,\delta$ in the stated ranges. The upper bound holds without the dimension and large-gap conditions. On the overlap, the maximum controls the sum to within a factor of two before constants and rounding, giving $\Theta(T+k(1+s))$ with no logarithmic gap. The large dimension is used only for the clean optimization term. The smallest sufficient dimension is unresolved. There is no claim of tightness at small initial gaps, where even $x_0$ can be guaranteed accurate.

## Two independent obstructions

**Clean progress and delay.** The [chain proof](../Proofs/CoarseValueChain.lean) takes $N$ allowed calls and replies with zero pairs for the first $\min(N,k)$. The remaining $n$ calls have exact values and gradients. For $n\le\lfloor T/2^{25}\rfloor$, use a smooth nonlinear chain of length $n+1$ in a hidden ordered subset of coordinates, with a radial wall to handle large queries. The delay leaves a seed-dependent starting state independent of that subset. The [existing simulation](../Proofs/CorruptedFirstOrderHiding.lean) counts embeddings where a query or the output discovers a hidden coordinate early. On the remaining embeddings the final gradient exceeds $\varepsilon$. This adapts the [previous delayed-chain bound](CorruptedFirstOrderLowerBound.md) to every precision, including $\eta=0$. [Carmon et al., v3, Theorem 2 and §5.4](https://arxiv.org/abs/1710.11606v3) already establish order $T$ against randomized clean first-order methods with a better dimension requirement. The delay alone cannot explain any dependence on $\eta$.

**Search under masked replies.** Consider a budget beyond the first obstruction but satisfying $N\le ks/128$. Then $N>k$, $k>0$ and $s>128$. Set
$$
D=\min\{\eta,\Delta\},\quad M=\lfloor s/16\rfloor,\quad
P=D/(16\varepsilon),\quad H=8M\varepsilon .
$$
For a unit vector $e$, let $u(t)=\max(0,1-2M|\operatorname{fract}(t)-1/2|)$, let $a$ be its integral over one period and put $q(t)=at-\int_0^t u(z)\,dz$. The [pulse construction](../Proofs/CoarseValuePulse.lean) uses
$$
f_i(x)=PHq(\langle e,x\rangle/P-i/M),\qquad 0\le i<M .
$$
The [periodic estimates](../Proofs/StationarityPulse.lean) give $|q|\le1/M$ and $a\ge1/(4M)$. Thus $|f_i|\le D/2$, the initial gap is at most $D$, and the scalar zero is clean everywhere. The gradient has Lipschitz constant at most $2MH/P\le L$. Outside the support where the shifted pulse is nonzero, the gradient is the common vector $Ha e$ of norm at least $2\varepsilon$. At a given point at most one phase has a nonzero pulse. The scale $M$ must simultaneously respect the curvature, the available objective gap and the scalar precision. This is where the square root and saturation enter.

The [masking oracle](../Proofs/CoarseValueMask.lean) gives the common pair through the first $k$ visits to its exceptional region and subsequently supplies exact replies. This rule uses history and always respects the budget. Fix the algorithm seed and simulate a reference transcript of only common replies. Its visit counts sum to at most $N$. At most $N/(k+1)$ phases receive more than $k$ visits. For every other phase, induction gives exactly the reference transcript. Its output can be exceptional for at most one additional phase. Since $4N\le M(k+1)$ and $M\ge4$, at least half the phases fail for every seed. Averaging measurable supersets of the failure sets gives one phase with outer failure probability greater than $1/4$. This argument needs no measurability assumption on the method's internal maps.

## What the pair establishes

[Chewi, Bubeck and Salim, ALT 2023, §2.1 and Theorem 2](https://proceedings.mlr.press/v201/chewi23a.html) use disjoint exceptional intervals for exact gradient-only randomized search in one dimension. The repository's [stochastic search lower bound](SharpConfidenceStationarityLowerBound.md) uses periodic pulses and random masking under an unbiased variance constraint. Neither model supplies the present count of adversarial replacements with simultaneous coarse values. A hard cap on the number of faults cannot be obtained just by changing a variance or confidence parameter. The new lower argument hides the entire scalar channel within its allowed error, budgets masking by actual visits, and retains the clean complexity under the same joint oracle. The gradient-only obstruction also applies to any method that ignores the scalar field.

The paired [algorithm](../Algorithms/CoarseValueSearch.lean) uses the same precision to choose a block of order $1+s^2$ and protects it against order $1+s$ faults. See the [upper note](CoarseValueStationarity.md) for the nonlinear window estimate, the interacting dense cosine family and comparisons with replication, checkpointing and probabilistic reliability models. The general theorem permits arbitrary smooth nonconvex coupling. A one-dimensional projection suffices for the precision term, while the hidden chain supplies high-dimensional hardness. For $k\gg T/(1+s)$ the fault cost dominates. As $\eta$ ranges from the single-step scale $\varepsilon^2/L$ to $\Delta$, the necessary cost per fault grows from constant order to order $\sqrt T$. This identifies when resolving the objective more precisely has a polynomial effect on the total cost.
