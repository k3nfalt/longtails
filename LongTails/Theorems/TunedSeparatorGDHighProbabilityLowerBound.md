# Random step and start do not speed up separation

[Lower theorem](TunedSeparatorGDHighProbabilityLowerBound.lean) · [Setup](../Setups/TunedSeparatorGDHighProbability.lean) · [Proof](../Proofs/TunedSeparatorRandom.lean)

## Guarantee

Take $n$ examples in $\mathbb R^d$ with exact radius $R$ and exact maximum unit margin $\gamma$. Put $g=\gamma/R$ and $\kappa=1/g^2$. Assume $d\ge4$, $n\ge25$, $\kappa\ge64$ and $0<\delta<1/1024$. The algorithm draws $(\eta,w_0)$ from any data-independent joint Borel law with $\eta>0$. Each call returns the full logistic gradient and the bit "$w$ strictly separates the examples". GD takes the step $\eta$ until the first hit and then freezes. The output is the state after the last call. For every such law and every budget

$$
T<\left\lceil n\kappa/2^{60}\right\rceil,
$$

some fixed dataset has $\Pr[w_T\text{ does not separate}]\ge\delta$. The dataset depends on the law and on $T$, but not on the draw.

**Matching upper bound.** The [deterministic upper theorem](TunedSeparatorGD.md) gives $\lfloor3n\kappa\rfloor$ calls with a step computed from the public parameters and $w_0=0$, with almost-sure success. Its setup assumes $d\ge3$ and $n\ge128$. In the present setup that algorithm is the point-mass law at $(\eta,0)$, and almost-sure success gives failure probability $0<\delta$. So for $d\ge4$ and $n\ge128$ the high-probability complexity of separation is $\Theta(n\kappa)$. This transfer is not formalized here.

## Construction

Use the four-row datasets of the [high-probability loss lower bound](SeparableLogisticLossGDHighProbabilityLowerBound.md) with one rare example and $\lfloor(n-1)/3\rfloor$ copies of each common row. The frequencies are $\alpha=1/n$ and $m=\lfloor(n-1)/3\rfloor/n$, so $m\ge1/8$, $m\le\beta$ and $8\alpha\le m$ for $n\ge25$. Put $N=\lceil2^{10}/g\rceil$. The list has $768N$ datasets: 128 frames, and in each frame two copies with $c=0$ and one with $c=1/2$ at each of the $2N$ slopes. Write $B=\eta R^2$ and use the coordinates $X,Y,Z,U$ of that proof. For the realized $w_0$, pick the frame in which $w_0$ is oriented as there, in particular $Z_0\le X_0\le0$. We show that, for each draw, at least $N$ of the $768N$ datasets do not separate at any time $t\le T$. Then some dataset fails with probability at least $1/768>\delta$.

Since $\alpha=1/n$ and $T<n\kappa/2^{60}$, we have $t\alpha g^2\le2^{-60}$ for $t\le T$. At $t=0$ the rare score $B(Z_0-X_0)$ is nonpositive. Suppose some dataset separates at a time $1\le t\le T$. Then every score is positive, in particular the rare score $B(Z_t-X_t)$. Each update raises $Z$ by at most $3\alpha g^2$ and lowers $X$ by at most $\alpha g^2$. Hence, for $j\le t$,

$$
X_j\le X_t+t\alpha g^2<Z_t+t\alpha g^2\le Z_0+4t\alpha g^2\le4t\alpha g^2 .
$$

**Small steps, $B<2^{40}$.** Here $8Bt\alpha g^2\le2^{-17}\le1$. The two common scores sum to $4BX_j\le2$, so one of them is at most $1$ and its logistic weight is at least $\sigma(-1)\ge1/4$. By the update of $X$, for $j<t$,

$$
X_{j+1}\ge X_j+g^2(m/2-\alpha).
$$

Thus $X_t\ge X_0+tg^2(m/2-\alpha)$. Together with $X_t<Z_t\le X_0+3t\alpha g^2$ this gives $m<8\alpha$, a contradiction. So no dataset in the frame separates. [Small steps](../Proofs/TunedSeparatorRandom.lean)

**Large steps, $B\ge2^{40}$.** Separation implies the score bounds that the [barrier](../Proofs/MeanLogisticBarrier.lean) uses: the two common scores are at least $-B/2^{29}$ and the rare score is at least $-B/2^{32}$. With $t\alpha g^2\le2^{-60}$, the [oscillation](../Proofs/MeanLogisticSwing.lean), [first update](../Proofs/MeanLogisticStarts.lean) and [pairing](../Proofs/MeanLogisticCover.lean) arguments of the loss proof apply unchanged. Either at each slope the dataset with $c=0$ or the one with $c=1/2$ fails, or one dataset of each slope pair fails, or $Z_0<-2^{-26}$ and the barrier rules out every slope.

## Scope

The datasets use four coordinates, so only $d\ge4$ is needed. The lower bound is specific to constant-step GD with a frozen output. The [deterministic lower bound](TunedSeparatorGDLowerBound.md) $\lfloor n\kappa/2^{21}\rfloor+1$ has a better constant. Its witness assumes $w_0=0$. A random start may correlate with any fixed dataset, so here the start is handled by 128 orientations and a fourth row, at the cost of the constant.
