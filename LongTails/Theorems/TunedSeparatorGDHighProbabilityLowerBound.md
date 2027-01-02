# Random step and start do not speed up separation

[Lower theorem](TunedSeparatorGDHighProbabilityLowerBound.lean) · [Setup](../Setups/TunedSeparatorGDHighProbability.lean) · [Proof](../Proofs/TunedSeparatorRandom.lean)

## Guarantee

Take $n$ examples in $\mathbb R^d$ with exact radius $R$ and exact maximum unit margin $\gamma$. Put $g=\gamma/R$ and $\kappa=1/g^2$. Assume $d\ge4$, $n\ge25$, $\kappa\ge64$ and $0<\delta<1/1024$. The algorithm draws $(\eta,w_0)$ from any data-independent joint Borel law with $\eta>0$. Each call returns the full logistic gradient and the bit "$w$ strictly separates the examples". GD takes the step $\eta$ until the first hit and then freezes. The output is the state after the last call. For every such law and every budget

$$
T<\left\lceil n\kappa/2^{60}\right\rceil,
$$

some fixed dataset has $\Pr[w_T\text{ does not separate}]\ge1/512>\delta$. The dataset depends on the law and on $T$, but not on the draw.

**Matching upper bound.** The [deterministic upper theorem](TunedSeparatorGD.md) gives $\lfloor3n\kappa\rfloor$ calls with a step computed from the public parameters and $w_0=0$, with almost-sure success. Its assumptions hold for $d\ge4$ and $n\ge128$. In the present setup that algorithm is the point-mass law at $(\eta,0)$, and almost-sure success gives failure probability $0<\delta$. So for $d\ge4$ and $n\ge128$ the high-probability complexity of separation is $\Theta(n\kappa)$. This transfer is not formalized here.

## Construction

Use the samples $D_0,D_{1/2}$ of the [high-probability loss lower bound](SeparableLogisticLossGDHighProbabilityLowerBound.md) with one rare example: $\alpha=1/n$ and $m=\lfloor(n-1)/3\rfloor/n$, so $m\ge1/8$, $m\le\beta$ and $8\alpha\le m$ for $n\ge25$. Draw a uniform signed permutation, $\rho$ uniform on $[1,2]$ with $a=1/(8\rho)$, and $c\in\{0,1/2\}$ uniformly, independently of $(\eta,w_0)$. Write $B=\eta R^2$ and use the coordinates $X,Y,Z,U$ of that proof. Since $T<n\kappa/2^{60}$, $t\alpha g^2\le2^{-60}$ for $t\le T$. Fix a good signed permutation, so $Z_0\le X_0\le0$.

**Small steps, $B<2^{40}$.** If a run separates at $t\le T$, the rare score $B(Z_t-X_t)$ is positive. While $2BX_j\le1$, one common score is at most $1$ and its weight is at least $\sigma(-1)\ge1/4$, so $X_{j+1}\ge X_j+g^2(m/2-\alpha)$. Since $8Bt\alpha g^2\le1$, this gives $X_t\ge Z_t$, using $8\alpha\le m$: a contradiction. [Small steps](../Proofs/TunedSeparatorRandom.lean)

**Large steps, $B\ge2^{40}$.** Separation at $t\ge1$ gives the score bounds of the [barrier](../Proofs/MeanLogisticBarrier.lean). Steps 2–4 of the loss proof then show that, if both runs separate by time $T$, $|Y_0-q|<1/64$ for an integer $q\ge1$. [Signs, windows and averaging](../Proofs/RandomLogisticSigns.lean)

**Averaging.** As in Step 5 of the loss proof, for every $(\eta,w_0)$ the random sample fails with probability at least $\frac3{384}\cdot\frac78\cdot\frac12>\frac1{512}$, and Tonelli's theorem gives a fixed dataset with failure probability at least $1/512>\delta$.

## Scope

The datasets use four coordinates, so only $d\ge4$ is needed. The lower bound is specific to constant-step GD with a frozen output. The [deterministic lower bound](TunedSeparatorGDLowerBound.md) $\lfloor n\kappa/2^{21}\rfloor+1$ has a better constant. Its witness is chosen knowing the start. A random start may correlate with any fixed dataset, so here the start is handled by a random signed permutation, a random slope and a fourth row, at the cost of the constant.
