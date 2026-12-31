# A logistic GD lower bound uniform over joint laws of step and initialization

[Lower theorem](SeparableLogisticLossGDHighProbabilityLowerBound.lean) · [Setup and permitted algorithms](../Setups/SeparableLogisticLossGDHighProbability.lean) · [Upper theorem](SeparableLogisticLossGDHighProbability.lean) · [Upper algorithm](../Algorithms/RandomLogisticBall.lean)

## Guarantee

For signed rows $x_i$ in $\mathbb R^d$, use average logistic loss $F(w)=n^{-1}\sum_i\log(1+e^{-\langle w,x_i\rangle})$. As in [PR #323](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Setups/SeparableLogisticLossGD.lean), the exact maximum row norm $R$ and exact maximum unit-vector margin $\gamma$ are public. Assume $0<\gamma\le R$, $\kappa=(R/\gamma)^2\ge64$, $n\ge5$, $d\ge4$ (PR #323 assumes $d\ge n$) and $0<\varepsilon<\log 2$. Absorbing labels preserves both the radius and all signed scores.

For each public parameter choice, including $0<\delta<1/1024$, allow any data-independent joint Borel law of $(\eta,w_0)$ with $\eta>0$. Each call gives the full gradient and the bit $F(w)\le\varepsilon$. GD takes the same step $\eta$ on every miss, freezes on a hit and returns the state after the last call. Write $\Delta=\log 2-\varepsilon$, $L=\log(2/\varepsilon)$ and $M=\min\{n,L/\varepsilon\}$. For every such law and every integer budget

$$
T<\left\lceil\kappa\Delta M/2^{100}\right\rceil,
$$

some fixed sample has $\Pr[F(w_T)>\varepsilon]\ge1/512>\delta$. The [execution proof](../Proofs/MeanLogisticExecution.lean) includes time zero and the final update, and relates failure to missing at **all** times through $T$ on the unfrozen path. Thus the [upper cost](SeparableLogisticLossGDHighProbability.md) $\lceil 2^{17}\kappa\Delta M\rceil$ confirms the conjectured order $\Theta(1+\kappa\Delta M)$ for the full accuracy range at high confidence. The constants are loose. The confidence cutoff is sufficient and may be improvable. At $\delta=1$, a Gaussian start gives strictly positive success probability at zero calls on every sample by continuity and separability.

## What changes from the zero-start lower bound?

The rare row and slow progress in its private direction come from [the three-row construction in #323](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Proofs/SeparableLogisticRareGeometry.lean). In fact, for $\varepsilon\le1/512$, [its lemma exists_hard](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Proofs/SeparableLogisticHardInstance.lean) already gives a single sample for every positive step at zero initialization at the order considered here. Randomizing the step alone cannot evade that lemma.

The [old dynamics](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Proofs/TunedSeparatorDynamics.lean) use common slopes $2b,-b$. Their initial sigmoid weights are exactly $1/2$, placing the normalized transverse coordinate at $1/2$ after one update. With an arbitrary start the two weights may be nearly zero and one, so this starting condition disappears. Translating the iterate to zero introduces offsets in the logistic scores. A hard sample chosen separately for each offset also gives no probability bound for any one sample.

We use symmetric common slopes, a fourth row with its own coordinate, a random signed permutation of the first four coordinates and a random slope. A new invariant treats both a long initial approach from an unknown transverse coordinate and the subsequent oscillation. For **each pair** $(\eta,w_0)$ the random sample defeats the run with probability above $1/512$. This allows arbitrary correlation, unbounded support and atoms.

### Why rotating the three old rows can fail

Here is a diagnostic for the old example alone. Take $R=1$, $n=5$, $g=\gamma\le1/8$, $b=\sqrt{1-4g^2}/2$, and frequencies $2/5,2/5,1/5$ on $(2g,2b,0),(2g,-b,0),(-g,0,\sqrt3g)$. Start at $\sqrt\eta\,s$ for a standard Gaussian $s$ and let $\eta$ grow at fixed $g$. With probability tending to one as $g\downarrow0$, the two common scores initially have opposite signs and the rare score is nonzero. Indeed $b|s_2|>2g|s_1|$ suffices for opposite signs. This probability is invariant under rotating the rows.

On that event write $\rho$ for the indicator that the rare score starts negative. Replace each sigmoid weight temporarily by the indicator of a negative score. In units of $2b\eta/5$ the cumulative transverse displacements at times $1,2,3$ are either $(-1,1,0)$ or $(2,1,0)$. To check this, while one common row fires at each step and the rare row fires after the first step, the axial displacement at time $j=1,2,3$ is $\eta g(4j-(\rho+j-1))/5$. At $j=1,2$ its common-score contribution is at most $16\eta g^2/5<2\eta b^2/5$, so the transverse displacement determines which common row fires next. At all three times the rare score has changed by $4\eta g^2(\rho-1)/5$, keeping it negative even when the change vanishes. At time three both common scores are positive. After one more rare update the axial displacement is $\eta g(9-\rho)/5$ and the rare score has changed from its initial value by $4\eta g^2\rho/5$, so all scores tend to positive infinity.

These signs hold for sufficiently large $\eta$ for each such $s$. Every absolute score at these five times is at least a positive multiple of $\sqrt\eta$, including when the order-$\eta$ terms cancel. The actual logistic iterates differ from these indicator iterates by $o(1)$ by induction over four steps, since each update error is at most $\eta e^{-C\sqrt\eta}$ for some $C>0$ depending on $g,s$. Thus for any fixed target, by first choosing $g$ small and then the step large, even a randomly rotated copy of this sample can be solved with probability arbitrarily close to one. This illustrates a limitation of the prior construction. The formal lower bound below uses a different family throughout.

## Construction and proof

The proof is Appendix F.3 of the paper; the Lean steps carry the same numbers. Put $g=\gamma/R$, $h=\eta R^2$ and $\lambda=\log(2/\varepsilon)$. [Parameters](../Proofs/RandomLogisticLower.lean):

$$
r=\min\{\lfloor n/5\rfloor,\lceil16n\varepsilon/\lambda\rceil\},\quad \alpha=\frac rn,\quad m=\frac{\lfloor(n-r)/3\rfloor}n,\quad\beta=1-2m-\alpha .
$$

They give $m\ge1/8$, $\beta\ge m$, $\varepsilon\le16\alpha\lambda$, $16\varepsilon\le\alpha\lambda$ for $\varepsilon\le2^{-11}$, and $T\alpha g^2\le2^{-60}$. For a slope $1/16\le a\le1/8$ and $c\in\{0,1/2\}$, the sample $D_c$ has the rows, divided by $R$, with frequencies $m,m,\alpha,\beta$,

$$
(2g,a,0,0),\quad(2g,-a,0,0),\quad(-g,0,\sqrt3g,0),\quad(2g,-sa,0,b),\qquad s=cm/\beta,\ b=\sqrt{1-4g^2-s^2a^2}.
$$

All four have score $g$ along $(1/2,0,\sqrt3/2,0)$, which gives [exact radius and margin](../Proofs/MeanLogisticFamily.lean). The balanced sample $D_{\rm bal}$ uses the rows $(g,\pm\sqrt{1-g^2},0,0)$ and $(g,0,0,0)$ with the same multiplicities.

**Random choices.** Independently of $(\eta,w_0)$: a uniform signed permutation of the first four coordinates (384 of them), $\rho$ uniform on $[1,2]$ with $a=1/(8\rho)$, and a uniform sample among $D_0,D_{1/2}$, and $D_{\rm bal}$ if $\varepsilon\ge2^{-11}$. For every $w_0$, at least three signed permutations are good: $z_0\le x_0\le0\le-u_0\le y_0$. [Signs](../Proofs/RandomLogisticSigns.lean)

**Step 1 (huge step).** If all runs hit by time $T$ on a good signed permutation, then $h>2^{40}\lambda$. For $\varepsilon\ge2^{-11}$ the balanced sample gives $2\Delta\le Thg^2$, impossible for $h\le2^{40}\lambda$. For $\varepsilon<2^{-11}$ a hit on $D_0$ needs both common scores at least $\lambda/2$ and the rare score at least $-\lambda/16$, while $\sqrt3gz_t\le3h t\alpha g^2$.

**Step 2.** With $h>2^{40}\lambda$, a hit forces the common scores to be at least $-h/2^{29}$ and the rare score at least $-h/2^{32}$. The [barrier](../Proofs/MeanLogisticBarrier.lean) then gives $|Y_t|<1/128$ and $|X_j|\le2^{-29}$ for all $j\le t$, in the units $X=gx/h$, $Y=y/(hma)$, $Z=\sqrt3gz/h$, $U=bu/h$.

**Step 3.** With $k=ma^2$ and $K=hk\ge2^{29}$, the [transverse update](../Proofs/MeanLogisticDynamics.lean) is $Y'=Y+\sigma(-K(H+Y))-\sigma(-K(H-Y))-cV$ with $|H|\le1/1024$. If $j+1/64\le|Y|\le j+1-1/64$, the [band invariant](../Proofs/MeanLogisticOscillation.lean)
$$
j+1/128\le|Y|\le j+1-1/128-e^{-K/4}-(1-e^{-j})/256
$$
holds with $j$ decreasing to $0$ and staying there, so $|Y_t|\ge1/128$. [Swing](../Proofs/MeanLogisticSwing.lean)

**Step 4.** If both $D_0$ and $D_{1/2}$ hit, then $|Y_0-q|<1/64$ for an integer $q\ge1$: $q=0$ is excluded because the two values of $Y_1$ differ by $V_0/2\in[1/4,1/2]$, so one of them is at distance at least $1/8$ from every integer (`far_split`), hence at least $1/64$. [First update](../Proofs/MeanLogisticStarts.lean)

**Step 5.** $Y_0=\rho Y_*$ with $Y_*$ independent of $\rho$, so the windows $|\rho Y_*-q|<1/64$, $q\ge1$, have total measure at most $1/8$. For every $(\eta,w_0)$ the random sample fails with probability at least $\frac3{384}\cdot\frac78\cdot\frac13>\frac1{512}$. The failure set is jointly measurable in $(\eta,w_0,\rho)$, so Tonelli's theorem gives a fixed member of the family with failure probability at least $1/512>\delta$.

## Scope relative to other lower bounds

[Zhang et al., Theorem 3.2](https://arxiv.org/pdf/2504.04105v2) give a separator lower bound $\min\{\log n/(8\log 2),1/(30g^2)\}$ for batch span methods for $n>16$, $0<g<1/6$, choosing the sample after a fixed start. A loss below $\log(2)/n$ implies separation, but the separator bound alone misses the $n\kappa$ regime. [Crawshaw and Liu, Theorem 3.1](https://arxiv.org/pdf/2602.12471v2) give $\Omega(n/g+1/g^2)$ for stable entry from zero in dimension two with a sufficiently large step and a threshold tied to that step. Neither comparison addresses arbitrary joint laws at a prescribed target. The [deterministic table in #323](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Theorems/LogisticTargetLossRefinedLowerBound.lean) can be much larger for $n<1/\sqrt\varepsilon$. Its extra precision cost disappears in the present high-probability model. The lower bound is specific to constant-step GD and its frozen output. Loss-adaptive steps with averaging can reach small risk in $O(\kappa)$ steps by [Zhang et al., Theorem 2.1](https://arxiv.org/pdf/2504.04105v2).
