# A logistic GD lower bound uniform over joint laws of step and initialization

[Lower theorem](SeparableLogisticLossGDHighProbabilityLowerBound.lean) · [Setup and permitted algorithms](../Setups/SeparableLogisticLossGDHighProbability.lean) · [Upper theorem](SeparableLogisticLossGDHighProbability.lean) · [Upper algorithm](../Algorithms/JointLogistic.lean)

## Guarantee

For signed rows $x_i$ in $\mathbb R^d$, use average logistic loss $F(w)=n^{-1}\sum_i\log(1+e^{-\langle w,x_i\rangle})$. As in [PR #323](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Setups/SeparableLogisticLossGD.lean), the exact maximum row norm $R$ and exact maximum unit-vector margin $\gamma$ are public. Assume $0<\gamma\le R$, $\kappa=(R/\gamma)^2\ge64$, $n\ge5$, $d\ge4$ (PR #323 assumes $d\ge n$) and $0<\varepsilon<\log 2$. Absorbing labels preserves both the radius and all signed scores.

For each public parameter choice, including $0<\delta<1/1024$, allow any data-independent joint Borel law of $(\eta,w_0)$ with $\eta>0$. Each call gives the full gradient and the bit $F(w)\le\varepsilon$. GD takes the same step $\eta$ on every miss, freezes on a hit and returns the state after the last call. Write $\Delta=\log 2-\varepsilon$, $L=\log(2/\varepsilon)$ and $M=\min\{n,L/\varepsilon\}$. For every such law and every integer budget

$$
T<\left\lceil\kappa\Delta M/2^{100}\right\rceil,
$$

some fixed sample has $\Pr[F(w_T)>\varepsilon]\ge\delta$. The [execution proof](../Proofs/MeanLogisticExecution.lean) includes time zero and the final update, and relates failure to missing at **all** times through $T$ on the unfrozen path. Thus the [upper cost](SeparableLogisticLossGDHighProbability.md) $\lceil 2^{17}\kappa\Delta M\rceil$ confirms the conjectured order $\Theta(1+\kappa\Delta M)$ for the full accuracy range at high confidence. The constants are loose. The confidence cutoff is sufficient and may be improvable. At $\delta=1$, a Gaussian start gives strictly positive success probability at zero calls on every sample by continuity and separability.

## What changes from the zero-start lower bound?

The rare row and slow progress in its private direction come from [the three-row construction in #323](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Proofs/SeparableLogisticRareGeometry.lean). In fact, for $\varepsilon\le1/512$, [its lemma exists_hard](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Proofs/SeparableLogisticHardInstance.lean) already gives a single sample for every positive step at zero initialization at the order considered here. Randomizing the step alone cannot evade that lemma.

The [old dynamics](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Proofs/TunedSeparatorDynamics.lean) use common slopes $2b,-b$. Their initial sigmoid weights are exactly $1/2$, placing the normalized transverse coordinate at $1/2$ after one update. With an arbitrary start the two weights may be nearly zero and one, so this starting condition disappears. Translating the iterate to zero introduces offsets in the logistic scores. A hard sample chosen separately for each offset also gives no probability bound for any one sample.

We use symmetric common slopes, a fourth row with its own coordinate, and a finite set of slopes and orientations. A new invariant treats both a long initial approach from an unknown transverse coordinate and the subsequent oscillation. A constant fraction of the resulting list defeats **each pair** $(\eta,w_0)$. This allows arbitrary correlation, unbounded support and atoms.

### Why rotating the three old rows can fail

Here is a diagnostic for the old example alone. Take $R=1$, $n=5$, $g=\gamma\le1/8$, $b=\sqrt{1-4g^2}/2$, and frequencies $2/5,2/5,1/5$ on $(2g,2b,0),(2g,-b,0),(-g,0,\sqrt3g)$. Start at $\sqrt\eta\,s$ for a standard Gaussian $s$ and let $\eta$ grow at fixed $g$. With probability tending to one as $g\downarrow0$, the two common scores initially have opposite signs and the rare score is nonzero. Indeed $b|s_2|>2g|s_1|$ suffices for opposite signs. This probability is invariant under rotating the rows.

On that event write $\rho$ for the indicator that the rare score starts negative. Replace each sigmoid weight temporarily by the indicator of a negative score. In units of $2b\eta/5$ the cumulative transverse displacements at times $1,2,3$ are either $(-1,1,0)$ or $(2,1,0)$. To check this, while one common row fires at each step and the rare row fires after the first step, the axial displacement at time $j=1,2,3$ is $\eta g(4j-(\rho+j-1))/5$. At $j=1,2$ its common-score contribution is at most $16\eta g^2/5<2\eta b^2/5$, so the transverse displacement determines which common row fires next. At all three times the rare score has changed by $4\eta g^2(\rho-1)/5$, keeping it negative even when the change vanishes. At time three both common scores are positive. After one more rare update the axial displacement is $\eta g(9-\rho)/5$ and the rare score has changed from its initial value by $4\eta g^2\rho/5$, so all scores tend to positive infinity.

These signs hold for sufficiently large $\eta$ for each such $s$. Every absolute score at these five times is at least a positive multiple of $\sqrt\eta$, including when the order-$\eta$ terms cancel. The actual logistic iterates differ from these indicator iterates by $o(1)$ by induction over four steps, since each update error is at most $\eta e^{-C\sqrt\eta}$ for some $C>0$ depending on $g,s$. Thus for any fixed target, by first choosing $g$ small and then the step large, even a randomly rotated copy of this sample can be solved with probability arbitrarily close to one. This illustrates a limitation of the prior construction. The formal lower bound below uses a different family throughout.

## Construction and proof

Use the same samples and the same loss estimates as the [expectation lower bound](SeparableLogisticLossGDExpectationLowerBound.md). Put $g=\gamma/R$, $B=\eta R^2$, $e=\min\{2^{-11},4096\varepsilon\}$ and $\ell=\log(2/e)$. Set $r=\min\{\lfloor n/5\rfloor,\lceil16ne/\ell\rceil\}$, $\alpha=r/n$, $m=\lfloor(n-r)/3\rfloor/n$ and $\beta=1-2m-\alpha$. The [multiplicity bounds](../Proofs/MeanLogisticScales.lean) give $\beta\ge m\ge1/8$, $16e\le\alpha\ell$ and $t\alpha g^2\le2^{-60}$ through time $T$. In a signed coordinate frame take the following rows divided by $R$, with respective frequencies $m,m,\alpha,\beta$.

$$
(2g,a,0,0),\quad(2g,-a,0,0),\quad(-g,0,\sqrt3g,0),\quad(2g,-qa,0,b_0).
$$

Write $D_c(a)$ for this sample. Here $1/16\le a\le1/8$, $c\in\{0,1/2\}$, $q=cm/\beta$ and $b_0=\sqrt{1-4g^2-(qa)^2}$. The fourth row has unit normalized norm. All four have projection $g$ on $v=(1/2,0,\sqrt3/2,0)$, and weights $1/4,1/4,1/2$ on the first three give $gv$. This proves [exact radius and margin](../Proofs/MeanLogisticFamily.lean). These interacting nonlinear examples embed in every allowed dimension. Among [128 frames](../Proofs/MeanLogisticOrientations.lean) one puts the initial coordinates $(x,y,z,u)$ in the region $z\le x\le0$, $-z\ge y\ge-u\ge0$ by signs and permutations of the first four coordinates.

**Small steps.** Suppose $B<2^{40}\ell$ and $\varepsilon\le 2^{-23}$. A loss at most $e=4096\varepsilon$ requires both common scores at least $\ell/2$. Thus $\gamma x_t\ge\ell/4$. The rare score must be at least $-\ell/16$ since $16e\le\alpha\ell$. But $\sqrt3\gamma z_t\le3Bt\alpha g^2\le\ell/16$, so the rare score is at most $-3\ell/16$. [Small-step proof](../Proofs/MeanLogisticSmallSteps.lean) For larger targets we will use two balanced samples below.

**Large steps.** For $B\ge 2^{40}\ell$ use coordinates

$$
X=\gamma x/B,\qquad Z=\sqrt3\gamma z/B,\qquad Y=Ry/(Bma),\qquad U=b_0Ru/B.
$$

Put $k=ma^2$, $K=Bk$ and $H=2X/k$. The scores are $B(2X\pm kY)$, $B(-X+Z)$ and $B(2X-qkY+U)$. Each update increases $Z$ by at most $3\alpha g^2$, decreases $X$ by at most $\alpha g^2$ and never decreases $U$. A loss at most $\alpha B/2^{32}$ would force the two common scores to be at least $-B/2^{29}$ and the rare score at least $-B/2^{32}$. Using $Z_0\le X_0\le0$, the [resulting bounds](../Proofs/MeanLogisticBarrier.lean) force $Z_0\ge-2^{-26}$, $|Y_t|<1/128$ and $|X_j|\le2^{-26}$ for **every** $j\le t$. Thus $|H|\le1/1024$ throughout that prefix.

With $V$ the sigmoid of the negative fourth score, the [transverse update](../Proofs/MeanLogisticDynamics.lean) is

$$
Y'=Y+\sigma(-K(H+Y))-\sigma(-K(H-Y))-cV.
$$

Suppose $|Y|$ lies in $[j+1/64,j+1-1/64]$ for some integer $j\ge0$, with either $c=0$ or both $j\le1$ and $U\ge5k$. On the putative prefix, the [oscillation proof](../Proofs/MeanLogisticOscillation.lean) maintains

$$
j+1/128\le |Y|\le j+1-1/128-e^{-K/4}-(1-e^{-j})/256
$$

as $j$ decreases by one down to zero and stays there. Indeed $K\ge2^{24}$ and [the fourth term](../Proofs/MeanLogisticSwing.lean) has magnitude at most $e^{-K(|Y|+1)}$. Writing $|Y'|=\big||Y|-1+D\big|$, the residual satisfies $e^{-K(|Y|+1/1024)}/4\le D\le3e^{-K(|Y|-1/1024)}$. The $j$-dependent slack absorbs the errors on the way down. At $j=0$ the lower bound on $D$ near the left endpoint and the upper bound near the right keep the reflection inside the interval indefinitely. This contradicts the necessary final bound on $|Y_t|$.

**Entering the interval and counting failures.** Let $N=\lceil 2^{10}/g\rceil$ and use the slopes $a_i=(1/8)/(1+i/(2N))$ for $0\le i<2N$. The samples $D_0(a_i)$ and $D_{1/2}(a_i)$ share $X,Y,Z$ and differ only in the fourth row. Let $y_*$ be $Y_0$ at $a=1/8$, so that $Y_0=y_*(1+i/(2N))$ at $a_i$.

* If $y_*<1/8$, then $0\le Y_0<1/4$ at every slope. If $Y_0$ is at least $1/64$ from every integer, $D_0(a_i)$ fails from time zero. Otherwise $Y_0\le1/64$. Compare the first updates of $D_0(a_i)$ and $D_{1/2}(a_i)$. The initial fourth weight is at least $1/2$, so the two values of $Y_1$ differ by between $1/4$ and $1/2$, and one is at least $1/64$ from every integer. Here $U_1\ge5k$ and $|Y_1|\le2$. Time zero already fails by the tangent inequality. So one of the two samples fails at each slope. [First update](../Proofs/MeanLogisticStarts.lean) · [Choice](../Proofs/MeanLogisticCover.lean)
* Otherwise use $D_0(a_i)$. If $Z_0<-2^{-26}$ the barrier rules out every slope. Otherwise orientation gives $4y_*\le N$. Pair each $i<N$ with $i+\min\{N,\lceil N/(2y_*)\rceil\}$. The initial transverse coordinates differ by between $1/16$ and $3/4$, so one member of each pair fails. [Pairing](../Proofs/MeanLogisticMesh.lean) · [Coverage](../Proofs/MeanLogisticCover.lean)

**From one draw to a fixed sample.** For each of the 128 frames and each of the $2N$ slopes list two copies of $D_0(a_i)$ and one copy of $D_{1/2}(a_i)$. In total this gives $768N$ labels. The [shared counting lemma](../Proofs/MeanLogisticList.lean) gives at least $N$ labels with loss at least $h(B)$, as defined in the [mean proof](SeparableLogisticLossGDExpectationLowerBound.md). Set $h(B)=0$ at $T=0$.

Add $N$ copies each of a balanced sample and its negation, using one fixed frame. If $h(B)>\varepsilon$ the first list already supplies $N$ failures. Otherwise either $T=0$ or $\varepsilon>2^{-23}$. The compensation estimate then gives $TBg^2\le\Delta$ since $h(B)\le\varepsilon<1$. The two balanced losses sum to at least $2\log 2-TBg^2>2\varepsilon$, so one of the two samples supplies $N$ failures.

At least $N$ of the $770N$ labels therefore fail for **each** draw. [Integrating the sum of failure indicators](../Proofs/RandomLogisticLower.lean) gives average failure at least $1/770$. Since $\delta<1/1024$, some fixed sample has failure probability at least $\delta$ under the chosen law. The sample is independent of the realized draw.

## Scope relative to other lower bounds

[Zhang et al., Theorem 3.2](https://arxiv.org/pdf/2504.04105v2) give a separator lower bound $\min\{\log n/(8\log 2),1/(30g^2)\}$ for batch span methods for $n>16$, $0<g<1/6$, choosing the sample after a fixed start. A loss below $\log(2)/n$ implies separation, but the separator bound alone misses the $n\kappa$ regime. [Crawshaw and Liu, Theorem 3.1](https://arxiv.org/pdf/2602.12471v2) give $\Omega(n/g+1/g^2)$ for stable entry from zero in dimension two with a sufficiently large step and a threshold tied to that step. Neither comparison addresses arbitrary joint laws at a prescribed target. The [deterministic table in #323](https://github.com/k3nfalt/longtails/blob/e38531daac573676411a06fec38cf872238f7aee/LongTails/Theorems/LogisticTargetLossRefinedLowerBound.lean) can be much larger for $n<1/\sqrt\varepsilon$. Its extra precision cost disappears in the present high-probability model. The lower bound is specific to constant-step GD and its frozen output. Loss-adaptive steps with averaging can reach small risk in $O(\kappa)$ steps by [Zhang et al., Theorem 2.1](https://arxiv.org/pdf/2504.04105v2).
