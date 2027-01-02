# What is advance knowledge of an asynchronous schedule worth?

In a sufficiently large **fixed** dimension, a single method that learns delays only from replies is minimax to within a universal factor on **each** schedule. The rate depends on where independent samples can be collected in sequence. Even recording the entire delay histogram, the number of replies for each query time and the dependency depth can miss a polynomial factor in minimax risk.

The [Lean theorem](AsyncScheduleAdviceRate.lean) certifies the competitive upper bound. Its [two-sided estimate](../Proofs/AdviceGuarantee.lean) compares to every informed method. The deductions about graph oracles, extremal schedules and advice bits below are mathematical arguments outside Lean. The sharp factor for general dimension and horizon remains open.

## Game and comparator

In the [setup](../Setups/AsyncScheduleAdvice.lean), the public data are dimension $d\ge1$, horizon $T\ge0$, center $x_0$, radius $R\ge0$, smoothness $L>0$ and noise ceiling $\sigma\ge0$. At each time $0\le t<T$, submit $y_t$ and then receive the delay and a fresh gradient sample at $y_{s_t}$, where $s_t=t-\tau_t$ and $0\le\tau_t\le t$. The trace is fixed in advance. It can reuse or skip timestamps. Every round costs one call, including discarded replies. This models sampling at archived parameter versions. It does not impose a worker queue.

The differentiable convex objective on Euclidean space has $L$-Lipschitz gradient and a global minimizer within $R$ of the center. One jointly measurable oracle uses independent identically distributed seeds, is unbiased everywhere and has mean squared noise norm at most $\sigma^2$. No query radius, span restriction, bounded gradient, individual sample smoothness or tail assumption is imposed. For instance, take a positive weighted sum of unit-threshold Huber losses on nonorthogonal linear projections of $x-x_*$, with the weighted sum of squared direction norms at most $L$, and add centered finite-variance vector noise to its gradient.

Write $V$ for the infimum of uniform expected final excess-loss ceilings over measurable randomized methods given the trace. Each method must work for all admissible objectives and sampling laws. The blind method knows only public data, its seed and past replies. Both face the **same** trace, dimension and budget. The definition compares to every achievable ceiling, so attainment and division by a possibly zero value are unnecessary. This competitive question is our formulation of a gap between absolute delay bounds and oracle graph lower bounds.

## What Lean proves

Write $A=LR^2$ and, for $R>0$, $\lambda=\sigma^2/(LR)^2$. The [algorithm](../Algorithms/ScheduleAdvice.lean) uses phases of sizes $1,2,4,\ldots$. Phase $u$ starts at the center and takes $u$ accelerated steps, each with a fresh batch of

$$
b(u)=1+\lfloor\lambda u^3\rfloor.
$$

While collecting a batch it repeats its query and accepts a reply exactly when its source is at or after the start of that batch. With step index $j$ starting at zero, extrapolate $y=(j x+2z)/(j+2)$ and use the accepted mean $g$ to set $x=y-g/(2L)$ and $z=z-(j+1)g/(4L)$. Both states start at the center. The Lean tape replays these operations. An implementation can keep just these vectors, the batch sum, the last completed output and counters.

Let $k$ be the size of the first unfinished phase after $T$ replies. Return the center for $k\le6$ and otherwise the final $x$ from phase $k/2$. Return the center also at $R=0$, where both risks vanish. For $R>0$, the blind method has worst-case expected excess $U$ satisfying

$$
V\le U\le A\min(1/2,20/k^2).
$$

For **every** trace with $d\ge 2^{26}(T+1)k^4$, the converse is

$$
V\ge A/(82944 k^2).
$$

The [scalar fallback](../Proofs/AdviceBinary.lean) gives $V\ge A/(64\cdot4^T)$ in all dimensions. Since $k\le T+1$, the public factor is **1,658,880** if $d\ge 2^{26}(T+1)^5$ and **$32\cdot4^T$** otherwise. Thus the optimal factor has order one in the former regime, since it is at least one by definition. At $T=0$ the two information sets coincide. The cutoff is sufficient. There is no proof that it is necessary or that the price varies monotonically with dimension.

### Why the lower bound follows the same clock

* The clock uses delays alone. [Playback](../Proofs/AdvicePlayback.lean) identifies the actual completed epoch with an accelerated process on disjoint deterministic indices of the IID seed stream. [Batch averaging](../Proofs/AdviceBatch.lean) and the existing accelerated estimate give at most $5A/u^2$ after a completed phase. This accounts for partial batches and unused gradients without data-dependent subsampling.
* Keep each reply independently with probability $1/b(k)$, multiply the gradient by $b(k)$ on a hit and otherwise send zero. The [level](../Proofs/AdviceExposure.lean) starts at one and counts closed batches plus retained usable replies in addition to that one. Every retained interval advances level strictly from its source to just after its reply. A stale hit spans a batch boundary. The clock has closed fewer than $2k$ batches and seen at most $2k b(k)$ usable replies, so [expected final level](../Proofs/AdviceCoins.lean) is at most $4k$. This bound charges all stale hits crossing a common boundary together.
* Put $N=8k+1$, $u=R/(16N^{3/2})$, and choose an ordered injection $\pi$ of $N$ coordinates. In centered coordinates take the maximum of zero, the wall $\lVert x\rVert-R$, and the planes $(16Nu-8iu-x_{\pi(i)})/2$ for $0\le i<N$. Multiply by $u$, smooth by the unit Moreau envelope, then multiply by $L$. The point with value $16Nu$ on these coordinates and zero elsewhere has norm $R$ and attains zero. [Smoothing](../Proofs/AdviceEnvelope.lean) and the [guarded construction](../Proofs/AdviceHard.lean) bound the gradient norm globally by $2Lu$. Thus the mask variance is at most $(b(k)-1)(2Lu)^2\le\sigma^2$. The wall makes distant probes harmless.
* For fixed private seed and mask, [simulate](../Proofs/AdviceRoutine.lean) a hit using just the next prefix of planes. At a query computed from a prefix, small projections on unseen coordinates ensure exact agreement of the needed envelope gradients. [Counting](../Proofs/AdviceCounting.lean) over injections controls all probes and the output, including unrestricted points. Under the dimension condition at least half the injections survive. A surviving output at level below $N$ incurs at least $LNu^2$. The averaged lower penalty $(LNu^2/2)(1-\mathrm{level}/N)$ remains valid on deep masks by nonnegativity. Integrating gives $LNu^2/4$ and [calibration](../Proofs/AdviceScale.lean) gives the displayed denominator. The hard instance is selected after averaging over randomness, independently of the realized seed.
* In low dimension use $4\cdot2^T$ disjoint scalar Huber cores of radius $R/(4\cdot2^T)$ embedded along one axis. Until the first interior hit, responses branch in two. Each internal node can first hit one core and each leaf can approximate one center within its radius. At least half the centers therefore incur the saturated-threshold loss or more.

## Analytical consequences beyond the formal export

### An invariant of the whole trace

Represent a reply by the closed integer interval $[s_t,t]$. Let $F(b)$ be the largest number of disjoint chronological blocks each containing at least $b$ entire reply intervals. Let $K$ be the greatest positive integer $v$ with $F(b(v))\ge v$, or zero. Then, in the high-dimensional regime,

$$
V=\Theta\big(A/(K+1)^2\big).
$$

Indeed $F(b(k))<2k$, since the earliest possible completion of each successive batch would otherwise finish even phase $k$. Every earlier batch needs at most $b(k)$ replies. For $k>1$ the preceding phase supplies $k/2$ disjoint blocks at its own threshold. Thus $k/2\le K+1\le 2k$. For fresh replies this recovers the usual deterministic and sampling scales, capped at $A$. At zero noise $K=F(1)$ is dependency depth.

An equivalent diagnostic is depth after independent deletion. At retention probability $1/b$, expected depth lies between $(1-e^{-1})F(b)$ and $2F(b)+1$. Each occupied block contributes a disjoint hit. Conversely cut at the first time $b$ entire intervals fit since the previous cut and restart at the next time. Earliest finish maximizes the count by induction. At most $F(b)$ disjoint hits cross cuts, and fewer than $b(F(b)+1)$ replies avoid every cut.

The same order describes graph oracles with nested strict ancestor sets, including arbitrary layers. For this corollary queries may differ even with identical ancestor sets. Sort vertices by the first ancestor set containing them in the inclusion chain, never-included vertices last. Each ancestor set is now a prefix of length $s_t\le t$. Use the intervals above. A vertex can compute the blind batch point as of $s_t$ from that prefix. This is precisely the point sampled in the archive algorithm. For the converse, simulate the graph with $2T$ archive slots. Insert a separate launch for every vertex immediately after its ancestors have returned, before the next return. Insert one return per vertex in sorted order. Launch slots carry ignored replies sourced at zero. These nuisance intervals all meet zero, so they increase any packing count by at most one. Among real intervals precedence is unchanged, and disjoint ordered groups are characterized by every member of an earlier group preceding every member of a later group. Thus $K$ increases by at most one. The simulation transfers the lower bound with the dimension condition evaluated at $2T$. This comparison concerns $T$ graph observations and does not assume the graph permits sequential access within a layer.

### How misleading can identical statistics be?

Fix public data with $R>0$ and $d\ge 2^{26}(T+1)^5$. Over pairs of traces with the **same delay histogram, same depth and same reply count for every source timestamp**, the largest ratio of informed risks is, for $\lambda>0$,

$$
\Theta\left(1+\min\left((\lambda T^3)^{2/19},(T/\lambda)^{2/5}\right)\right).
$$

It is of constant order for $\lambda=0$, grows as $T^{6/19}$ at unit noise ratio and reaches order $T^{1/3}$ at $\lambda=T^{1/3}$. This compares **different traces**. It is separate from the price of being blind on a given trace.

**Upper bound.** Write $v=K_{\mathrm{good}}$, $h=K_{\mathrm{bad}}+1$ and $x=v/h$. It suffices to treat $x\ge4$. Greedy cuts at threshold $b(h)$ on the bad trace number at most $h-1$, leaving at most $h(b(h)-1)$ unhit replies. Shared depth therefore implies $v\le h b(h)$, so $\lambda h^3\ge x-1$. At least half the good blocks have length at most $W=\lfloor 2T/v\rfloor$. They give at least $vb(v)/2$ replies of lag below $W$. At most $W$ such replies can meet a given cut, since only one reply arrives per time. Equality of histograms gives

$$
vb(v)/2\le h(W+b(h)-1),\qquad T\ge v^2 b(v)/(8h)\ge\lambda h^4 x^5/8 .
$$

Use first $h\ge1$ and then $h^3\ge(x-1)/\lambda$ to get the two claimed bounds on $x^2$.

**Matching pair.** Take integers $g\ge2$, $s=\lceil\max(1,(g/\lambda)^{1/3})\rceil$, $v=sg$, $b=b(v)$, $m=gb+1$, $J=vm$. Both traces begin with $m$ replies from time zero.

* Bad has $s$ runs of lags $0,\ldots,m-1$, each followed by $g-1$ fresh replies. Extend the last run through $J-1$ before its fresh tail. Each run samples one timestamp.
* Good has $v$ chunks of length $m$, each starting fresh. At offsets $i=1,\ldots,b$ use lag $jb+i$, where $j$ is the zero-based chunk index modulo $g$. Fill remaining slots and a tail of $(s-1)m+v-s$ slots with $m,\ldots,J-1$ in order. Filler number $i$ starting at zero occurs no earlier than $m+i$.

The common length is $P=(v+s)m+v-s$. After the head there are $v$ zeros, $s$ copies of lags 1 through $m-1$, and one each of $m$ through $J-1$. Depth is $v+1$. Fresh intervals give the lower bound. On good every chunk interval contains its start, as do the tail intervals for the final start. Indeed the last lag $J-1$ is at least the last offset $sm+v-s-1$ and both increase by one along the tail. On bad use the run starts and fresh slots. Pairing adjacent good chunks supplies $\lfloor v/2\rfloor$ blocks with at least $b$ internal replies. In bad at most $s+1$ disjoint blocks can meet the head or run starts. All others must share $s(g-1)$ fresh replies. At threshold $b(s)\ge g$ this leaves fewer than $s$ additional blocks.

To match source counts, insert a common fresh reply at time $P$, then append the **other** trace's original source indices without shifting those indices. Appended lags are its old lags plus $P+1$. Every interval from the bridge onward contains $P$, so depth increases by exactly one and each packing count by at most one. Pad to $T$ with replies from zero. The same maximum-depth chain still works. Thus $K_{\mathrm{good}}+1\gtrsim sg$ and $K_{\mathrm{bad}}+1\lesssim s$. Since $\lambda s^3\ge g$, the required length $2P+1$ is at most a universal constant times

$$
\lambda s^4 g^5\lesssim\max(\lambda g^5,\lambda^{-1/3}g^{19/3}).
$$

Choose $g$ by rounding down a sufficiently small constant times $\min((\lambda T^3)^{1/19},(T/\lambda)^{1/5})$. If this gives less than two the target is bounded and identical traces suffice. Otherwise the risk ratio is at least a constant times $g^2$.

### How many bits of advance information are needed in dimension one?

In the scalar noiseless game, allow a message determined by the schedule before play. For a fixed competitive factor above one, how many bits suffice uniformly with delays bounded by $H$? For $1\le H\le(\log T)^c$ with fixed $c>0$, the answer is $\Theta_c(T\log(H+1))$. With unrestricted delays we obtain $\Omega(T\log\log T)$ against the trivial upper $O(T\log T)$. Even at maximum delay two, a blind method can lose an exponential factor. These analytical results do not give a matching base of exponential growth for the original price.

**Cells.** Normalize $L=1$, $x_0=1/2$, $R=1/2$ and take a uniform hidden center on $[0,1]$. A comparison reveals which side of a probe contains the center. Set $I_0=1$. At the first reply from source $s_t$ set $I_{t+1}=I_t+I_{s_t}$, otherwise keep $I_t$. Each new probe adds at most one cut per sign cell at launch. With advance knowledge this is attainable. Place a new interior cut in each launch cell, avoiding pending cuts. On first return it still lies strictly inside one descendant. Remap all final boundaries increasingly to equal spacing, carrying along all probes. This preserves the decision tree. A smooth scalar convex objective can be searched by gradient signs, retaining any zero-gradient probe as an exact solution. Final midpoints give $V\le1/(8I_T^2)$. Translation and scaling handle general public data. Revealing all delays gives the advice upper bound by choosing a near-minimax method, also when the infimum is unattained.

This cell count is classical. In [Cicalese, Gargano and Vaccaro, §3, equation (11) and Lemmas 17 and 20](https://doi.org/10.1016/j.dam.2003.11.004), give an ever-returned timestamp batch size one with delay to first return and the other timestamps size zero. Their suffix recurrence counts disjoint subsets of the corresponding closed intervals by the first chosen interval. The prefix recurrence above counts the same subsets by the last. We use this as a baseline for expected smooth loss and advance information.

**Entropy forced by low risk.** Use Huber derivatives equal to the displacement from the center clipped at $\pm a$. First simulate signs times $a$. For fixed seed, trace and message, write $\ell$ for a final cell's length. On its middle segment of length $w=\max(0,\ell-2a)$ all answers agree with the simulation because no returned cut lies inside the cell. The output is constant there. Integrating the Huber loss over this segment gives at least

$$
a(w^2/4-aw/2)\ge a(\ell^2/4-3a\ell/2).
$$

Indeed the integral of absolute distance is minimized at the midpoint. With $I=I_T$ and $a=1/I$, a factor $C$ implies $\mathbb E\sum\ell^2\le(6+C/2)/I$. By Jensen, Shannon entropy of the sign cells, averaged over seeds for a fixed trace, is at least $\log I-\log(6+C/2)$ in nats. The **total** expected entropy deficit relative to optimal splitting is therefore $O(\log(2+C))$. If successive stages have cell capacities multiplying to $I$, their deficits add by the entropy chain rule. Independent seeds can be coupled across messages by pre-sampling one per message. Averaging over centers and private randomness gives a lower bound for some fixed schedule and objective.

**A permutation hidden in balanced cuts.** Use blocks of length $3m-1$, $m\ge3$. Begin with a fresh anchor. Launch $m$ probes while repeating the anchor reply on the first $m-1$ launches. On the last launch return the first probe in a hidden permutation of the $m$. Alternate a fresh probe and the next permutation reply until finished. Launches on the remaining permutation-return slots are ignored. Delays are at most $3m-3$. Conditional on the anchor, the $m$ probes are chosen with no information about this permutation except the message and history. The cell capacity after the anchor is $N=3\cdot2^{m-1}-1$, since the first reveal gives two cells and each further pair doubles and adds one. With $n=\lfloor T/(3m-1)\rfloor$ blocks, finish with common fresh padding. All permutations give the same capacity, source counts, first-return flags and depth. Restrict to a largest common histogram class, losing at most $3m\log(T+1)$ nats of log-cardinality.

In a parent interval normalize the $m$ cuts to $[0,1]$. If the final relative cell probabilities are within total variation $1/(3N)$ of uniform on $N$ cells, all cells are present. Every probe has an interior boundary whose integer rank is recovered by rounding $N$ times its normalized location. Before the last permutation return the preceding fresh step doubled every cell. All old boundaries had even rank. Among the simultaneous probes, all ranks before the last insertion are even and all after it odd. The insertion itself can be either parity. It is the last even or first odd rank. Try both, delete the candidate and halve remaining ranks rounding down. Recursing gives a list of at most $2^{m-1}$ permutations. Uniqueness would be false. With two simultaneous cuts at $2/5,3/5$ and fresh cuts at $1/5,4/5$, either reveal order permits perfect splitting. Pinsker's inequality bounds the probability of missing the list by $O(N^2)$ times that stage's entropy deficit.

A decoder knows the message, private randomness, uniform center and all preceding permutations. It can reconstruct the parent cell and the launched probes before any of the current permutation replies. The center and randomness are independent of the schedule. The probability of a list error, averaged over blocks for a uniform schedule from the retained class, satisfies $e\le O(N^2\log(2+C)/n)$. This uses the stage deficits conditional on the actual schedule, seed and preceding sign cell. Conditioning on list membership bounds each remaining entropy by the binary entropy of failure plus the expected log list size on success or log alphabet size on failure. By concavity and the chain rule, a $B$-bit message must satisfy

$$
B\log 2\ge n\log(m!)-3m\log(T+1)-n\big(h(e)+(1-e)(m-1)\log 2+e\log(m!)\big),
$$

where $h$ is binary entropy in nats and $e$ denotes actual average error. Take $m=\min(1+\lfloor H/3\rfloor,\lfloor(\log_2 T)/4\rfloor)$ for $H\ge6$. Since $\log(m!)>(m-1)\log 2$ for $m\ge3$, at fixed $C$ the vanishing of $e$ proves the claimed order, even given the common summaries. At fixed $m$, sufficiently few bits force a positive error fraction and hence $\log(2+C)=\Omega(T)$.

**The smallest delays.** For $2\le H<6$, use six-slot blocks with lag lists $(0,1,1,1,1,1)$ and $(0,1,1,0,2,1)$. Conditional on the anchor, slots one and two launch $P,U$ together and slot two returns $P$. Launch $V$ in slot three and $W$ in slot four. Slots three and four return $U,V$ in one order or the other. Slot five returns $W$. Capacity after the anchor is eight or nine by the recurrence. The normalized position of $P$ must approximate an interior eighth or ninth, disjoint grids separated by at least $1/72$. A total variation error below $1/150$ decodes the choice. Balance the counts of the two kinds of blocks up to rounding. This fixes the histogram, depth and total capacity while preserving $\Theta(T)$ nats of uncertainty, even with source counts. Apply the same entropy argument with a binary symbol and a constant threshold.

For $H=1$ the four-slot lists $(0,0,0,1)$ and $(0,1,1,1)$ give a midpoint versus an interior third for the slot-one probe, with post-anchor capacities four and three. Balance the counts again. Here individual source counts would reveal the trace by induction, so the lower bound is for the ordinary message model. At $H=0$ no message is needed.

### A finite separation with identical summaries in the scalar game

Still at zero noise, the trimmed-cell calculation also gives $V/A\ge1/(24I_T^2)$. Use $a=1/(12I_T)$ and $\sum\ell^2\ge1/I_T$ in the normalization $A=1/4$. The midpoint upper bound gives $V/A\le1/(2I_T^2)$. Thus for any **fixed** depth $D\ge3$ the maximal ratio with matching delay histograms and source counts is

$$
\Theta_D\big(T^{2(D-2)}\big).
$$

Indeed if $q$ distinct positive source times ever return, then $q+1\le I_T\le 2\sum_{j=0}^{D-1}\binom{q}{j}$. Every disjoint family of positive-source first replies can be preceded by the time-zero reply, and $q$ is shared. Hence the capacity ratio is at most order $(q+1)^{D-2}$.

For the converse take $r=D-2$, $m\ge2$, $a=rm$, $w=a+1$, $M=w+r(w+m)$ and length $2M+a$. Default every source to zero. At each $c_j=w+j(w+m)+m$, $0\le j<r$, give both traces a fresh reply. For $0\le i<m$ set $x=c_j-m+i$, $t=x+w$, $z=M+jm+i$. Use the following three returns.

| Return time | Good source | Bad source |
| --- | --- | --- |
| $t$ | $x$ | $0$ |
| $z+w$ | $0$ | $z$ |
| $z+t$ | $z$ | $x$ |

Each triple permutes both sources and lags. The first returns are before $M$, all $z$ are launched before the second returns, and the third returns start after all second returns. Within each set the times increase strictly in lexicographic order of $(j,i)$. The good trace contains $r$ consecutive groups of $m+1$ intervals, each group meeting at its $c_j$, followed by one common-overlap group of $a$ intervals from the $z$ probes. On bad only the fresh $c_j$ provide new information after time zero before the last two sets of returns, whose intervals all meet at the last $z$. Including time zero, both depths are $r+2$. Counting cells gives

$$
I_{\mathrm{good}}=2(m+2)^r(a+1),\qquad
I_{\mathrm{bad}}=2^{r+1}(a+1)+2m(2^r-1).
$$

In fact each $x$ in group $j$ on bad was launched in one of $2^{j+1}$ cells. At fixed $D$ length is linear in $m$, and padding from zero changes neither capacity nor depth. This gives the matching power. With $r=2,m=7$ both traces use **132 calls** at depth four. Capacities 2,430 and 162 certify a risk ratio of at least **18.75**. The absolute certificates are tiny, at most $A/11{,}809{,}800$ on good and at least $A/629{,}856$ on bad. This concerns distinct trace difficulties and does not imply an 18.75-fold benefit from advance knowledge.

### How much of that distortion is an advice advantage?

Let $C_{T,D}$ denote the scalar noiseless competitive price restricted to traces of exact depth $D$ and length $T\ge1$. Uniformly for $1\le D\le T$,

$$
1+\log C_{T,D}=\Theta(1+\min(D,T-D)).
$$

A **single** method achieves the upper without advance knowledge of $D$. Thus at fixed depth the advice price stays bounded even when the ratio of informed risks diverges. The exponential base remains undetermined.

Maintain a sign bracket on the unit interval. Start greedy blocks at threshold one, restarting immediately after the first reply sourced within the block. At the first launch of each block use the bracket midpoint, otherwise launch an independent uniform probe inside the current bracket. Return the final midpoint, or a zero-gradient probe if one was received. For analysis fix a minimizer $y$ in the initial interval and run ideal comparisons to it. Until a zero derivative occurs the processes agree. On that event the actual method already solves the problem. Among the $D$ complete blocks at least $2D-T$ are singletons and halve the bracket. Since $I_T\le2^T$, the risk ratio is at most $12\cdot16^{T-D}$.

Count disjoint subsets using only first-return intervals of uniform probes, denoting this count through the first $t$ replies by $J_t$. Removing at most $D+1$ midpoint probes gives $I_T\le 2^{D+1}J_T$. Let $Q_s$ be the ideal bracket length before launch $s$. We claim $\mathbb E[(J_T Q_T)^2]\le (24/5)^{2D}$ by induction on depth. At depth zero the claim is immediate.

Expose the distinct returned probes in **launch** order and intersect their half intervals as we go. This virtual bracket is inside the one used for each current launch because all replies available at that launch came from earlier listed probes. Its final width is $Q_T$. Write $W=l+r$ for its current left and right distances about $y$. Given earlier probes, the next uniform cut at source $s$ gives width $W'$ with

$$
\mathbb E[(W')^2]=W^2-\frac{W^3+l^3+r^3}{3Q_s}
\le W^2-\frac{5W^3}{12Q_s}.
$$

Zero widths need no estimate. Start $S=1$ and increment by $w=J_s$ for each uniform probe and zero for each midpoint, ending at $J_T$ by the counting recurrence. A midpoint cannot increase width. For a uniform probe write $S'=S+w$, $z=S'W/(wQ_s)$. Conditionally,

$$
(S')^3\mathbb E[(W')^2]-S^3W^2
\le w(wQ_s)^2(3z^2-5z^3/12)\le (24/5)^2 w(wQ_s)^2.
$$

Every such launch prefix has depth at most $D-1$ since its own first-return interval can follow any chain in that prefix. The weights are deterministic. Take expectations, apply induction and sum to get $\mathbb E[J_T^3 Q_T^2]\le1+(J_T-1)(24/5)^{2D}$. Division proves the claim. The midpoint risk bound and the scalar floor now give a factor at most $48(48/5)^{2D}$.

For the lower bound, take $n=\lfloor\min(D/7,(T-D)/5)\rfloor$ independent pairs of the six-slot blocks above, one of each kind per pair in random order. Each pair uses twelve calls and has depth seven, with three from the first kind and four from the second. Append $D-7n$ fresh calls and $T-D-5n$ repeats of source zero. The first block in each pair has an unknown fair type independent of the past. The eighth-versus-ninth test cannot predict it better than chance from the prior launches, so by Pinsker each pair forces an expected entropy deficit of at least $1/150^2$ nats. The common capacity and trimmed-cell argument give $\log(6+C/2)\ge n/150^2$ for any blind factor $C$. This proves the claimed order, including bounded $n$ by $C\ge1$.

## Comparisons and limits

[Attia, Gaash and Koren, ICML 2025, Algorithm 2 and Theorem 3(ii)](https://arxiv.org/pdf/2408.07503#page=9) give an absolute quantile bound in the corresponding smooth unconstrained model. Their accelerated phases use batch sizes of order $1+\lambda k^3$. Reading off completed phases already gives the upper rate here. We claim no new batching principle. [Tyurin, ICLR 2025, Theorems 5.1 and 5.3](https://arxiv.org/pdf/2408.04929) uses productive time windows and stochastic disclosure for nonconvex stationarity with different algorithm restrictions. [Woodworth et al., NeurIPS 2018, Theorem 1](https://arxiv.org/pdf/1805.10222#page=3) give graph lower bounds involving size and depth. Those summaries cannot recover the profile above. The contribution is to match the batch clock by the depth of a randomly thinned trace against unrestricted informed methods, then quantify exactly how much the usual summaries can miss.

**Dimension cost.** The polynomial threshold in Lean is conservative. A stronger analytical comparison follows using the recent [Peng and Wu preprint, Proposition 3.3 and proof](https://hexagonmath.org/pdf/2612.08506v1#page=17). Take $Q=\max(T,1)$, $N=8k+1$ and $t=1/(8N)$ in their notation. Their conditions hold for $d\gtrsim N^2\log((Q+1)d)$ with a sufficiently large absolute constant. Their hard function is globally minimized inside the ball. Its globally Lipschitz core is smoothed and scaled by $\mu\le t\tau/32$ with $\tau\le1/\sqrt N$ from the geometric sum defining their frame coefficients. Thus after rescaling, the gradient norm is at most $LR/N^{3/2}$. The same $1/b(k)$ thinning is admissible. With probability at least one half the final level is below $N$. Conditional on this event, sample the mask as private randomness and group the retained calls by level. Strict level gain makes this a simulation in at most $N-1$ parallel rounds of width $Q$. Zero replies require no calls. The preprint's global query and output argument yields a single hard function for this randomized simulation and conditional risk of order at least $A/N^2$. Nonnegativity transfers the lower bound with a factor two. This deduction uses the preprint's construction outside Lean. It also shows how much of the high-dimensional result follows by composing existing tools once the thinning link is known.

[Obozov and Gasnikov, Theorem 2.4](https://arxiv.org/pdf/2612.37288) give a sequential smooth lower bound even with values and gradients. Simulating the archive sequentially with exact gradients and applying Markov's inequality at three times the expected error yields $V\gtrsim A\exp(-O((T+1)/d))/(T+1)^2$ by inversion. This improves the generic fallback in some regimes but loses the timing information. [Ambainis, Bloch and Schweizer, Algorithmica 2002](https://doi.org/10.1007/s00453-001-0097-4) analyze ordered search with constant delay. The scalar advice argument above instead charges information about the unknown order of replies via the loss of balanced partitions. The literature screen cannot certify priority.

**Finite checks.** With fresh replies the blind ceiling first beats $A/2$ at $k=8$. This takes seven noiseless calls, or $2+2\cdot9+4\cdot65=280$ calls at $\lambda=1$. At 280 the ceiling is $0.3125A$, while the trace-specific dimension certificate requires $77{,}240{,}691{,}851{,}264$ coordinates and the lower bound is only $A/5{,}308{,}416$. The center itself costs no information. For the matched pair at $\lambda=1,s=2,g=4$, both traces use 41,073 calls and have depth ten. Their packing indices are eight and four, with blind ceilings $0.3125A$ and $0.5A$. These are bounds, not measured risks. The constants do not separate the actual risks in this example. In the scalar six-slot construction, even one block already has an informed ceiling at most $1/2048$ in the normalization above, and repeated blocks make it exponentially small. The results address minimax structure and the value of information. They do not establish a practical speedup over the existing accelerated method.
