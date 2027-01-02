# Can an informative sample arrive too late to help?

[Lower theorem](SampleDependentAsyncLowerBound.lean) · [Setup](../Setups/SampleDependentAsync.lean) · [Hard oracle](../Proofs/SampleAsyncOracle.lean) · [Service order](../Proofs/SampleAsyncClock.lean) · [Example server](../Algorithms/SampleAsyncBatch.lean)

## Minimax question

How many **completed replies** are necessary to output a point $X$ with $\mathbb E\|\nabla f(X)\|^2\le\varepsilon^2$ when the sample can affect its own completion time? The objective on $\mathbb R^d$ has $L$-Lipschitz gradient and initial gap at most $\Delta$. An independent draw at any fixed point gives an unbiased, jointly measurable vector with variance at most $\sigma^2$ and norm at most $G$ everywhere. A sampled vector need not be the derivative of a sample loss.

A server broadcasts one point to $W$ workers, receives a worker identity and vector, then refreshes that worker with a query of its choice before the next reply. A measurable scheduler may inspect the entire issued sample prefix, the query and the event history. It cannot inspect future draws or the server's private seed. There is no cancellation or free resampling. The server may randomize, query anywhere and output a point it never queried. At positive budget $b$ there are $W+b-1$ dispatched samples. The cost does not measure elapsed time.

Write $A=L\Delta/\varepsilon^2$, $g=G/\varepsilon$ and $v=\min(\sigma^2,G^2)/\varepsilon^2$. The new obstruction is the **product** of the worker count and the cost of hiding the next useful direction. For $G^2\ge L\Delta$, $A\ge 2^{26}$ and the dimension specified below, the necessary number of replies is

$$
\Omega\bigl(A[W(1+\min(v,g))+v]\bigr).
$$

This order follows from the finite lower budget proved in Lean. The included batch server holds the query fixed for a block and skips each worker's first reply in that block. It illustrates the protocol. The lower bound applies to every admissible server and uses no property of this particular algorithm.

When $G^2<L\Delta$, the lower bound replaces $A$ by $\min(A,g^2)$ and still needs the stated cutoff and dimension. A uniform characterization for small caps remains open.

## Exact lower budget

Define the quantities in the public budget by

$$
K=\left\lfloor\frac{\min(A,g^2)}{2^{22}}\right\rfloor,\qquad V=\frac{\sigma^2}{2^{20}\varepsilon^2},
$$

$$
R=1+\lfloor\min(V,g/8192)\rfloor,\qquad
M=1+\lfloor\min(V,g^2/2^{24})\rfloor,\qquad
B=\lfloor K\max(WR,M)/16\rfloor.
$$

If $K\ge16$ and $d\ge M(K+2^{31}(B+1)K^3)$, then for **every** allowed server and **each** integer $0\le b<B$, there is one admissible instance on which the expected squared norm exceeds the target. The instance can depend on the server and budget and is fixed before sampling its private seed. Otherwise the exported necessary budget is zero, giving no lower claim. The sufficient dimension and constants are very large. This is a worst-case scaling result.

## Why delaying informative samples multiplies the cost

A serial rare revelation costs order $R$. Delaying ordinary gradients by a round of $W$ workers costs order $W$. Simply taking the harder example yields a maximum. To force a product, let *the draws that reveal information take longer*. No adaptive starvation is needed.

1. Choose $(m,H)=(1,R)$ when $WR\ge M$ and $(m,H)=(M,M)$ otherwise. Place $m$ independent coordinate embeddings of a length-$K$ smooth chain in disjoint subspaces. A [radially capped penalty](../Proofs/SampleAsyncWall.lean) prevents escaping to infinity and keeps the full gradient bounded. The [scaled construction](../Proofs/SampleAsyncScaling.lean) has gradient scale $32\varepsilon/\sqrt m$ per copy. The cap must pay for both the ordinary gradient of size proportional to $\varepsilon\sqrt K$ and the rare part of size proportional to $\varepsilon H/\sqrt m$.
2. Each job draws an independent uniform integer $u$ from $0$ through $H-1$. Return the part common to all draws in every copy. In copy $i$, add $H$ times its withheld part only if $u=i$. Averaging restores the exact derivative. The variance is of order at most $H\varepsilon^2$. This gives two distinct choices of how to spend the norm allowance.
3. The [clock](../Proofs/SampleAsyncClock.lean) assigns duration $H+1$ to $u<m$ and duration one otherwise. Return the earliest finish and resolve ties using only the finish vector. For $m=1$ the mean duration is two, yet every new informative link requires another $H+1$ units of time after its query. All $W$ workers accumulate this time in parallel. The [accounting bound](../Proofs/SampleAsyncPrice.lean) charges at most $2(W+b)/(WH)$ expected levels. For multiple copies the number of draws with tag $i$ instead gives at most $(W+b)/H$ per copy. Using one extra draw for accounting only enlarges both bounds.
4. To rule out guesses, [simulate the transcript](../Proofs/SampleAsyncSimulation.lean) with the unrevealed coordinates hidden. With the tape, private seed and other embeddings fixed, worker identities agree. The [counting argument](../Proofs/SampleAsyncHiding.lean) protects all queries and the output simultaneously for each copy. Outside twice the wall radius the gradient is independent of the hidden coordinates. Averaging the [residual](../Proofs/SampleAsyncResidual.lean) over embeddings, then over draws and seeds, gives [a fixed hard instance](../Proofs/SampleAsyncFailure.lean). No span or zero-respecting restriction is assumed.

## Comparisons and limits

[Dahan et al., Theorem 3.2 and Eqs. (6)–(8)](https://arxiv.org/pdf/2605.02043v3#page=6) give a bounded-gradient nonconvex analysis with a worker penalty on the scale $Wg$. Their formulation uses sample gradients. [Attia, Gaash and Koren, §2.2](https://arxiv.org/pdf/2408.07503) use oblivious delays. The conditional moment hypothesis of [Zhu and Wu, Assumption 2.2, Theorem 4.1 and Corollary 4.2](https://arxiv.org/pdf/2612.47628v1) supports the independent-order benchmark $A(W+v)$. Our arriving sample can violate that hypothesis. For instance, take $A=g^2$, $W$ and $v$ both of order $g$ and let $g$ grow. The lower bound grows as $g^4$, while the independent-order benchmark grows as $g^3$. If $W$ is fixed and $v$ grows like $g^2$, the ordinary variance term dominates. At zero noise only the worker penalty remains. These comparisons concern worst-case reply counts.

[Arjevani et al., Lemma 3 and Theorem 3](https://arxiv.org/pdf/1912.02365) give the serial probabilistic chain and randomized-method lower bound. We reuse [the repository's chain and hiding machinery](AbcNoiseLowerBound.md). [Jin, Theorem 4.1 and §§5–7](https://arxiv.org/pdf/2608.09004) treats bounded centered noise. Its gradient control and a reduced noise radius already suggest the ordinary variance lower term for sufficiently large $G$ relative to $\sqrt{L\Delta}$. The contribution here is forcing the additional worker-dependent cost throughout a chain under a global vector cap, with no restriction on where the server can query or which point it can return. The construction proves hardness for unbiased vectors. The theorem makes no claim for gradients of individual sample functions, smaller dimensions or a prescribed ratio of job durations.
