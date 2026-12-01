# A minimax lower bound for optimization with corrupted subgradients

An arbitrary randomized optimizer needs order

$$
\kappa^2\bigl(1+\log(\mu D/\varepsilon)\bigr)+\kappa k
$$

subgradient calls in sufficiently high dimension when $k$ replies may be adversarially corrupted. Here $\kappa=L/\mu$. The clean term is inherited from the sharp-convex lower bound. The new term $\kappa k$ measures how many queries a fault budget can render uninformative, including queries chosen adaptively and outside any prescribed ball. A deterministic algorithm attains both terms using only subgradients. [Lower theorem](CorruptedSharpConvexLowerBound.lean) · [Upper theorem and algorithm](CorruptedSharpRestart.md)

## Regime and quantifiers

The objectives are convex and $L$-Lipschitz on $\mathbb R^d$, possess a minimizer within $D$ of $x_0$, and satisfy $f(x)-f_\star\ge\mu\,\mathrm{dist}(x,\arg\min f)$ everywhere. The algorithm receives $x_0,d,L,\mu,D,\varepsilon,k$. Its oracle provides a single vector per query, with at most $k$ violations of the supporting subgradient inequality on each reachable history. Faults may depend on the queries. The same objective class, information, and oracle apply to the upper bound, which also covers nonlinear losses such as grouped absolute deviations with an inlier sharpness margin. [Common setup](../Setups/CorruptedSharpConvex.lean) · [Upper algorithm](../Algorithms/CorruptedSharpRestart.lean)

For every $\mu,D>0$, $\kappa\ge96$, $0<\varepsilon\le\mu D$, $k\in\mathbb N$ and

$$
d\ \ge\ 2^{10}\!\left[1+\kappa^2\bigl(1+\log(\mu D/\varepsilon)\bigr)\right]^6
               (LD/\varepsilon)^2 ,
$$

every algorithm fails on some admissible instance and oracle at **each** integer budget from zero through

$$
\left\lfloor\frac{\kappa^2(1+\log(\mu D/\varepsilon))+\kappa k}{2^{13}}\right\rfloor .
$$

For example, $\mu=D=\varepsilon=1$, $L=96$, and any integer $d$ above this finite threshold give a positive budget even for $k=0$. The algorithm can query and output arbitrary points and use any seed distribution. Its hard instance may depend on the algorithm and budget, and is fixed before its seed is realized. [High-dimensional specification](../Setups/HighDimensionalCorruptedSharpConvex.lean) · [Budget split](../Proofs/CorruptedSharpLower.lean)

Accuracy is expected objective gap under the product law of algorithm and oracle seeds, expressed by existence of an integrable almost-sure upper bound with integral at most $\varepsilon$. This coincides with ordinary expected accuracy for measurable gaps, and still has meaning for arbitrary seed maps allowed by the template. Both hard families have deterministic oracle rules. Their finite-family average loss is strictly above the target for every realization of the algorithm seed. Integrating any putative family of dominating risks gives a contradiction. This proves failure at a fixed instance even for randomized algorithms. [Risk and counting lemmas](../Proofs/CorruptedSharpTesting.lean)

## How one fault hides more than one query

Take $m=\lfloor\kappa/12\rfloor\ge8$ coordinates $u_j$ of $x-x_0$. Hide one index $i\in\{1,\ldots,m\}$ by deleting its coordinate facet. The objective is

$$
F_i(x)=L\max\left\{0,\ \frac{D-\sum_{j=1}^m u_j}{m},\ \max_{j\ne i} u_j\right\}.
$$

All pieces have slopes of norm at most $L$. The minimum is zero and is attained at $x_0+D e_i$. If $t=F_i(x)/L$, the correction $-t\sum_{j=1}^m e_j+2mt e_i$ sends every remaining coordinate facet and the shared sum facet below or to zero. Its norm is at most $3mt$, proving global sharpness since $3m\mu\le L$. The shared sum facet forces two distinct deletions to have separated low-loss sets. If a point had loss below $2\varepsilon$ for both, every coordinate would be below $2\varepsilon/L$ and their sum would exceed $D-2m\varepsilon/L$, contradicting $4m\varepsilon<LD$. [Facet geometry, support, and repair](../Proofs/CorruptedSharpFacets.lean)

Run the algorithm against a common oracle which selects an active facet with all coordinates present. Its reply is a genuine subgradient of every $F_i$ except possibly the one whose coordinate it selected. On the instance $i$, use that common reply during the first $k$ tests of $i$, then return a truthful subgradient when $i$ is tested. All other tests remain truthful, so the number of invalid replies is bounded on every reachable history. In $n$ common queries, at most $n/(k+1)$ indices can have been tested more than $k$ times. The others yield exactly the common execution, including its output. At most one of them can have loss below $2\varepsilon$. For $4n\le m(k+1)$ the average loss is at least $5\varepsilon/4$. Each failed identification can thus cost order $m$ probes per available fault. This proof already works in dimension $m$ for the fault term. [Oracle and admissibility](../Proofs/CorruptedSharpMask.lean) · [Coupling and averaging](../Proofs/CorruptedSharpTesting.lean)

For the clean term the construction reuses the repository's hidden-coordinate sharp chain. Projecting its truthful value-and-subgradient reply onto the subgradient preserves the partial-transcript coupling. A finite average over hidden coordinate embeddings yields the required failure for the common risk criterion. The large dimension in the public statement comes from this clean construction and is independent of $k$. Every budget in the stated range is covered by at least one of the two families. [Clean transfer](../Proofs/CorruptedSharpClean.lean) · [Prior clean theorem](SharpLipschitzConvexLowerBound.lean)

## Comparison and limits

Wang's Theorems 1–2 and Corollary 1 give tight distance rates for clean subgradient-span methods under error bounds, including the logarithmic sharp case. The repository's clean lower bound already proves the clean complexity term against unrestricted randomized methods. Setting $k=0$ recovers that order. Simulating $k$ completely uninformative calls before starting a clean hard instance would only prove an additive order-$k$ delay. The deleted-facet construction supplies the missing factor $\kappa$. [Wang, v1](https://arxiv.org/abs/2512.13863v1) · [Prior unrestricted clean result](SharpLipschitzConvexLowerBound.md)

Zhang and Cutkosky's robust online regret lower bound and online-to-batch upper bound concern general online feedback and convex optimization. A time-varying adversarial linear-loss sequence need not be the subgradient sequence of a single weakly sharp function. Gösgens and Van Parys' Theorem 1 treats an energy budget for errors and a cone condition on methods. That lower bound permits dense errors and functions without a linear error bound. Turan et al.'s Theorem 2 gives an upper bound under random corruption times on a bounded domain. The facet mask here exploits the actual query, so the necessity of $\kappa k$ under a clock schedule fixed in advance or independent fault times remains unresolved by this pair. [Zhang and Cutkosky, ICML 2025, Theorem 5.2 and Appendix D](https://proceedings.mlr.press/v267/zhang25o.html) · [Gösgens and Van Parys, v1, Theorem 1 and (12)](https://arxiv.org/pdf/2510.03072v1) · [Turan et al., v5, Theorem 2](https://arxiv.org/html/2009.13725v5)

Writing $H=1+\log(\mu D/\varepsilon)$ on the common regime, the upper bound costs $O(\kappa^2 H+\kappa k)$ and the lower bound gives the same order. When $k\lesssim\kappa H$, clean-order complexity suffices despite concentrated corruptions. Beyond this scale the fault cost dominates, even for randomized algorithms with unrestricted queries. The pair determines the minimax order on the stated overlap. Tight constants and sharp dependence on small dimension remain unresolved. [Companion upper theorem](CorruptedSharpRestart.lean)
