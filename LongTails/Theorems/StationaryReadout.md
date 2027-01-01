# Can two oracle replies certify a better point than either query?

[Theorem](StationaryReadout.lean) · [Problem](../Setups/DeterministicStationarity3D.lean) · [Algorithm](../Algorithms/StationaryReadout.lean) · [Local inequalities](../Proofs/StationaryCertificate.lean) · [Execution proof](../Proofs/StationaryTrajectory.lean)

**Lean result.** A deterministic algorithm finds a point with gradient norm at most $\varepsilon$ using at most

$$
N=\max\left(0,\left\lceil\frac{\varepsilon^{-2}-0.259}{1.00955}\right\rceil\right)
$$

exact joint value and gradient calls. The objective is differentiable on $\mathbb R^3$, its gradient is 1-Lipschitz and $f(x_0)-\inf f\le 1$. The guarantee holds for every start and every $\varepsilon>0$. No convexity, Hessian bound, bounded domain, attained minimum or knowledge of the infimum is required.

The idea is to use function values to decide when two large gradients already imply a small gradient at a third point. The algorithm can return that point without querying it. This saves about **23.7% in leading calls** against the strongest all-horizon iterate bounds compared below. Most of the saving comes from the output rule alone.

**Further mathematical result, outside Lean.** In the same dimension the joint bound beats a lower bound for *all* deterministic gradient-only algorithms by about 0.946% in leading calls. Even if we let a deterministic algorithm postprocess the entire transcript arbitrarily, following a constant-step gradient descent (GD) path has an exact asymptotic cost of about $0.991596/\varepsilon^2$. The algorithm above needs about $0.990540/\varepsilon^2$. The difference is small, about **0.106%**. The distinction is that no choice of output on the fixed-step path can recover it. The supplement derives this comparison, including the role of dimension three, and gives a reproducible interval certificate.

[Ou, Paudice and Wang, §1.1](https://arxiv.org/pdf/2612.42959#page=2) give the whole-space model. Their [Theorem 4](https://arxiv.org/pdf/2612.42959#page=6) brackets the deterministic exponent in three dimensions between $(\sqrt{17}-1)/2$ up to logarithmic factors and $2$. **That exponent question remains open.** The formal result improves the upper constant. The supplemental converse restricts query locations, so it cannot supply a lower bound against all algorithms allowed by the setup.

## The algorithm

Rescale by $F(z)=f(x_0+\varepsilon z)/\varepsilon^2$. This gives a target norm of one and a gap allowance $D=\varepsilon^{-2}$. The code works in original units. Set $v_i=F(x_i)$ and $g_i=\nabla F(x_i)$ in normalized coordinates. For the proof only we may shift all values by a common constant so the known floor $F(0)-D$ is zero.

Write the two quadratic bounds from query $i$ using

$$
a_i=x_i+g_i,\quad A_i=v_i+\Vert g_i\Vert ^2/2,\qquad
b_i=x_i-g_i,\quad B_i=v_i-\Vert g_i\Vert ^2/2.
$$

The bounds are $A_i-\Vert y-a_i\Vert ^2/2\le F(y)\le B_i+\Vert y-b_i\Vert ^2/2$. Evaluating at $b_i$ gives $B_i\ge0$. Comparing a lower and an upper bound at their midpoint gives the nonnegative slack

$$
\delta_{ij}=\Vert a_i-b_j\Vert ^2/4-A_i+B_j.
$$

At consecutive queries $j,i=j+1$, take $p=0.61,\ r=0.43$. Form

$$
u=(1-p)g_j+p(a_i-b_j)/2,\qquad
y=b_j+u,\qquad C=\Vert u\Vert ^2/r+2p\delta_{ij}/(1-r).
$$

Return a queried point if its gradient norm is at most one. Otherwise, when $C\le1$, return $y$. Indeed, apply the slack inequalities to the hypothetical reply at $y$. Adding $(1-p)\delta_{jy}+p\delta_{iy}+\delta_{yj}\ge0$ and completing the square gives $\Vert \nabla F(y)-u\Vert ^2\le 2p\delta_{ij}$. Weighted Cauchy yields $\Vert \nabla F(y)\Vert ^2\le C$. The calculation does not use a floor or require $y$ to lie on the segment.

For example, on $F(z)=z_1^2/2$ using untranslated coordinates with starting first coordinate $3$, a step of length factor $1.47$ gives first coordinate $-1.41$. Neither gradient is small. The slack vanishes and the certified output has first coordinate $0.3099$.

Query the start and repeat the following pair of steps, sharing the endpoint between blocks. For gradients $w,g,h$ at $x,x',x''$ respectively, use

$$
x'=x-1.47w,\qquad x''=x'-1.45g-0.05w.
$$

Test every adjacent pair. If no test has succeeded when calls run out, return $x_{\mathrm{last}}-(15/13)g_{\mathrm{last}}$. With zero calls return the start. The fixed-budget implementation pads a successful run by repeating the returned point and ignoring the replies. Each step uses constant vector storage. The guarantee counts joint oracle calls, and assumes exact arithmetic.

## Why these constants suffice

For a step from gradient $u$ to gradient $v$ with displacement $d=x_{\mathrm old}-x_{\mathrm new}$ set $\Delta=B_{\mathrm old}-B_{\mathrm new}$, $a=(1-r)/(2p)$ and $b=a/r$. A failed score and the reverse slack give

$$
R=\Vert v\Vert ^2-\Vert v+u-d\Vert ^2/4+a-b\Vert (1-p)u+p(v+u-d)/2\Vert ^2<\Delta,
$$

$$
\Delta\le U=\Vert u+v+d\Vert ^2/4-\Vert u\Vert ^2.
$$

For any $L\ge0$, let $M=(1+L)R-LU$. The nonconsecutive reverse slack also gives $\Delta_0+\Delta_1\le V=\Vert 2.52w+1.45g+h\Vert ^2/4-\Vert w\Vert ^2$. Choose $L_0,L_1,T$ by setting the three mixed coefficients of $M_0+M_1-TV$ to zero. This linear system gives approximately $0.01309846,0.03177169,0.02811801$ in that order. Dividing by $1-T$ yields a lower bound on the two-step drop in $B$. Its constant and coefficients on $\Vert w\Vert ^2,\Vert g\Vert ^2,\Vert h\Vert ^2$ are approximately $0.98303103,-0.15150246,0.51406924,0.67350710$. Converting to the drop in $F$ adds $1/2$ to the first norm coefficient and subtracts $1/2$ from the last. All are now positive. Thus if the three norms exceed one, the drop exceeds $2(1.00955)$. A single first step at the end gives a drop greater than $1.00831$ by cancelling its one mixed term. Lean checks the inequalities using rational arithmetic.

At the last point, both its gradient and the gradient at the fallback would have to exceed one to cause failure. Combining the two slack inequalities for this last step with the floor at its endpoint then charges more than $1.269799$ to the last value. In detail, for step factor $s=15/13$, use $R$ without the $a,b$ terms and $L=(s-1)/2$. The cross term cancels, and adding $\Vert u\Vert ^2/2$ to $M$ gives positive norm coefficients summing to $1/2+s-s^3/4$. Thus failure after $n\ge1$ calls requires

$$
D>1.269799+(n-1)1.00955-(1.00955-1.00831)>0.259+1.00955n.
$$

For $n=0$, $D\le0.259$ implies $\Vert g_0\Vert ^2\le2D<1$. This proves the claimed budget.

## What changes relative to prior bounds?

[Rotaru, Glineur and Patrinos, Theorem 2.4 and Proposition 2.15](https://arxiv.org/pdf/2406.17506v2#page=15) analyze the minimum iterate gradient. At lower curvature $-1$ and smoothness one the optimal leading constant for that fixed-step criterion is $3\sqrt3/4$. Their [Theorem 3.2](https://arxiv.org/pdf/2406.17506v2#page=20) gives the underlying interpolation conditions. [Bešević, Hexagon preprint, Theorem 2.1 and Table 1](https://hexagonmath.org/pdf/2612.03438v1#page=5) improves the all-horizon iterate slope with Heavy-Ball, giving leading call constant $2/1.540185$. Distance-two interpolation is already used in this literature. The difference here is to optimize what can be certified at a point chosen *after* reading the replies. This uses the value part of the joint oracle. The compared iterate methods can operate with gradients alone.

Here are worst-case call counts. For conventional GD we use the favorable convention that the last generated point can be returned without a query if all earlier tests failed. Counting a call at every iterate would add one. The sharp GD column is a two-sided calculation from the supplement. Its endpoints agree in these rows.

| Gap $D$ | GD, step $2/\sqrt3$ | Simple test | Retuned test | Optimal fixed-step GD with arbitrary output | Lean method |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 5 | 4 | 4 | 4 | 4 |
| 25 | 32 | 25 | 25 | 25 | 25 |
| 79 | 102 | 79 | 79 | 79 | 78 |
| 100 | 130 | 100 | 99 | 99 | 99 |
| 400 | 519 | 398 | 397 | 397 | 396 |
| 1,000 | 1,299 | 994 | 992 | 992 | 991 |
| 10,000 | 12,990 | 9,935 | 9,917 | 9,916 | 9,906 |

For column two use $\lceil(D-1/2)3\sqrt3/4\rceil$, by the same calculation as the last step above with $s=2/\sqrt3$. For columns three and four use $\lceil1+(D-1.269799)/S\rceil$. For the simple test take $(s,p,r)=(1.5,0.6,0.4)$. Eliminating the inner product with $L=1/19$ gives

$$
152(F(x)-F(x-su))\ge49\Vert u\Vert ^2+24\Vert v\Vert ^2+80C
$$

for successive gradients $u,v$, hence $S=153/152$. Retuning to $(1.461,0.613,0.429)$ and cancelling the cross term gives $S>1.008379$. The Lean method saves only about 0.116% in leading calls over this second elementary alternative. The first strict separation certified by the two bounds against arbitrary-output fixed-step GD occurs at 31 calls, for example $D=31.555$. The first integer $D$ with a separation is 79. All $D\ge978$ give a strict separation by the unrounded inequalities. For $D\le1/2$ zero calls suffice, so the public formula is loose on $(0.259,1/2]$.

These differences concern worst-case guarantees. No runtime or typical-instance advantage follows. A general unrestricted algorithm can always turn its proposed output into a queried point for one extra call. It is the restriction on where GD can query that makes a difference at leading order. We know of no matching lower bound for general algorithms. Even within short-memory methods the restart parameters are not claimed optimal. A calculation without restarts appears below.

## What do function values buy?

**Separate analytical comparison outside Lean.** Every deterministic algorithm given only gradients needs at least

$$
\max(0,\lceil D-1/2\rceil)
$$

calls, even with arbitrary adaptive query locations and an arbitrary output. This remains true if one function value is also provided at a location of the algorithm's choice. Thus the joint oracle upper bound beats even this lower bound by about **0.946% in leading calls**. At $\varepsilon=0.1$ it gives 99 calls against at least 100, and at $\varepsilon=0.01$ it gives 9,906 against at least 10,000. The comparison prices one joint reply and one gradient equally. It proves a separation in query counts, with no conclusion about running time or the optimal ratio.

This sharpens the elementary resisting construction of [Chewi, Bubeck and Salim, §2.3, Theorem 4](https://proceedings.mlr.press/v201/chewi23a/chewi23a.pdf#page=5). See also [the derivative-only lower bound for higher orders, Theorem 4.1](https://arxiv.org/pdf/2610.16295). The one-dimensional separation in *order* between gradient and joint oracles was already known. The point here is that the joint upper guarantee crosses a gradient-only barrier even in three dimensions. The simple $152/153$ procedure above already crosses it.

To prove the lower bound suppose $D>n+1/2$. Choose $H>1$ with $(n+1/2)H^2\le D$. Translate the start to zero. At the first gradient query choose a signed coordinate direction $e$ so the query has nonnegative projection onto $e$. Reply $He$ at every gradient query. With no gradient queries choose the sign from the output instead. Reply zero to the optional single value request, even if it comes first. Form the set $P$ of projections of all gradient queries and the deterministic output. Set

$$
F(x)=C+\int_0^{\langle e,x\rangle}\max(0,H-\mathrm{dist}(s,P))\,ds.
$$

Choose the additive constant to fit the optional value. The integrand is 1-Lipschitz and equals $H$ on $P$. The initial gap is its integral on the negative half-line. At most $n+1$ triangular tents contribute, each of area $H^2$, and the first contributes at most half. This proves admissibility and strict failure on a single fixed function consistent with every reply. No claim follows for algorithms that can take multiple values.

The bound is exact for deterministic gradient-only search on the real line. Take $n=\max(0,\lceil D-1/2\rceil)$. Query the start and move two units against the derivative sign after each failed test, returning the last proposed point without another query. If it too failed, all $n+1$ derivative magnitudes would exceed one with a common sign by Lipschitz continuity. On each interval the signed magnitude in the original sign direction is greater than $1-\min(t,2-t)$ at distance $t\in[0,2]$ from its start. Integration gives a drop greater than one. The final point still costs more than $1/2$ by descent, a contradiction. For zero calls simply return the start. Only the lower argument extends here to arbitrary query paths in three dimensions.

## Supplement A. What can any output rule infer from a transcript?

**Scope.** The remainder is mathematical analysis outside the Lean theorem. The comparison family makes $n\ge1$ queries starting at the given point with $x_{i+1}=x_i-\alpha g_i$. Any real $\alpha$ may be selected before the first reply, including as a function of the budget and accuracy. Any deterministic output is permitted, including points outside the span of the data. A rule that stops early can retain its output while the path continues. Let $J_n$ be the supremum of gap allowances on which some such rule succeeds at target one. We will show

$$
1.269799+(n-1)S_{\star}\le J_n\le1.3+(n-1)S_{\star},
\qquad S_{\star}=1.00847486959799613949\ldots
$$

The leading coefficient is exact. The finite intercept is bracketed. We first derive a criterion that applies to *any* finite transcript lying in a plane, regardless of how its queries were chosen.

### Interpolation with a floor

A nonempty finite set of readings is feasible with floor zero exactly when all $B_j$ and $\delta_{ij}$ are nonnegative. For sufficiency define

$$
U(z)=\min_j(B_j+\Vert z-b_j\Vert ^2/4),\qquad
F(x)=\max_z(U(z)-\Vert z-x\Vert ^2/2).
$$

The maximand is coercive downwards and $1/2$-strongly concave. At $x_i$ its unique maximizer is $a_i$, since the $i$th quadratic is active there by the slack conditions and is itself maximized there after the subtraction. The value is $v_i$. Adding the two strong concavity bounds at inputs $x,x'$ shows that the change in maximizer satisfies $\Vert \Delta z\Vert ^2\le2\langle\Delta z,\Delta x\rangle$. Thus $z(x)-x$ is 1-Lipschitz. Testing each maximizer at the other input sandwiches the first-order remainder by terms of order $\Vert \Delta x\Vert ^2$, so $\nabla F(x)=z(x)-x$. This interpolates the gradients. Taking $z=x$ gives $F(x)\ge0$.

### A necessary and sufficient test for planar data

Fix a feasible nonempty transcript with floor zero. Take independent probability weights on the two sets of pairs $(a_i,A_i)$ and $(b_j,B_j)$. Use their means $a,b$ and adjusted heights

$$
A=\mathbb E A_i-\mathrm{Var}(a_i)/4,\qquad
B=\mathbb E B_j+\mathrm{Var}(b_j)/4,
$$

where variance is mean squared distance to the mean. Set $u=(a-b)/2$, $d=\Vert u\Vert $, $\delta=d^2-A+B=\mathbb E\delta_{ij}$. For a possible output $y$ with gradient $h$, the two averaged slack inequalities imply

$$
\Vert h-u\Vert ^2\le\Vert y-(a+b)/2\Vert ^2+2\delta.
$$

Suppose all locations after translation and all gradients lie in the same linear plane in three-space. **Every proposed output admits some interpolant with gradient norm at least one there if and only if both conditions below hold for all independent mixtures.** The interpolant may depend on the proposed output.

1. $\delta\ge\phi(d)$, where $\phi(d)=\max(1-d,0)^2/2$.
2. Put $\lambda_{\star}=0$ if $d=0$ or $\delta\ge1/2$. Otherwise take the positive root of $6d^2\lambda_{\star}(1+\lambda_{\star})=1/2-\delta$. Require $B\ge3/4+d^2\lambda_{\star}^2(3+4\lambda_{\star})$.

In fact this gives an **exact test for non-strict success**. There exists an output guaranteed to have norm of the gradient at most one precisely when some mixture satisfies either

$$
d+\sqrt{2\delta}\le1,\qquad\text{or}\qquad
B\le3/4+d^2\lambda_{\star}^2(3+4\lambda_{\star}).
$$

The respective outputs are $(a+b)/2$ and $b-2\lambda_{\star}u$. Either certificate works in any dimension, without a plane assumption. Planarity in three-space is used for the converse. If every $B_i\ge4/5$, condition 1 alone suffices for the original at-least-one assertion.

**Proof.** Write $z=F(y)-\Vert h\Vert ^2/2$. Interpolation asks for a common $z$ above zero and all $A_i-\Vert y-h-a_i\Vert ^2/4$, and below all $B_j+\Vert y+h-b_j\Vert ^2/4-\Vert h\Vert ^2$. Compare each lower endpoint to each upper endpoint. Expand and replace $\Vert h\Vert ^2$ by $k$ with $k\ge1$ and $k\ge\Vert h\Vert ^2$. Each difference is affine in $(h,k)$ with coefficient $1/2$ or $3/4$ on $k$. The relaxation is exact. Preserve the in-plane component of $h$ and fill its perpendicular component to reach length $\sqrt k$ with the sign of the perpendicular part of $y$. The paired differences are unchanged, and the zero-versus-upper differences cannot increase.

For fixed $y$ the relaxed inequalities can be satisfied together if each nonnegative weighted sum can separately be made nonpositive. Indeed the vector of differences plus the nonnegative orthant gives a closed convex set. Upper bounds on the differences bound $k$ by their positive coefficients and $\Vert h\Vert \le\sqrt k$, giving closedness. If zero is outside, strict separation yields a nonnegative separating weight vector. For any one such sum only the marginals matter. Any desired normalized marginals can be realized using independent weights.

For weights supported on paired comparisons alone, normalize to total mass one. The averaged inequality above is the resulting constraint. The hardest $y$ is the midpoint. The minimum distance of $u$ from vectors of length at least one is $\max(1-d,0)$, giving condition 1.

Otherwise normalize the weight comparing zero to upper endpoints to one. Write $\lambda$ for the weight on paired comparisons, and use the normalized front and combined back marginals. With $y=b+2v$ the weighted inequality becomes

$$
B\ge(3+2\lambda)\Vert h\Vert ^2/4-\lambda\delta-(1+2\lambda)\Vert v\Vert ^2+
2\lambda\langle v,u\rangle-\langle v+\lambda u,h\rangle.
$$

Put $c=4\lambda(1+\lambda)d$ and $\rho=\max(1,\lambda d/(1+\lambda))$. For a fixed length $s\ge1$ minimize by aligning $h$ with $v+\lambda u$. At fixed $t=\Vert v+\lambda u\Vert $ the hardest direction for this vector is along $u$ (arbitrary if $d=0$). Apart from $-\lambda\delta-(3\lambda^2+2\lambda^3)d^2$ the expression is

$$
(3+2\lambda)s^2/4-ts-(1+2\lambda)t^2+ct.
$$

Its saddle on $s\ge1,t\ge0$ has $s=\rho$, $t=\max(0,c-\rho)/(2+4\lambda)$ by the two one-variable optimality conditions. Thus for each $\lambda$, we need

$$
B\ge\Psi(\lambda)=
\frac{3+2\lambda}{4}\rho^2-\lambda\delta
 -(3\lambda^2+2\lambda^3)d^2+
 \frac{\max(0,c-\rho)^2}{4(1+2\lambda)}.
$$

It remains to maximize this expression over $\lambda$, assuming condition 1.

* For $\rho=1,c\le1$, we obtain $3/4+\lambda(1/2-\delta)-(3\lambda^2+2\lambda^3)d^2$. Its maximum is at $\lambda_{\star}$ by differentiation, including the constant case. This point belongs to the branch since $4\lambda_{\star}(1+\lambda_{\star})d\le2/3$ by condition 1. Substitution gives condition 2.
* For $\rho>1$ the expression reduces to $-\lambda\delta\le0$.
* For $\rho=1,c\ge1$ it is $(1+\lambda-\lambda d)^2/(1+2\lambda)-\lambda\delta$, convex as a quadratic over a positive linear denominator minus a linear term. Thus on a finite branch it is bounded by the endpoint values. If the branch is unbounded, $d\le1$ and its limiting slope $(1-d)^2/2-\delta$ is nonpositive. Then its left endpoint suffices.

The $4/5$ bound follows directly. In the first branch substitute $\phi(d)$ for $\delta$ and maximize the quadratic over $d\le1$ (for $d>1$ bound by its value at one). This gives $3/4+\lambda/(2+12\lambda+8\lambda^2)\le4/5$ by $(2\lambda-1)^2\ge0$.

For the non-strict version, either displayed certificate suffices. For the second, setting $v=-\lambda_{\star}u$ eliminates the linear term in $h$, so any norm strictly above one contradicts the weighted inequality. Conversely, if both certificate inequalities fail strictly for every mixture, the same holds at some target just above one. Indeed rescale the data to unit target and use compactness of the product of simplices and continuity. Near $d=0$ the strict first inequality in the failure direction gives $\delta>1/2$, hence $\lambda_{\star}=0$ locally. Applying the at-least-one assertion at the slightly higher target rules out every proposed output.

## Supplement B. Exact leading cost of fixed-step GD with arbitrary output

### The hard transcript

First take $1\le\alpha\le3$. We specify four algebraic constants $a,g,S_{\star},v$ below. Put $t=\alpha-a$, $G=g+vt+t^2/4$, $T=1-G$. Both $G,T$ are positive by the endpoint and vertex values. Up to translating the start, give the replies

$$
g_i=(\sqrt G,(-1)^i\sqrt T,0),\qquad
x_i=(-\alpha\sqrt G\,i,(\alpha/2)(-1)^i\sqrt T,0),
$$

$$
B_i=0.8+(n-1-i)S_{\star},\qquad v_i=B_i+1/2,\qquad 0\le i<n.
$$

These follow the required GD trajectory. For $k=i-j$, writing $[k\text{ odd}]$ for the parity indicator, expansion gives

$$
\delta(k)=Lk^2+Mk+N[k\text{ odd}],\quad L=G\alpha^2/4,\quad
M=S_{\star}-G\alpha,\quad N=T(\alpha^2/4-1).
$$

For independent indices $i,j$ drawn from the two marginals, $\delta=\mathbb E\delta(k)$ and

$$
d^2=G(1-\alpha\mathbb E k/2)^2+
\frac T4\left((1+\alpha/2)\mathbb E(-1)^i+(1-\alpha/2)\mathbb E(-1)^j\right)^2.
$$

We verify $\delta\ge\phi(d)$ uniformly, including arbitrary mixtures and arbitrarily many queries.

1. The certificate below checks $\delta(k)\ge0$ at $k=\pm1,\ldots,\pm4$, the stronger bound $1/2$ at absolute values 3 and 4, and nonnegative outward increments of length two there. Convexity on each parity extends these conclusions. It also checks $L\ge |N|$. The difference from the secant through 1 and 2 is $L(k-1)(k-2)+N([k\text{ odd}]-2+k)$, nonnegative at all integers by this last bound. At $d=0$ we have $\mathbb E k=2/\alpha$, where the script verifies that this secant is at least $1/2$.
2. Minimize $\delta-\phi(d)$ on the two probability simplices. If two indices in one support are at distance at least three, transfer equal positive masses from them two steps toward each other. This preserves the mean and mean parity sign and strictly decreases the second moment. By independence and $L>0$ this contradicts minimality. Each support therefore fits in three consecutive indices.
3. For three indices, fix the other marginal. The vector $u$ ranges over a triangle and the slack is affine there. If the triangle degenerates (back marginal at $\alpha=2$), minimize the slack with the mean fixed to reach the boundary. Otherwise restrict to the ray through $u$ from zero. Along it the objective is concave, since $\phi$ is convex in the radius. A minimum occurs on the boundary or at zero. Zero cannot violate the condition by step 1. Repeating for the other marginal reduces a possible violation to two indices per marginal.
4. Shift the supports to $(k,k+r)$ and $(0,s)$ with $r,s\in\{1,2\}$, allowing zero weights. A common shift only changes the transverse sign. If $|k|\ge5$, all index differences have absolute value at least three. This leaves 36 choices. For weights $x,y$ on the second indices, check throughout the unit cube in $(x,y,(\alpha-1)/2)$ that at least one of the following polynomials is nonnegative.

$$
e=d^2+2\delta-1,\qquad F_0=8\delta-z^2,\qquad z=1+2\delta-d^2.
$$

Indeed $e\ge0$ suffices for $d+\sqrt{2\delta}\ge1$, and otherwise squaring reduces the condition to $F_0\ge0$.

For $\alpha\le1$ use a constant unit gradient and $B_i=B_0-i\alpha$, with $B_0=0.8+(n-1)\max(\alpha,0)$. Here $\delta=\mathbb E[(\alpha k/2)^2]\ge(1-d)^2$ by Jensen and $d=|1-\alpha\mathbb E k/2|$. For $\alpha\ge3$ use alternating opposite unit gradients, $x_i=(\alpha/2)g_i$ up to translation and $B_i=0.8$. Put $t=\alpha/2$ and let $p,q$ be the two mean signs. Then $d=|(1+t)p-(t-1)q|/2$ and $\delta=(t^2-1)(1-pq)/2$. Multiplying the expression inside the absolute value by $q$ gives $(t+1)pq\le2d+t-1$. Thus $\delta\ge(t-1)(1-d)$, sufficient when $d\le1$.

Consequently every transcript is feasible with floor zero and satisfies Supplement A. If the gap allowance exceeds $1.3+(n-1)S_{\star}$, multiply locations about the start and gradients by a common factor just above one, and values by its square, staying within the allowance. Present these scaled replies first. Inverse-scale the deterministic output and use Supplement A there. Scaling this interpolant back preserves smoothness and all replies and forces gradient norm strictly above one at the actual output. This supplies one fixed objective for the given rule. It proves the upper bound on $J_n$.

### Why the algebraic constant appears

The hardest mixtures touch two edges. Fix an actual back $j$ and give front $j+\sigma$ weight $q$ and front $j$ the remaining weight, where $\sigma=\pm1$. Write

$$
\ell=\alpha^2/4+(1+\alpha)T,\qquad m_\sigma=T+\alpha(T+\sigma G)/2,\qquad
D_\sigma=\ell-2m_\sigma+\sigma S_{\star}.
$$

On this edge $d^2=1-2m_\sigma q+\ell q^2$, $\delta=qD_\sigma$. Omitting the subscripts, $z=q[2(m+D)-\ell q]$. Wherever $z\ge0$, $F_0\ge0$ follows from

$$
H_\sigma=27\ell D_\sigma-4(m_\sigma+D_\sigma)^3\ge0.
$$

Indeed for $q\ge0$ with nonnegative bracket the maximum of $q[2(m+D)-\ell q]^2$ occurs at $2(m+D)/(3\ell)$ and equals $32(m+D)^3/(27\ell)$. For $z<0$ we have $e\ge0$.

Choose $a,g,S_{\star},v$ so that both $H_\sigma$ and their first derivatives in $t$ vanish at zero, including the variation in $G$. Use the isolated solution near

$$
(1.46242671664725406,\ 0.59919042403010447,\ 1.00847486959799614,\ -0.53168671965177174).
$$

The verifier isolates the root and certifies $H_\sigma/t^2>0$ after removing the two vanishing coefficients. This handles the contact edges analytically. The remaining boxes are checked by polynomial bounds as described below.

### Matching upper procedure for this comparison family

Take $\alpha=a$ and evaluate the edge formulas at $t=0$. Define $q_\sigma=2(m_\sigma+D_\sigma)/(3\ell)$, $r_\sigma=1-\ell q_\sigma^2$. Test the forward score with $(p,r)=(q_+,r_+)$ and the reversed score with $(q,s)=(q_-,r_-)$. Reversing exchanges the indices in both the slack and the candidate. The parameters lie respectively in $(0.61253,0.61255)$, $(0.42907,0.42909)$, $(0.11277,0.11279)$, $(0.98064,0.98066)$ by interval substitution.

For two successive gradients $u,v$ and displacement $\alpha u$, retain the lower expression $R$ above. The failed reverse score strengthens $U$ by adding

$$
-\frac{1-s}{2q}+\frac{1-s}{2qs}\Vert (1-q/2)v+q(1+\alpha)u/2\Vert ^2.
$$

As before choose $L$ to cancel the mixed coefficient of $(1+L)R-LU$ with this revised $U$. Equivalently if the two mixed coefficients are $l_R,l_U$, take $L=l_R/(l_U-l_R)$. The isolating intervals give $0.056<L<0.059$ and squared norm coefficients in $(-0.16,-0.15)$ and $(0.66,0.68)$ before converting to the drop in function values. After conversion both are positive.

At the root, $H_\sigma=0$ implies $D_\sigma=\ell^2 q_\sigma^3/2$. Consequently $d=r_\sigma$ and $q_\sigma D_\sigma=\phi(r_\sigma)$ on each contact edge. Both scores are exactly one on the alternating unit transcript, so both drop inequalities are equalities there when written non-strictly. Its value drop is $S_{\star}$. The constant and the two norm coefficients in the combined bound thus sum to $S_{\star}$ exactly. If both scores and both queried gradients fail the tests on an actual step, the value drop exceeds $S_{\star}$. The same terminal step as in Lean proves the lower bound on $J_n$. In particular the best asymptotic call coefficient for this comparison family is $1/S_{\star}$.

### Independent reproduction of the interval calculation

Save the code below as a CommonJS file and run it with Node.js. The root box endpoints are printed in units of $10^{-30}$. The check visited 1,452 boxes with maximum depth 21, using the contact rule in 21 leaves. This is a computer-assisted part of the proof, separate from the Lean checks.

* The script builds $16^3 H_\sigma$ as integer polynomials, encoding monomial exponents as decimal digits (each degree is at most nine). Let $f$ collect their constant and linear coefficients in $t$. Floating point proposes a center $X$ and inverse matrix $M$ only. Integer interval arithmetic, with directed rounding, checks in each row that $|(Mf(X))_i|+R\sum_j\sup |(I-MDf)_{ij}|<R$ throughout the box of radius $R=10^{-18}$. Thus $x\mapsto x-Mf(x)$ contracts the box into itself, and $M$ is invertible by the norm bound. The root is unique in the box. Removing the two zero coefficients gives polynomials of degree at most seven checked on $[-0.47,1.54]$.
* For the mixture checks, products use the binomial product rule for Bernstein basis functions. All three polynomials have degree at most eight in $\alpha$. Nine equally spaced values recover the coefficients in that coordinate by Lagrange interpolation, multiplied by $8!\cdot280$ to keep the conversion integral. Midpoint subdivision uses de Casteljau averaging. Nonnegative coefficients suffice since the basis is nonnegative.
* On a box touching a certified edge with $z\ge0$ throughout, the coefficient polynomial on the contact face equals its restriction to that face. The edge proof covers it. All remaining coefficients must still be nonnegative for $F_0$. The flags follow the back-weight coordinate through subdivisions.

<details>
<summary>Interval verifier for Supplement B</summary>

```js
"use strict";
// Interval arithmetic, all rounded outwards at fixed denominator. Floating point
// values are used to propose an inverse and an initial root approximation only.
const P=10n**30n, I=x=>[BigInt(x)*P,BigInt(x)*P], neg=x=>[-x[1],-x[0]];
function add(...v){return v.reduce(([a,b],[c,d])=>[a+c,b+d],I(0))}
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
function floor(a,b){return a>=0n?a/b:-((-a+b-1n)/b)}
function mul2([a,b],[c,d]){
    let m=[a*c,a*d,b*c,b*d];
    return [floor(m.reduce(min),P),-floor(-m.reduce(max),P)];
}
const mul=(...v)=>v.reduce(mul2,I(1)),scale=(x,n)=>mul2(x,I(n));
const ab=x=> max(-x[0],x[1]);
function div(x,n){let b=BigInt(n);return [floor(x[0],b),-floor(-x[1],b)]}
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const bin=[[1n]];
for(let n=1;n<=12;n++)bin.push(seq(n+1,i=>(bin[n-1][i-1]||0n)+(bin[n-1][i]||0n)));
const pp=(i)=>new Map([[10**i,1n]]),pc=n=>new Map([[0,BigInt(n)]]);
function pa(...v){
    let r=new Map;
    for(let m of v)for(let [k,x] of m)r.set(k,(r.get(k)||0n)+x);
    return r;
}
function pm(...v){
    return v.map(t=>typeof t==="number"?pc(t):t).reduce((a,b)=>{
        let r=new Map;
        for(let [i,x] of a)for(let [j,y] of b)r.set(i+j,(r.get(i+j)||0n)+x*y);
        return r;
    });
}
// Variables ordered a*,g*,S*,g',u. Polynomial encoding in base ten.
const [a,g,S,v,t]=seq(5,pp),al=pa(a,t),G4=pa(pm(4,g),pm(4,t,v),pm(t,t)),
 T4=pa(pc(4),pm(-1,G4)),l=pa(pm(4,al,al),pm(4,pa(pc(1),al),T4));
const H=[1,-1].map(s=>{
    const m=pa(pm(4,T4),pm(2,al,pa(T4,pm(s,G4)))),d=pa(l,pm(-2,m),pm(16*s,S));
    const z=pa(d,m);
    return pa(pm(432,l,d),pm(-4,z,z,z));
});
function coeff(f,k){return new Map([...f].filter(([i])=>Math.floor(i/10000)==k).map(([i,x])=>[i%10000,x]))}
function partial(f,k){
    let r=new Map;
    for(let [i,x] of f){let m=Math.floor(i/10**k)%10;if(m)r.set(i-10**k,x*BigInt(m))}
    return r;
}
function val(f,X) {
    let sum=I(0);
    for(let [i,x] of f) {
        let z=I(x);
        for(let j=0;j<X.length;j++,i=Math.floor(i/10))
            for(let k=0;k<i%10;k++)z=mul2(z,X[j]);
        sum=add(sum,z);
    }
    return sum;
}
const F=H.flatMap(h=>[coeff(h,0),coeff(h,1)]);
const J=X=>F.map(f=>seq(4,k=>val(partial(f,k),X)));
function propose(X) {
    const a=J(X).map((row,i)=>row.map(w=>Number(w[0])/Number(P)).concat(seq(4,j=>i===j?1:0)));
    for(let i=0;i<4;i++){
        a[i]=a[i].map(x=>x/a[i][i]);
        for(let j=0;j<4;j++)if(i!==j)a[j]=a[j].map((x,k)=>x-a[j][i]*a[i][k]);
    }
    return a.map(row=>row.slice(4).map(x=>{let b=BigInt(Math.round(x*1e18))*10n**12n;return [b,b]}));
}
const dot=(u,v)=>add(...u.map((x,j)=>mul2(x,v[j])));
let X=[1462426721n,599190422n,1008474870n,-531686718n].map(x=>div(I(x),10**9));
for(let it=0;it<4;it++){
    let z=F.map(f=>val(f,X));
    X=propose(X).map((row,i)=>{let b=X[i][0]-dot(row,z)[0];return [b,b]});
}
const rad=10n**12n; // 1e-18
const box=X.map(([x])=>[x-rad,x+rad]);
const M=propose(X),JJ=J(box),FF=F.map(f=>val(f,X));
for(let i=0;i<4;i++){
    let norm=0n;
    for(let j=0;j<4;j++)norm+=ab(add(I(i===j?1:0),neg(dot(M[i],JJ.map(row=>row[j])))));
    if(ab(dot(M[i],FF))*P+norm*rad>=P*rad)throw Error('root');
}
console.log("certified root",box);
// H/t^2 coefficients for t=alpha−a*. Bernstein over the slightly larger interval [-.47,1.54].
function check(c,n=0){
    if(c.every(a=>a[0]>0n))return;
    if(n>24)throw Error('H');
    let l=[],r=[];
    while(c.length){
        l.push(c[0]);r.unshift(c.at(-1));c=c.slice(1).map((v,i)=>div(add(v,c[i]),2));
    }
    check(l,n+1);check(r,n+1);
}
const pw=(x,i)=>mul(...seq(i,()=>x));
const t0=div(I(-47),100),w=div(I(201),100);
for(let h of H){
    const co=seq(8,i=>val(coeff(h,i+2),box));
    const tr=seq(8,k=>add(...co.slice(k).map((x,i)=>mul(x,I(bin[k+i][k]),pw(t0,i),pw(w,k)))));
    check(seq(8,i=>add(...tr.slice(0,i+1).map((x,k)=>div(scale(x,bin[i][k]),bin[7][k])))));
}
console.log("H/t^2 strictly positive");

{
const [a,g,S,v]=box;
function atom(A,i,j) {
    const t=add(A,neg(a));
    const G=add(g,mul(v,t),div(mul(t,t),4)),T=add(I(1),neg(G));
    const k=i-j;
    const u=add(I(1),div(scale(A,-k),2));
    const w=scale(k%2 ? div(A,2):I(1),i%2?-1:1);
    const delta=add(mul(w,w),mul(G,add(mul(u,u),neg(mul(w,w)))),I(-1),scale(S,k));
    return {u,w,delta,G,T};
}
function splitRow(a) {
    let b=a, lo=[],hi=[];
    while(b.length) {
        lo.push(b[0]); hi.unshift(b.at(-1));
        b=b.slice(1).map((x,i)=>div(add(x,b[i]),2));
    }
    return [lo,hi];
}
const cv=seq(9,j=>{
    let a=[bin[8][j]*(j%2?-1n:1n)];
    for(let m=0;m<=8;m++)if(m!==j)
        a=seq(a.length+1,i=>BigInt(8-m)*(a[i-1]||0n)-BigInt(m)*(a[i]||0n));
    return a.map((v,i)=>v*280n/bin[8][i]);
});
function bernstein(vals) {
    return seq(9,i=>add(...vals.map((v,j)=>scale(v,cv[j][i]))));
}
function scalarCheck(a,n=0) {
    if(a.every(x=>x[0]>=0n))return;
    if(n>24 || a[0][1]<0n)throw Error('scalar check failed');
    for(const z of splitRow(a))scalarCheck(z,n+1);
}
const alpha=i=>div(I(4+i),4);
function prove(f) {scalarCheck(bernstein(seq(9,i=>f(alpha(i)))))}
for(const z of [-1,1]){
    for(let k=1;k<=4;k++)
        prove(A=>add(atom(A,z*k,0).delta,div(I(k>=3?-1:0),2)));
    for(let k=3;k<=4;k++)
        prove(A=>add(atom(A,z*(k+2),0).delta,neg(atom(A,z*k,0).delta)));
}
for(const sign of [-1,1])
    prove(A=>{const {G,T}=atom(A,0,0);return add(mul(G,A,A),scale(mul(T,add(mul(A,A),I(-4))),sign))});
prove(A=>add(mul(add(scale(A,2),I(-2)),atom(A,1,0).delta),mul(add(I(2),neg(A)),atom(A,2,0).delta),div(neg(A),2)));
const matrix=(n,f)=>seq(n,i=>seq(n,j=>f(i,j)));
function product(n,fun) {
    return matrix(2*n+1,(i,j)=>{
        let acc=I(0);
        for(let l=Math.max(0,i-n);l<=Math.min(i,n);l++)
        for(let m=Math.max(0,j-n);m<=Math.min(j,n);m++)
            acc=add(acc,scale(fun(l,m,i-l,j-m),bin[n][l]*bin[n][m]*bin[n][i-l]*bin[n][j-m]));
        return div(acc,bin[n*2][i]*bin[n*2][j]);
    });
}
function plane(A,k,r,s) {
    const m=matrix(2,(i,j)=>atom(A,k+r*i,s*j));
    const {G}=m[0][0];
    const d2=product(1,(i,j,l,b)=>{
        const w=mul(m[i][j].w,m[l][b].w);
        return add(w,mul(G,add(mul(m[i][j].u,m[l][b].u),neg(w))));
    });
    const delta=product(1,(i,j)=>m[i][j].delta);
    const e=matrix(3,(i,j)=>add(d2[i][j],scale(delta[i][j],2),I(-1)));
    const z=matrix(3,(i,j)=>add(I(1),scale(delta[i][j],2),neg(d2[i][j])));
    const f=product(2,(i,j,l,m)=>add(scale(delta[i][j],8),neg(mul(z[i][j],z[l][m]))));
    return [e,f,z];
}
function split(a) {
    let b=seq(a[0].length,i=>seq(a[0][0].length,j=>splitRow(a.map(t=>t[i][j]))));
    return [b.map(r=>r.map(z=>z[0])),b.map(r=>r.map(z=>z[1]))];
}
const allPositive = a => a.every(r=>r.every(z=>z.every(x=>x[0]>=0n)));
let count=0,maxdepth=0,contact=0;
function verify(e,f,z,axis,left,right,depth=0) {
    count++;maxdepth=Math.max(maxdepth,depth);
    if(allPositive(e)||allPositive(f))return;
    if(axis===0 && (left||right)&&allPositive(z)) {
        // The root certificate proves H>=0 on a contact face.
        // For z>=0 there this implies F>=0, so no sign check is
        // required for that face's own coefficient polynomials.
        if(allPositive(f.slice(left?1:0,right?-1:f.length))){contact++;return;}
    }
    if(depth>70 || (e[0][0][0][1]<0 && f[0][0][0][1]<0))throw Error('failed at depth '+depth);
    const [e0,e1]=split(e),[f0,f1]=split(f),[z0,z1]=split(z);
    verify(e0,f0,z0,(axis+2)%3,left,right&&axis!==0,depth+1);
    verify(e1,f1,z1,(axis+2)%3,left&&axis!==0,right,depth+1);
}
for(let k=-4;k<=4;k++)for(let r=1;r<=2;r++)for(let s=1;s<=2;s++) {
    const m=seq(9,i=>plane(alpha(i),k,r,s));
    const [e,f,z]=[0,1,2].map(t=>matrix(m[0][t].length,(i,j)=>bernstein(m.map(a=>a[t][i][j]))));
    const face=j=>r===1 && (k===s*j||k+1===s*j);
    try {verify(e,f,z,1,face(0),face(1))} catch(ex){console.log({k,r,s});throw ex}
}
console.log({count,maxdepth,contact});
}
```

</details>

## Supplement C. How much does restarting cost?

Here is an internal comparison obtained while testing the bound, also outside Lean. Use the same single forward test with $x_{i+1}=x_i-\alpha g_i-\beta g_{i-1}$, $\alpha=1.46,\beta=0.04,g_{-2}=g_{-1}=0$. The budget $\max(0,\lceil(D-0.153)/1.0102\rceil)$ suffices. Its allowance overtakes the Lean formula after 163 calls before integer rounding. Its leading call saving over the Lean method is about 0.064%. Neither value is an optimality claim for this larger family.

For $n=m+1$ calls, $m\ge1$, write $(v,w,g,h)=(g_{i-2},g_{i-1},g_i,g_{i+1})$ and $e=1+\alpha+\beta$. With displacement $\alpha g+\beta w$, expand the same $M_i=(1+L)R_i-LU_i$ as

$$
X+W\Vert w\Vert ^2+G\Vert g\Vert ^2+H\Vert h\Vert ^2+
Y\langle w,g\rangle+Z\langle w,h\rangle+J\langle g,h\rangle.
$$

Put $V_i=\Vert \beta v+ew+\alpha g+h\Vert ^2/4-\Vert w\Vert ^2$. For $i\ge1$ this bounds $\Delta_{i-1}+\Delta_i$ above by nonconsecutive interpolation. Solve $J+Y=T[e(\alpha+\beta)+\alpha]/2$ and $Z=T(e+\alpha\beta)/2$ for $L,T$, giving approximately $0.00383051123,0.02198015963$. Summing gives

$$
(1-2T)(B_0-B_m)\ge \sum_{i=0}^{m-1}(M_i-TV_i)+T(V_0-\Delta_0)-T\Delta_{m-1}.
$$

Here $V_0$ is purely algebraic. The ordinary reverse bounds and weighted Cauchy give $V_0-\Delta_0\ge-0.23\Vert g_0\Vert ^2-0.25\Vert g_1\Vert ^2$ and $\Delta_{m-1}\le0.035\Vert g_{m-2}\Vert ^2+1.1525\Vert g_{m-1}\Vert ^2+0.875\Vert g_m\Vert ^2$.

The two equations cancel the interior products at lags one and two. The remaining endpoint products on pairs $(m,m-1),(m-1,m-2),(m,m-2)$ have coefficients $J-T\alpha/2,T\beta e/2,T\beta\alpha/2$, all positive. Bound each below by minus its coefficient times the mean of the two squared norms. The total endpoint penalties, including the preceding two corrections, have coefficient sum below $0.10162$. Treat the lag-three term $-T\beta\langle v,h\rangle/2$ the same way. The four remaining bulk coefficients are

$$
b_v=-T(\beta^2+\beta)/4,\quad b_w=W-T(e^2/4-1),\quad
b_g=G-T\alpha^2/4,\quad b_h=H-T(1+\beta)/4.
$$

The first three are negative with sum greater than $-0.149$, and $b_h>0.644$. Add the initial charge $\Vert g_0\Vert ^2/2$ and the terminal lower bound on $B_m$. The last step calculation above gives $B_m>(1.269799-1/2)-c(\Vert g_m\Vert ^2-1)$ with $c=(3\lambda^2+2\lambda^3)$, $\lambda=1/13$. All actual squared norm coefficients are positive even if endpoint penalties coincide. Replace them by one. Replacing the two fictitious zero norms by one also weakens the bound. Rational substitution gives $(X+b_v+b_w+b_g+b_h)/(1-2T)>1.0102$ and $0.10162/(1-2T)<0.10630$. Hence failure requires $D>1.269799+1.0102m-0.10630>0.153+1.0102n$. Zero and one call follow directly from the initial and terminal bounds.
