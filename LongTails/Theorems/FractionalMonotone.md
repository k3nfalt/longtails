# How much does fixed relative error cost in monotone root finding?

For a monotone Lipschitz operator, even a fixed bias can change the power of inverse accuracy in the oracle complexity. The [upper bound](FractionalMonotone.lean) attains the power

$$
\gamma=\frac{\pi}{2\arccos\alpha}
$$

up to logarithmic factors for every fixed relative error $0<\alpha<1$. The exponent is $3/2$ at $\alpha=1/2$, equals two at $\alpha=1/\sqrt{2}$ and diverges as $\alpha$ approaches one. The algorithm works in every finite dimension, even if the bias changes with the transcript. The [existing lower bound](RelativeErrorMonotoneLowerBound.md) needs large dimension and only uses fixed biased maps.

## Information and guarantee

In the [setup](../Setups/RelativeMonotoneEquations.lean), $F:\mathbb R^d\to\mathbb R^d$ satisfies

$$
\langle F(x)-F(y),x-y\rangle\ge 0,\qquad
\lVert F(x)-F(y)\rVert\le L\lVert x-y\rVert
$$

for all pairs, and some unknown $z$ has $F(z)=0$ and $\lVert z\rVert\le R$. The algorithm knows the dimension $d$, $L>0$, $R\ge0$, $\varepsilon>0$ and $0\le\alpha<1$. The public field $\gamma$ is fixed by equality. Each call at any $x$ returns one vector $r$ satisfying

$$
\lVert r-F(x)\rVert\le\alpha\lVert F(x)\rVert.
$$

This holds for every history and seed. There is no unbiasedness, independence, continuity of replies, derivative access or value oracle. Coordinatewise relative rounding with exact zeros suffices, provided there is no underflow or overflow. This models errors in the returned vector. Internal arithmetic is exact.

For example, write $v=(x,y)-z$ in two player blocks. Take $F(x,y)=(Bv_y,-B^\top v_x)+C^\top\tanh(Cv)$ with $C$ block diagonal across players and dense within each block. This is the saddle operator of a bilinear game with convex and concave log-cosh terms. The skew part cancels in the monotonicity pairing, and the other term is a convex gradient. The Lipschitz constant is at most $\lVert B\rVert+\lVert C\rVert^2$. The pairing with $v$ grows at most linearly, so positive global quadratic growth in that pairing need not hold.

The deterministic [algorithm](../Algorithms/FractionalMonotone.lean) returns a point $\widehat x$ with **true residual** $\lVert F(\widehat x)\rVert\le\varepsilon$ for every realization. It returns zero without querying if $LR\le\varepsilon$. Otherwise put $S=LR/\varepsilon$ and set

$$
T=\frac{64 S}{(1-\alpha)^2},\qquad s=1+\log T,\qquad
p=\frac{1-1/s}{\gamma},\qquad n=\left\lceil(Ts^2)^{1/p}\right\rceil .
$$

It makes exactly $n$ calls, one per step, and returns a queried point minimizing the observed norm. No extra call verifies the output. Since $1/p=\gamma(1+1/\log T)$ and $\log(1+\log T)\le\log T$, this is $O_\alpha((S\log^2(2+S))^\gamma)$. The logarithmic exponent and prefactor depend on precision.

## Why the fractional update works

Let $J$ be the lower shift on $n$ coordinates. Precompute the [time matrices and weights](../Algorithms/FractionalKernel.lean)

$$
A=(I-J)^p,\qquad D=(A^\top A)^{1/2},\qquad
w=D^{-1}\mathbf 1,\qquad Q=DA^{-1}.
$$

The binomial expansion stops at $J^{n-1}$. With $b=(1-\alpha)/s$ and $\eta=b/(2L)$, query and update in this order

$$
x_i=-\frac{1}{w_i}\sum_{j<i} A_{ij}w_j y_j,\qquad
h_i=\frac{r_i}{1-\alpha^2},\qquad y_i=x_i-\eta h_i.
$$

Only earlier replies enter $x_i$. The whole horizon is public. Stacking the rows, write $H_i=w_i h_i$, $Y_i=w_i y_i$, $G_i=w_i F(y_i)$. Then $AY=-\eta H$ and $DY=-\eta QH$. Three facts make this useful.

**Angular margin.** The [binomial symbol](../Proofs/FractionalSymbol.lean) $(1-\zeta)^p$ lies in the sector of half-angle $p\pi/2$ on the unit disk. The same holds for the numerical range of its [finite triangular matrix](../Proofs/FractionalTriangle.lean) by testing on trigonometric polynomials. The [orthogonal factor](../Proofs/FractionalPolar.lean) $Q$ inherits the sector since $A=Q^\top D$ and $D$ is positive definite. Testing on a complex eigenvector of $Q$ gives the angle bound on each eigenvalue. Thus $\langle H,QH\rangle\ge\cos(p\pi/2)\lVert H\rVert^2$. Concavity of cosine gives $\cos(p\pi/2)\ge\alpha+b$. Completing the square in the reply condition gives $\lVert h_i-F(x_i)\rVert\le\alpha\lVert h_i\rVert$. The shift costs at most another $b/2$ by Lipschitz continuity. Therefore $\langle G,QH\rangle\ge (b/2)\lVert H\rVert^2$.

**Monotonicity.** The binomial coefficients give nonpositive off-diagonals for $A^\top A$. Its [positive square root](../Proofs/FractionalModulus.lean) retains this property, and $w$ is strictly positive. Consequently $\mathrm{diag}(w)D\,\mathrm{diag}(w)$ is symmetric with nonpositive off-diagonals and row sums $w_i$. Pairwise monotonicity with edge weights $-w_iD_{ij}w_j$, plus monotonicity against the root with weights $w_i$, gives

$$
0\le \langle G,DY-\mathbf 1 z^\top\rangle
=-\eta\langle G,QH\rangle-\sum_i\langle G_i,z\rangle .
$$

This [multiplier inequality](../Proofs/FractionalMonotonicity.lean) is classical. See [Mancera and Safonov, Lemma 4](https://www.sciencedirect.com/science/article/pii/S0167691104001574) for the incrementally positive case, applied after translating the zero. The design problem is to obtain such a multiplier together with a causal update and the required angle and growth.

**Boundary control.** The [weight estimate](../Proofs/FractionalWeights.lean) gives $\lVert w\rVert\ge n^{p+1/2}/4$ by testing $Dw=\mathbf 1$ on a ramp. With unit weights the analogous boundary ratio would be $\lVert D\mathbf 1\rVert/\sqrt n=\lVert A\mathbf 1\rVert/\sqrt n\ge n^{-1/2}$ from the first row alone. For $p>1/2$ that loses the intended rate.

Combining the first two facts gives $\eta(b/2)\lVert H\rVert^2\le 2R\sqrt n\lVert H\rVert$. The minimum observed rescaled norm is at most $\lVert H\rVert/\lVert w\rVert$. At the selected query the true norm is at most twice this minimum, hence at most $64LR/(b^2 n^p)\le\varepsilon$. The [execution proof](../Proofs/FractionalExecution.lean) connects this argument to the actual oracle transcript. The values $F(y_i)$ enter only the proof.

## What the comparison establishes

- **Exact evaluations.** [Rudomanov et al., Assumptions 2.1–2.3 and Theorem 2.8](https://arxiv.org/pdf/2611.20296v1#page=7) give $O(1+S)$ deterministic calls for the residual when $L_1=0$. At $\alpha=0$ that bound beats the logarithms here. For positive error, even a fixed reply map can fail monotonicity. In the plane take a quarter-turn $K$, $F(x)=K(x-z)$ and $r(x)=F(x)-\alpha(x-z)$. The reply pairing on any difference $v$ is $-\alpha\lVert v\rVert^2$. Repetition and positive constant rescaling leave the problem intact.
- **Relative extragradient.** [Vasin et al., Assumptions 4.1–4.2 and Theorems 4.3–4.4](https://arxiv.org/pdf/2503.06628v4#page=18) use the relative norm condition with positive quasi-strongness $\mu$. For $\kappa=L/\mu$ and $\alpha<1/(\sqrt{2\kappa}+5)$, two calls per iteration give distance $\varepsilon/L$ in $O(\kappa\log(2S)/(1-\alpha^2(\sqrt{2\kappa}+5)^2))$ iterations in the nontrivial regime. That distance suffices for the residual. Their fixed-step obstruction concerns extragradient. Here pairwise monotonicity replaces quasi-strongness, so the classes are incomparable. The residual guarantee alone need not control distance. Adding $\lambda x$ to a noisy reply does not transfer the relative condition to the regularized operator, since at its zero the original error can persist.
- **Other access and precedents.** [Jiang and Yoon, equations (11)–(12) and Theorem 3.3](https://arxiv.org/pdf/2609.30212v2#page=5) use a graph inclusion and a tolerance scaled by an iterate difference. A biased vector gives neither certificate. [Gannot, §2](https://arxiv.org/pdf/1912.13494) studies frequency inequalities for inexact optimization and [Azizian et al., §3](https://proceedings.mlr.press/v108/azizian20a.html) use spectral shapes in games. Here the spectrum controlled by design belongs to a time matrix. No Jacobian model for the true map or the replies is needed.

**An elementary polynomial alternative.** The exponent matters even against a recursive simulation of resolvents. The following comparison is a separate mathematical argument outside the Lean theorem. Define $U_h=F\circ(I+hF)^{-1}$. Monotonicity gives $\langle U_h(x)-U_h(y),x-y\rangle\ge h\lVert U_h(x)-U_h(y)\rVert^2$. The inverse exists by continuity and strong monotonicity of $I+hF$. Choose $\alpha<a<1$, $0<c<1-a^2$, $M=1-a^2-c$, $t=M/4$ and $r_0=(1+t)/(1-t)$.

At scale $h$, input $x$ and predictor $e$, maintain a weighted mean $q$ of rescaled leaf replies with weighted variance $V$ satisfying

$$
\lVert q-U_h(x)\rVert^2+cV\le a^2\lVert q\rVert^2+t\lVert q-e\rVert^2 .
$$

At $h_0=(a-\alpha)/(L(1+a))$ one rescaled reply works, since the error is at most $\alpha\lVert q\rVert+h_0 L\lVert U_{h_0}(x)\rVert$. To reach $r_0h$, set $\Delta=(r_0-1)h$. Use two children at $x-\Delta v_i$ with predictors $v_1=e$ and $v_2=(e+q_1)/2$. Average the results with weights $1/3,2/3$. For $u=U_{r_0h}(x)=U_h(x-\Delta u)$ and $u_i=U_h(x-\Delta v_i)$, the displayed monotonicity inequality and completing the square give

$$
\lVert q_i-u\rVert^2-\lVert q_i-u_i\rVert^2
\le \frac{\Delta}{\Delta+2h}\lVert q_i-v_i\rVert^2=t\lVert q_i-v_i\rVert^2 .
$$

Writing $E$ for this two-point average, the identity $2t E\lVert q_i-v_i\rVert^2=M E\lVert q_i-q\rVert^2+t\lVert q-e\rVert^2$ proves the invariant by variance decomposition. At $x=e=0$, $\lVert U_h(0)\rVert\le R/h$ and $a^2+t<1$, so $\lVert q\rVert^2+V=O_{a,c}(R^2/h^2)$. Selecting the smallest leaf norm therefore suffices in $O_{a,c}(S^{\log 2/\log r_0})$ calls. At $\alpha=1/2$ even the limiting power as $a$ decreases to $\alpha$ and $c$ to zero is about $1.8265$, versus $1.5$ here. This comparison makes no claim of optimality within recursive methods.

**Matching the power.** For fixed $0<\alpha<1$, let $c_0=\sqrt{1-\alpha^2}$ and $m=1+\lfloor(c_0 S/64)^\gamma\rfloor$. For $c_0 S\ge64$ the [earlier theorem](RelativeErrorMonotoneLowerBound.lean) requires at least $m$ calls when

$$
d\ge m(4m+2)\left\lceil\frac{2^{26}m^8}{(\alpha c_0)^2}\right\rceil .
$$

It covers randomized algorithms targeting integrable expected true residual against a **fixed** biased map. On that subclass the deterministic upper algorithm has a constant execution across seeds, so the expectation condition follows directly. Thus in sufficiently large dimensions the power matches up to logarithmic factors. This comparison uses two separate formal results. It gives no fixed-dimensional asymptotic lower bound, game-specific hardness or primal-dual gap guarantee. At $\alpha\ge1$ identically zero replies are allowed, and in positive dimension the two maps $L(x-z)$ and $L(x+z)$ with $\lVert z\rVert=R$ cannot be distinguished for $\varepsilon<LR$.

**Finite costs.** At $\alpha=1/2$ and $S=100$, the proved budget is 51,903,860,807 calls. The lower construction guarantees only two calls, already requiring $d\ge 1{,}832{,}519{,}379{,}640$. An elementary net of the radius ball with mesh $\varepsilon(1-\alpha)/(L(1+\alpha))$ and minimum observed norm needs at most $(1+2S(1+\alpha)/(1-\alpha))^d=601^d$ calls by a volume bound. That upper bound is smaller through dimension three and larger from dimension four. In one dimension bisection needs at most eight calls here because the reply preserves the sign. These are comparisons of sufficient budgets. Dense spectral preprocessing and a direct $O(n^2d)$ history calculation are expensive. Neither practicality, numerical stability, sharp finite constants nor the necessity of the logarithms follows from the result.
