# Accelerated optimization with supplied norms and a learned geometry

[Theorem and budget](ExploratoryAcceleration.lean) · [Setup](../Setups/AdaptiveNormMixture.lean) · [Algorithm](../Algorithms/ExploratoryAcceleration.lean)

Suppose a list of norms describes some of the structure of a smooth convex problem. Can we use a good listed norm for the part of the solution it describes well, and learn a new geometry for the rest? The theorem gives a single gradient trajectory with this guarantee. Even when exploration is unhelpful it keeps the best listed accelerated scale up to logarithmic costs. It needs **no distance bounds for the listed norms**.

## What the algorithm knows

Take [Martínez-Rubio and Orabona, *The Radiant Dissent of Gradient Descent Methods*, v1, Assumption 2.1](https://arxiv.org/pdf/2612.12891v1). Translate the start to zero. A differentiable convex $f$ on $\mathbb R^d$ attains its minimum at $U$. For each of $k\ge1$ given norms $N_i$, some unknown $L_i>0$ satisfies

$$
0\le 2D_x(v)\le L_i N_i(v)^2,\qquad
D_x(v)=f(x+v)-f(x)-\nabla f(x)^\top v
$$

for all $x,v$. The two inequalities in Lean characterize convexity and the gradient since the remainder is quadratic. Compact unit balls are automatic in finite dimension. As in the accelerated setting in Appendix E, each norm comes with a continuous 1-strongly convex regularizer on its unit ball. We use $0=\psi_i(0)\le\psi_i\le c_i$ there. Averaging a regularizer at $v$ and $-v$ and subtracting its value at zero achieves this without increasing its range.

The other inputs are target error $\varepsilon>0$ and an arbitrary exploration scale $R>0$. Every $R$ works for the full list guarantee. Each query returns only the exact gradient. The method has no function values, optimal value, smoothness bounds, comparison radii, preferred norm or decomposition. Computing dual norms and solving the regularized unit-ball problems exactly are local operations in this oracle model. Their arithmetic cost can be substantial. In addition to the work for $k$ geometries, the method can maintain a dense inverse with $O(d^2)$ storage and arithmetic per trial by rank-one updates.

## Oracle guarantee

For the analysis choose **any** decomposition $U=u+\sum_i z_i$ and $r_i\ge N_i(z_i)$. For $u=0$ take $\rho=B=J=0$ without further conditions. For $u\ne0$ require $\|u\|_2\le R$ and use any nonnegative $\rho,B,J$ and $P\succeq0$ satisfying

$$
2D_x(v)\le \rho v^\top(I+P)v,\qquad
\log\det(I+P)\le J,\qquad
2D_x(su)\le B s^2
$$

for all $x,v,s$. This optional comparison applies the [AdaptiveGeometry benchmark](https://github.com/k3nfalt/longtails/pull/327) to the residual displacement $u$. It imposes no new restriction on the objective class. Indeed a Euclidean smoothness constant $L_2$ exists by norm equivalence, so one can always use $\rho=L_2,P=0,J=0,B=L_2\|u\|_2^2$. A sharper quadratic upper model with eigenvalues $h_j$ allows $J=\sum_{h_j>\rho}\log(h_j/\rho)$ by taking eigenvalues $(h_j/\rho-1)_+$ for $P$ at any $\rho>0$. Only the proof chooses this tradeoff.

Write $a_i=N_i^*(\nabla f(0))$, measured by the first query, and

$$
\lambda_i=1+\log k+c_i,\qquad
S=\sum_i\sqrt{\lambda_i L_i}\,r_i,\qquad
D=S+\sqrt{\rho R^2+(1+J)B}+J\sqrt{\varepsilon}.
$$

The output of the last completed epoch (initially zero) satisfies $f(\mathrm{output})-f(U)\le\varepsilon$ at the following number of gradient calls, counting all rejected trials and restarts.

$$
1+2\left\lceil
\frac{1024D}{\sqrt{\varepsilon}}+
2\sum_i\log\left(1+\frac{12D\sqrt{L_i}}{a_i}\right)
\right\rceil .
$$

When the first gradient vanishes the output stays zero and Lean's division by zero convention makes the log terms vanish. Otherwise every $a_i>0$. The guarantee is deterministic, hence almost sure under the template. This is a sufficient external budget. The algorithm keeps running without recognizing success. All comparison choices refer to the same run with $R,\varepsilon$ fixed.

* Taking $z_i=U$ for just one index gives a leading cost $\min_i\sqrt{(1+\log k+c_i)L_i N_i(U)^2/\varepsilon}$, plus the displayed additive corrections evaluated at that choice. For fixed data these corrections are independent of accuracy. There is no dimension penalty from exploration. If the Euclidean norm with quadratic regularizer is listed, this includes Euclidean acceleration up to the list costs.
* Optimizing the listed split gives the norm whose unit ball is the convex hull of the unit balls scaled by $1/\sqrt{\lambda_i L_i}$. Indeed the summands in a decomposition of cost at most one give its convex weights, and conversely. Even these relative scales are unknown.
* **Unlisted norms** enter through $B$. For every norm $N$ with smoothness constant $L_N$, take $B=L_N N(u)^2$ by [substitution](../Proofs/ExploratorySecant.lean). No regularizer or evaluation of $N$ is needed. Conversely, for $u\ne0$ write $v=tu+w$ with $w\perp u$. Convexity of $D_x$ gives $2D_x(v)\le (B+\delta)t^2/\theta+L_2\|w\|_2^2/(1-\theta)$ for any $0<\theta<1,\delta>0$ by splitting the two directions. This is a squared ellipsoidal norm. Sending $\theta$ to one and $\delta$ to zero identifies the least $B$ with the infimum of $L_N N(u)^2$ over all norms. Exploration can cost a factor of order $\sqrt{1+J}$ on this part, an additive $J$ and a bulk term involving $\rho R^2$. The bound does not promise cheap recovery of an arbitrary hidden norm. Even a purely unlisted comparison pays the list corrections.

## How the algorithm pays for exploration

Initialize $m_i=a_i$ and keep these numbers across epochs $T=1,2,4,\ldots$. In each epoch set $W=\varepsilon T^2/2048$, $\sigma=W/R^2$, $F=\sigma I$, and start $G,y$ and the acceptance and matrix-update counters $t,b$ at zero. Define

$$
\begin{aligned}
\tau&=W/(1+\log k),\quad d_i=W/(\sqrt{\lambda_i}m_i),\quad w_i=W/\lambda_i,\\
V_i(G)&=\max_{N_i(v)\le1}\{d_iG^\top v-w_i\psi_i(v)\},\\
\Phi(G)&=\tau\log\sum_i\exp(V_i(G)/\tau)
+\mathbf 1_{b<T}\,G^\top F^{-1}G/2 .
\end{aligned}
$$

The center $Z(G)$ is the softmax average of the scaled maximizers $d_i v_i$ plus $F^{-1}G$ while $b<T$. Set $A=t(t+1)/256$, $a=(t+1)/128$, $A'=A+a$. Query gradients $g,h$ in order at

$$
x=(Ay+aZ(G))/A',\qquad y'=(Ay+aZ(H))/A',\qquad H=G-ag .
$$

Let $s=g-h$, $q=s^\top(x-y')$ and $q_F=s^\top F^{-1}s$.

1. If $W N_i^*(s)^2>m_i^2q$ for any index, double one offending $m_i$ and retry.
2. Otherwise if $b<T$ and $q_F>4q$, replace $F$ by $F+ss^\top/q_F$, increase $b$ and retry. At $b=T$ drop the matrix term for the rest of this epoch.
3. Otherwise accept $G\gets H,y\gets y'$ and increment $t$. After $T$ acceptances publish $y$ and restart with doubled $T$.

**One accelerated inequality for both kinds of motion.** Within an epoch the energy $A(f(y)-f(U))+\Phi(G)-G^\top U$ starts below $W$ and never increases. Each rejection decreases the potential pointwise or leaves it unchanged. For an acceptance define $\mathcal D=\Phi(G)-\Phi(H)-(G-H)^\top Z(H)$. The [entropy argument](../Proofs/ExploratoryEntropy.lean) and [quadratic calculation](../Proofs/ExploratoryEnergy.lean) give

$$
2a\,s^\top(Z(G)-Z(H))\le\mathcal D+16a^2q.
$$

Indeed $d_i^2 N_i^*(s)^2\le w_i q\le\tau q$. The first bound absorbs movement within each ball by strong convexity. The second absorbs the changes of softmax weights using $(\sqrt p-\sqrt{p'})^2\le p-p'+p'\log(p'/p)$. Their combined remainder is at most $8a^2q$. Completing the square for the enabled quadratic gives another $2a^2 q_F\le8a^2 q$. Since $q\ge0$, $a\,s^\top(Z(G)-Z(H))=A'q$ and $16a^2\le A'$, we get $A'q\le\mathcal D$. The supporting planes at both queries now prove the energy inequality. The cap on $b$ is safe for every listed comparator even if the matrix never becomes a good upper model.

**Why no listed radius is needed.** The [secant inequalities](../Proofs/ExploratorySecant.lean) give $N_i^*(s)^2\le L_iq$ and $(s^\top u)^2\le Bq$. Thus $m_i\le a_i+2\sqrt{WL_i}$ even after a doubling. Applying the same inequalities between zero and $U$ gives $a_i^2\le L_i H_0$ and $(\nabla f(0)^\top u)^2\le B H_0$ for $H_0=-\nabla f(0)^\top U$. Splitting $U$ shows $\sqrt{H_0}\le D$. Consequently when $T\ge128D/\sqrt{\varepsilon}$ we have $W\ge8D^2$ and

$$
\sum_i N_i(z_i)/d_i\le S(D+2\sqrt W)/W\le1 .
$$

The listed part of $\Phi$ therefore covers $G^\top\sum_i z_i$ up to $W$ by the unit-ball maximizations. A small $m_i$ makes the current ball larger. Shrinking that ball after a failure is harmless to the energy, and the inequality above protects the comparator at the end.

**Why the matrix pays only for the residual.** For nonzero $u$ in the same large epochs, $\sigma\ge\rho$. The moving upper model $F+\sigma P$ gives $s^\top(F+\sigma P)^{-1}s\le q$. Each rank-one update doubles $\det F$ and increases $\det(F+\sigma P)$ by a factor at most $5/4$. Thus $\log\det(F+\sigma P)-\log\det F$ drops by at least $1/4$ and stays nonnegative. The [matrix invariant](../Proofs/ExploratoryMetric.lean) yields $b\le4J<T$ and $u^\top Fu\le W+bB/4$. Hence the quadratic term covers $G^\top u$ up to another $W$. For $u=0$ nonnegativity alone suffices. At completion the gap is [at most](../Proofs/ExploratoryAccuracy.lean) $3W/A_T\le\varepsilon$.

**Total work.** After $n$ two-query trials, $n+2\le2T+t+b+2\sum_i\log(m_i/a_i)$ by [counting](../Proofs/ExploratoryCount.lean) every acceptance, matrix update and doubling. While $T<256D/\sqrt\varepsilon$ we have $2\sqrt W\le12D$, so these logs are bounded by the displayed corrections. The budget forces the previous epoch to have been large enough, with the initial output covered separately when the threshold is already met. The [induction](../Proofs/ExploratoryProgress.lean) and [execution proof](../Proofs/ExploratoryExecution.lean) account for every gradient in the actual state machine.

## Comparison with Radiant Dissent and standard reductions

[Theorem 5.1, Algorithm 3 and Appendix E, equations (25)–(33)](https://arxiv.org/pdf/2612.12891v1) give a weighted-average gap of order

$$
\frac{C_{\max}^2}{T^2}\min_i
\left(L_iN_i(U)^2+k\delta+C_i^2D_0^2/L_i\right)
$$

up to logarithms, with $C_i=3+c_i$ using the original normalized widths. Their method knows upper radii $R_i^U\ge N_i(U)$, uses positive tunings $\delta,D_0$ and needs at most $1+T+\sum_i\lceil\log_2(M_i/D_0)\rceil$ gradients with $M_i$ from (33). Their Proposition 3.1 is unaccelerated, uses values as well, and compares sublevel diameters.

Even ignoring their initialization terms, for every listed $i$ our leading gradient scale relative to $C_{\max}\sqrt{L_i/\varepsilon}\,N_i(U)$ has ratio $\sqrt{1+\log k+c_i}/C_{\max}$ before universal constants. This is at most order $\sqrt{1+\log k}$, and can be much smaller for a costly regularizer or an expensive unused geometry. For example the usual strongly convex prox for $\ell_1$ with width of order $\log d$ gives a square-root logarithm in place of a logarithm at fixed $k$. Our additive sum may cost more than their actual rollbacks. For $f(0)-f(U)>\varepsilon$, the tangent gives $a_i R_i^U>\varepsilon$, so each log is at most $\log(1+12D\sqrt{L_i}R_i^U/\varepsilon)$. This is a comparison with their $\widetilde O(T+k)$ complexity up to logs. In the already accurate case even the initial output suffices, though the displayed sufficient budget can be loose for tiny gradients. In fact applying the same energy argument with comparator zero, using that $\Phi(0)=\tau\log k$ is unchanged within the epoch and minimizes $\Phi$, gives $f(y)\le f(0)$ after each acceptance. We tune to the accuracy, use two gradients per trial and have large universal constants. No pointwise dominance in finite query counts is claimed.

The main gain is simultaneous adaptation to unknown scales and a **split with an unknown rotation**, without charging for learning that rotation on the listed displacement. Several pieces have simpler precedents.

* With known $L_i$ one can aggregate the dual norms $N_i^*/\sqrt{L_i}$ by a maximum. For example [Juditsky and Nemirovski, Theorem 2.1 and Proposition 2.1](https://arxiv.org/pdf/2210.16664v2) treat aggregation and factor norms for regular spaces. Directly, with known scales one can use the above log-sum-exp potential with $m_i=\sqrt{WL_i}$ and omit the matrix. This removes all list rejections. Guessing each scale from $m$ dyadic possibilities and running every combination costs $m^k$ trajectories before any selection. Running separate norm-specific methods costs $k$ trajectories and even ideal selection only compares their individual bounds.
* A listed decomposition alone is a weak novelty test. In [Appendices D and E, (21), (22), (25)](https://arxiv.org/pdf/2612.12891v1) one can try summing learner regrets against separate comparators. For residual sums $S_i'$, terms proportional to $N_i(z_i)\sqrt{S_i'}$ sum to at most $\max_j\sqrt{S_j'/L_j}\sum_i\sqrt{L_i}N_i(z_i)$. This suggests a route to a listed mixture, given adequate comparator radii and controlling the learner overheads. The common step in (25) still uses the worst width, and this calculation has no learner for the unlisted residual.
* [AdaptiveGeometry](https://github.com/k3nfalt/longtails/pull/327) already learns an ellipsoid. Its cost is of order $1+J+\sqrt{(\rho R^2+JB)/\varepsilon}$ with $R,B$ covering **all** of $U$. For $J<1$ one can choose $B\le e\rho R^2$ from the model, so the extra $B$ inside our square root has at most constant effect with good witnesses. A portfolio, even granting free selection, gives the better of two whole-vector bounds. Applying a second solver to the residual would require knowing the first displacement or controlling errors of a nested optimization. The shared secant and the capped quadratic potential let both components change together on the same queries.

## A nonlinear separation from taking the better individual guarantee

Consider robust regression with a known block of features and an unknown group of heavily weighted observations. Let $r$ grow, take even $d\ge r^4$, $\kappa=r^8$ and $\varepsilon=r^{-4}$. For a subspace $E$ of dimension $d/2$ supply one norm

$$
N(v)^2=\|\Pi_E v\|_2^2+\kappa\|\Pi_{E^\perp}v\|_2^2,\qquad \psi=N^2/2 .
$$

Take a unit $e\in E$ and a unit $w$ in an $(r+1)$-dimensional $W_0\subset E^\perp$. Put $V=W_0\cap w^\perp$, with orthonormal basis $v_1,\ldots,v_r$, and $U=e+w/\sqrt r$. With $h$ equal to $t^2/2$ for $|t|\le1$ and $|t|-1/2$ otherwise, set

$$
f(x)=\sum_j h(a_j^\top(x-U))+(\kappa-1)\sum_{\ell=1}^r h(v_\ell^\top(x-U)),
\qquad I/4\preceq\sum_j a_ja_j^\top\preceq I.
$$

The first group can include a dense orthonormal basis scaled by $1/2$ plus dense nonorthogonal rows sharing the remaining Gram budget. The coordinates interact and the curvature can change discontinuously as observations saturate. There is no global strong convexity. At $U$ the Hessian is the Gram sum plus $(\kappa-1)\Pi_V$. Globally, 1-smoothness of $h$ gives the quadratic upper model $I+(\kappa-1)\Pi_V$.

* The listed smoothness constant can be one and must be at least $(\kappa-3/4)/\kappa$ by testing a unit vector of $V$. Since $N(U)^2=1+\kappa/r$, even the ideal listed accelerated scale is $\Theta(r^{11/2})$.
* Use $z_1=e$ and $u=w/\sqrt r$ with $R=\rho=1$, $B=1/r$, $P=(\kappa-1)\Pi_V$ and $J=r\log\kappa$. Then $S=O(1)$ and the **total** new bound is $O(r^2\sqrt{\log r})$. The correction is logarithmic because the basis rows give a constant initial gap and hence $a_1 N(U)$ is bounded below by a positive constant.
* For the whole-vector AdaptiveGeometry bound the directional cost is at least $1/4$ by curvature at $U$. A bulk scale at least $r^2$ costs at least order $r^3$ queries. For a smaller bulk scale the $r$ exceptional eigenvalues require $J=\Omega(r\log r)$. Even the better choice thus has benchmark at least order $r^{5/2}\sqrt{\log r}$.

This separation survives enlarging the baseline with up to $\exp(cr)$ fixed norms and positive definite changes of coordinates for a sufficiently small absolute $c>0$, before choosing $w$. Here are details to distinguish the gain from guessing a good rescaling.

For every such norm $M$ maximize $\|\Pi_{W_0}v\|_2$ on its unit ball, obtaining radius $b_M>0$ and projected unit direction $z_M$. Choose $w$ uniformly on the unit sphere of $W_0$. Except with exponentially small probability $|z_M^\top w|\le\sqrt{3}/2$. Testing the maximizer at $U$ gives $L_M\ge(\kappa-1)b_M^2/4$. Since $|w^\top v|\le b_M M(v)$ for every $v$, even splitting $U$ among these fixed norms costs $\sum_M\sqrt{L_M}M(z'_M)\ge\sqrt{(\kappa-1)/r}/2$ when $\sum_M z'_M=U$.

For a coordinate change with squared Euclidean norm $x^\top Qx$ let $Q_W$ be its restriction to $W_0$ and $m$ a median eigenvalue there. Completing the square gives

$$
U^\top Q U\ge (w+a)^\top Q_W(w+a)/r,\qquad
a=\sqrt r\,Q_W^{-1}\Pi_{W_0}Qe .
$$

With exponentially high probability $w$ has squared projection at least $1/8$ on the upper half eigenspace intersected with $a^\perp$. Both probability claims follow by normalizing a standard Gaussian in $W_0$. For a fixed subspace of dimension $l\ge(r+1)/2-1$ its squared projected Gaussian length is $\chi_l^2$. It exceeds $2l/3$ and the total squared length is below $4(r+1)/3$ except with probability $e^{-\Omega(r)}$ by the chi-square tail bounds. Apply this also to $z_M^\perp$ and take a union bound. Thus one $w$ works simultaneously, with $U^\top Q U\ge m/(8r)$ for every change.

If $\rho' U^\top Q U<r^2$ then $\rho'm<8r^3$. On the lower half eigenspace intersected with $V$ the Hessian relative to $Q$ has Rayleigh quotients at least $(\kappa-3/4)/m$. By the min-max principle this forces $\Omega(r)$ eigenvalues of the transformed upper model at least this large, whence $J'=\Omega(r\log r)$. Directional curvature along the whole displacement is unchanged. The same comparison therefore applies to the best of these preconditioned bounds.

### Can we solve on the cheap subspace first?

On the regression example this can indeed work. Grant knowledge of the scale $r$. Euclidean acceleration restricted to $E$ from zero needs $O(\sqrt r)$ gradients to get $f(x_E)\le f(e)+1/r\le3/(2r)$ by comparison with $e$ and 1-smoothness there. For large $r$ all base residuals must then be in the quadratic region of $h$. The Gram lower bound implies $\|x_E-U\|_2^2\le12/r$. Since $x_E-U\perp V$, running AdaptiveGeometry from this point with the smaller radius and directional cost gives the same order as our mixed bound.

Here is why this reduction does not give the general theorem. Keep the same subspaces, norm, weights $\kappa-1$ and minimizer, but use a squared-distance penalty. Let $C_e$ be the convex hull of the closed Euclidean unit ball in $E$ and $U$. Set

$$
f_e(x)=\tfrac14\operatorname{dist}(x,C_e)^2
+\tfrac1{16}h((w+v_1)^\top(x-U))
+(\kappa-1)\sum_{\ell=1}^r h(v_\ell^\top(x-U)).
$$

On $C_e$ a point $(1-t)y+tU$ with $y$ in the ball has middle residual $(t-1)/\sqrt r$, so $U$ is the unique minimizer. The gradient of half squared distance is identity minus projection, which is 1-Lipschitz by firm nonexpansiveness. The middle term has smoothness at most $1/8$. Thus the same upper model works, and the mixed cost is again $O(r^2\sqrt{\log r})$ since $f_e(0)=1/(32r)$. All global quadratic upper models must dominate $(\kappa-1)\Pi_V$ by small displacements from $U$. Also, any global directional cost on a vector $v$ is at least $\|v\|_2^2/2$ by taking arbitrarily long displacements from $U$ and using boundedness of $C_e$.

Every point in $E$ projects onto $C_e$ exactly as onto the unit ball in $E$, since the projection of $C_e$ onto $E$ is that ball. Hence even values and full gradients throughout $E$ coincide for $e$ and $-e$. Any deterministic preprocessing restricted to those queries produces the same new start $x$ on the two instances, even allowing $x$ outside $E$. For one sign $\|x-U\|_2\ge1$. The whole-vector AdaptiveGeometry guarantee from $x$ in the original coordinates therefore still costs at least order $r^{5/2}\sqrt{\log r}$ by the same bulk versus exceptional eigenvalue calculation. This tests restricted preprocessing only. Adaptive queries outside $E$ can distinguish the instances.

These examples separate sufficient bounds. Actual trajectories may be faster. The infimum interpretation, examples and reductions are mathematical consequences and comparisons outside the formal theorem. A list supplied after seeing the solution could include a much better geometry. An oracle that reveals the upper model would also change the problem.

## Other baselines and limits

* [AcceleGrad#, Theorem 2.3 and Appendix A](https://infoscience.epfl.ch/bitstreams/2f74f28c-e562-4617-962e-a60a0547a56f/download) uses a compact set of Euclidean radius bound $D_0'$ around the minimizer. Its numerator includes $\chi^2 L (D_0')^2$ for $N(v)\le\chi\|v\|_2$. Here $\chi^2 L$ is already a Euclidean smoothness constant. [Deng, Lan and Lin, Algorithm 1 and Theorem 2.1](https://arxiv.org/pdf/2412.06319v3) use the optimal value for their accelerated minorant construction. Their level-set algorithms in Section 3 for unknown optimum value use function evaluations.
* [Liu et al., Theorems 10 and 12](https://arxiv.org/pdf/2312.03218v1) give a finer spectral tradeoff for quadratics. Their nonlinear result needs a Lipschitz Hessian and a sublevel diameter. [Kovalev, ICLR 2026, Assumption 4 and Theorem 2](https://proceedings.iclr.cc/paper_files/paper/2026/file/928170bcb050fe64a63fe781b82265aa-Paper-Conference.pdf) impose commutation for acceleration. Neither property holds for general coupled Huber regressions here.
* [Kovalev, accelerated Leon, Assumptions 1 and 3, (4) and Theorem 5](https://arxiv.org/pdf/2604.02505v1) allows noncommuting structures. Even dropping noise and initialization, its scale is $(L R'^{1+\nu}/\varepsilon)^{2/(1+3\nu)}$ for a constraint radius $R'$ and Hölder smoothness in a trace-one metric. Take $d=r^4$ with even $r$ in the regression example. After any of the fixed changes $x\mapsto Q^{1/2}x$ above, (4) gives $\|x'\|_2/\sqrt d\le\rho_{\rm Leon}(x')\le\|x'\|_2$ because the projected outer product is positive semidefinite and preserves trace. Thus a ball covering the minimizer requires $R'\ge\sqrt{m/(8rd)}$. Take a Euclidean unit vector $v$ in $V$ intersected with the lower half eigenspace and $t=1/\sqrt{8rd}$. The transformed displacement $tQ^{1/2}v$ has Euclidean length at most $R'$, hence is feasible from zero and has trace-one metric norm at most $R'$. The gradient difference along this step paired with the step is at least $(\kappa-1)t^2$ since all steep Huber terms start at zero and remain quadratic. Hölder smoothness therefore forces $L R'^{1+\nu}\ge(\kappa-1)t^2=\Omega(r^3)$ even allowing any $0\le\nu\le1$. The resulting scale is at least order $r^{7/2}$.
* [Bubeck, Theorems 2.1 and 3.19](https://arxiv.org/pdf/1405.4980) give cutting-plane and Euclidean acceleration benchmarks. On a ball of radius two containing the example's minimizer the range is $O(\kappa)$, giving order $d\log(2+\kappa/\varepsilon)$ center-of-gravity queries even granting values for selection. Euclidean acceleration has scale $\sqrt{\kappa/\varepsilon}$. Quadratic regularization of order $\varepsilon$ still leaves condition number of order $\kappa/\varepsilon$. Cutting planes can be preferable in low dimension or at sufficiently high precision.

The comparison reflects primary results checked through December 15, 2026. Radiant Dissent is a recent preprint. The necessity of the correction sum and the optimal cost of learning a residual geometry remain open in this comparison.
