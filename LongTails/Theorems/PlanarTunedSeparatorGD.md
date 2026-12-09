# First strict separation by logistic GD in two dimensions

Let $z_i=y_i x_i\in\mathbb R^2$ be the signed training rows, $R=\max_i\|z_i\|$, and $\gamma=\max_{\|u\|=1}\min_i\langle u,z_i\rangle$. Write $r=R/\gamma$ and $c=r^2$. For every $n\ge128$ and $r\ge8$, full-batch gradient descent on the mean logistic loss, started at zero with the single step size $\eta=n/\gamma^2$, produces a strict separator within

$$
\left\lfloor128\bigl(nr+r^2\log n\bigr)\right\rfloor
$$

oracle calls. The data can have arbitrary row lengths and multiplicities at these exact radius and margin values. One call at the current iterate returns the exact full gradient and a bit indicating whether all signed scores are positive. A true bit freezes the iterate. The algorithm returns its current iterate, including the update from the last budgeted call. Computing one gradient directly from the data uses all $n$ rows. [Setup](../Setups/PlanarTunedSeparatorGD.lean) · [Algorithm and step size](../Algorithms/PlanarTunedSeparatorGD.lean) · [Lean theorem](PlanarTunedSeparatorGD.lean)

The [companion lower bound](PlanarTunedSeparatorGDLowerBound.md) gives $\Omega(n\sqrt c+c)$ against **every** positive constant step chosen from the public parameters. Thus the optimized worst-case complexity is determined to a factor at most $O(\log n)$ for independently large $n,c$, and to constants when $\sqrt c\log n\le n$. The gap can still grow when $n\lesssim\sqrt c$. The displayed step is sufficient for the upper guarantee. The proof does not establish a unique or smallest optimal step. In $d\ge3$ the corresponding optimal worst-case cost is $\Theta(nc)$. At $n=c$ this gives $\Theta(c^2)$ compared with $\Theta(c^{3/2})$ here. [Higher-dimensional result, PR 304](https://github.com/k3nfalt/longtails/pull/304)

## Where the logarithm changes

Prior planar bounds give $O(n\sqrt c+c\log c)$ after a sufficiently large step is chosen. Combining that guarantee with the dimension-independent $O(nc)$ yields $O(\min\{nc,n\sqrt c+c\log c\})$. For example, along $c=\exp(n^2)$ the earlier combined estimate is $O(nc)$, and the present bound is $O(c\log n)$. The improvement concerns the time to **first strict separation**. The analysis makes no assertion about eventual loss stability or the time to a prescribed logistic loss. [Crawshaw–Liu, COLT 2026, §2](https://proceedings.mlr.press/v336/crawshaw26a.html) · [PR 303, planar upper bound](https://github.com/k3nfalt/longtails/pull/303)

The proof reuses the planar decomposition from PR 303. Let $m_t$ be the projection of the iterate on a unit direction achieving margin at least $g=\gamma/2$. During the middle phase its existing two estimates hold at the **same** step. A misclassified row gives $m_{t+1}-m_t\ge a=\eta g/(2n)$. The curvature condition defining this phase gives $m_{t+1}-m_t\ge 2\kappa m_t$ for $\kappa=g^2/(8R^2)$. Averaging the two estimates and setting $D=a/(2\kappa)$ gives

$$m_{t+1}+D\ \ge\ (1+\kappa)(m_t+D).$$

At the entry to this phase, $g m_{\rm start}\ge4\log(2en)$. The projection cap gives $g m_{\rm end}\le4\log(2en)+\eta R^2$. Since $nD=2\eta R^2/g$, the ratio of the final to initial **shifted** projection is at most $1+n$. The phase therefore lasts $O(c\log n)$ steps. The earlier unshifted argument bounds that ratio by $O(c)$. The initial level-crossing and the final one-sided planar phases use the existing estimates. Substitution of $\eta R^2=nc$ absorbs their residual logarithms in $O(n\sqrt c)$. [Projection and phase proofs](../Proofs/PlanarSeparatorGeometry.lean) · [Tuning and execution](../Proofs/PlanarSeparatorBudget.lean)

Crawshaw–Liu analyze the same two-dimensional logistic dynamics at large steps. Their Theorem 2.1 bounds entry to a stable loss regime, and their §2 growth and oscillation lemmas also support the shifted-projection estimate for the first-separation question. The contribution here is the explicit refinement and its comparison with a lower bound covering all tunings. PR 303 separately gives a guarantee for every fixed step size. Risk-adaptive methods, such as Zhang–Wu–Bartlett’s, change the step during execution and allow averaged outputs. Their loss guarantees answer a different optimization question. [Crawshaw–Liu, camera-ready v2, §§2–3](https://arxiv.org/abs/2602.12471v2) · [Zhang–Wu–Bartlett, ICML 2025](https://proceedings.mlr.press/v267/zhang25cf.html)
