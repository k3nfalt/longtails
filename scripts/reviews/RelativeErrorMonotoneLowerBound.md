# Relative-error monotone roots — where the exponent comes from

For every valid [parameter choice](../../LongTails/Setups/RelativeErrorMonotone.lean), [RelativeErrorMonotoneLowerBound.result](../../LongTails/Theorems/RelativeErrorMonotoneLowerBound.lean) defeats every [randomized adaptive algorithm](../../LongTails/Template.lean) at each budget from zero through the floor below, with an instance chosen independently of its realized seed on which the algorithm cannot guarantee both an integrable true residual norm and $\mathbb E\|F(\hat x)\|\le\varepsilon$.

All parameters are public. The monotone $L$-Lipschitz map on $\mathbb R^d$ has a zero within $R$ of zero. Each unrestricted query returns only a fixed vector function $G(x)$ satisfying $\|G-F\|\le\alpha\|F\|$ pointwise. Necessary calls are at least

$$
n=1+\left\lfloor\left(\frac{\sqrt{1-\alpha^2}LR}{64\varepsilon}\right)^{\pi/(2\arccos\alpha)}\right\rfloor .
$$

Here $L,R,\varepsilon>0$, $0<\alpha<1$, $64\varepsilon\le\sqrt{1-\alpha^2}LR$, and $d\ge n(4n+2)\lceil 2^{26}n^8/[\alpha^2(1-\alpha^2)]\rceil$. The public exponent is fixed by equality.

| Previous result (source and theorem) | Previous complexity → This result | Complexity improvement | Setup / assumptions improved | Adaptivity / output improved | Extra assumptions / tradeoffs |
|---|---|---|---|---|---|
| [Chen et al., preprint v1, Nov 24 2026, Thms 1.3–1.4, 1.7, §6.4](https://arxiv.org/pdf/2611.31955v1), reduced below, $LR/\varepsilon\ge9600$ | $\Omega(\min\{\sqrt d,(\arccos\alpha)^{-2}(LR/(16\varepsilon))^{\pi/(2\arccos\alpha)}\})$ → $\Omega((\sqrt{1-\alpha^2}LR/(64\varepsilon))^{\pi/(2\arccos\alpha)})$ | None: same order at fixed tolerance in valid dimensions | Haar simulation requiring measurable algorithms → arbitrary internal maps | None after conversion | Prior hardness even for affine replies. Lean uses masking and much larger dimensions. |
| [Rudomanov et al., preprint v1, Nov 15 2026, Prop. 4.11, Thm 2.8](https://arxiv.org/pdf/2611.20296v1), exact subclass $G=F$, worst over dimensions | $\Omega(LR/\varepsilon)$ → $\Omega((\sqrt{1-\alpha^2}LR/(64\varepsilon))^{\pi/(2\arccos\alpha)})$ | Exponent $1\to\pi/(2\arccos\alpha)>1$ for fixed $0<\alpha<1$ as $\varepsilon\to0$ | None | None after Markov at $3\varepsilon$ | Requires allowing inexact replies for the separation. Prior skew embedding costs two products per call. |

**Reduction.** Take Chen’s normal complex matrices with radii $[1/\kappa,1]$, $\kappa=LR/(16\varepsilon)\ge600$, and arguments bounded by $\pi/2+\arcsin\alpha$ (gap $2\arccos\alpha$). Normalize the supplied right side $b$ to unit norm and put $u=RA^{-1}b/\kappa$, so $\|u\|\le R$. Clip eigenvalue arguments to $[-\pi/2,\pi/2]$ without changing radii to obtain $H$. Realifying gives monotone $F=L H(x-u)$ and simulable $G=L\sqrt{1-\alpha^2}(Ax-Rb/\kappa)$. Each relative discrepancy squared is at most $1+(1-\alpha^2)-2(1-\alpha^2)=\alpha^2$. No eigenbasis or adjoint is queried.

Thus $\|F(x)\|=16\varepsilon\|A(\kappa x/R)-b\|$. Markov gives residual at most $1/4$ with probability at least $3/4$, so the accuracy logarithm is constant. Section 6.4 uses $O(t)$ nodes of total multiplicity $O(t^2)$ for $t$ products, giving the dimension cap after realification and zero padding.

**Proof distinction.** Lean’s [finite moments](../../LongTails/Proofs/RelativeMonotoneMoments.lean) separate the root from the Krylov space, then a positive shift funds [masking](../../LongTails/Proofs/RelativeMonotoneOracle.lean) even for unbounded probes. [Data.aggregate and hard](../../LongTails/Proofs/RelativeMonotoneExecution.lean) average over finitely many embeddings per seed (mean at least $3\varepsilon/2$), avoiding joint measurability.

The [note](../../LongTails/Theorems/RelativeErrorMonotoneLowerBound.md) matches Lean but misses Chen. [Azizian et al., AISTATS 2020, Eqs. 1–2](https://proceedings.mlr.press/v108/azizian20a/azizian20a.pdf) supply polynomial ancestry. [Vasin–Gasnikov, v1, Nov 2026, Thm 4.1](https://arxiv.org/pdf/2611.38643v1) restrict spans and convex gradients, while [Vasin et al., v3, Dec 2025, Thm 16](https://arxiv.org/pdf/2503.06628v3) require positive quasi-strong growth and small error. Regularization can leave nonzero oracle error at the shifted root.

Search on 2026-12-12 UTC covered Git, arXiv, ICML, ICLR, NeurIPS and AISTATS, including follow-ups and corrections. I found no correction or matching general upper bound. Git dates introduction to Dec 12 (7dcfedd7).

## Conclusion

**The unbounded exponent already follows from Chen et al.’s linear-system lower bound.** For ordinary measurable algorithms, their November preprint gives the same obstruction with one product per reply. At $\alpha=1/2$, for example, both require order $(LR/\varepsilon)^{3/2}$ calls in sufficiently large dimensions.

The separation from exact access is real. [OracleTemplate.WarmAnchoredMonotone.result](../../LongTails/Theorems/RadiusGeneralizedMonotone.lean) (Oct 29, $L_0=L,L_1=0,x_0=0$) uses $O(1+LR/\varepsilon)$ exact calls. For fixed positive error the new exponent exceeds one, but at the admissible accuracy boundary Lean certifies only a two-call lower bound.

Even varying tolerance, both terms in Chen’s reduced minimum dominate the Lean scale up to constants in the comparison range. Below $LR/\varepsilon=9600$ validity bounds the exponent and budget by universal constants. Neither proves tightness for arbitrary replies, where searching a ball net of mesh $\varepsilon(1-\alpha)/(L(1+\alpha))$ by minimum observed norm can cost $(1+2LR(1+\alpha)/(\varepsilon(1-\alpha)))^d$ calls.

The distinct contribution is a finite hard family covering even nonmeasurable internal strategies, with no established stronger complexity rate.

**Verdict: ALREADY KNOWN OR STANDARD COROLLARY**

**Confidence: high**
