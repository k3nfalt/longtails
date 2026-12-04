import LongTails.Proofs.SeparableLogisticIsotonic.CentralResult
import LongTails.Proofs.SeparableLogisticIsotonic.PriceRatio

namespace LongTails.Proofs.SeparableLogisticIsotonic.PairedPrices
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticContactStep

lemma hard {p:Params} (ep:0<p.ε) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ)
    {η:ℝ} (step:0<η) {T:ℕ} :
    let z:=Real.log (p.n:ℝ)
    let C:=(p.R/p.γ)^2
    let H:=fun v:ℝ=>scale (p.n:ℝ) v p.ε
    let y:=max (z^2) (C/2)
    let w:=RadixReserve.width z C
    let d:=VariableReserve.rounds z C
    let u:=C-100*z/w
    let S:=max (C/(H C*2^(3*d))) (if C≤z^2 ∧ 2147483648*z≤u then u/H u else 0)
    band z C p.ε → T≤⌊S/(2^143*p.ε*y^5*z)⌋₊ →
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  intro z C H y w d u S reg t
  obtain ⟨large,floor,price,left,right⟩:=reg
  have zp:0<z:=by linarith only [large]
  have cp:0<C:=by linarith only [floor,large]
  have wp:0<w:=zero_lt_one.trans_le (RadixReserve.positive z C)
  let X:=C/(H C*2^(3*d))
  let Y:=if C≤z^2 ∧ 2147483648*z≤u then u/H u else 0
  have hx:0≤X:=by
    have hp:0<H C:=mul_pos (pow_pos (by norm_num) _) (by exact_mod_cast p.n.pos)
    exact div_nonneg cp.le (mul_nonneg hp.le (by positivity))
  by_cases wins:Y≤X
  · have calcX:X/(2^143*p.ε*y^5*z)=C/(H C*p.ε*(2^(3*d+143)*CentralFactor.boost z y)):=by
      dsimp only [X,CentralFactor.boost];rw [pow_add];ring
    change T≤⌊max X Y/_⌋₊ at t
    rw [max_eq_left wins,calcX] at t
    exact CentralResult.hard ep he rp yp step ⟨large,floor,price,left,right⟩ price le_rfl
      (VariableReserve.budget large floor) t
  have fit:C≤z^2 ∧ 2147483648*z≤u:=by
    by_contra bad
    have zero:Y=0:=ite_eq_right bad
    exact wins (zero ▸ hx)
  have uy:u≤C:=sub_le_self _ (div_nonneg (by positivity) wp.le)
  have receipt:=RadixReserve.cost large floor fit.1
  have paid:2*LogisticRenewal.Motif.cheapestRadix (C+5) (CentralDesign.levels z)+40≤100*z/w:=
    (le_div_iff₀ wp).mpr receipt
  have margin:u+(2*LogisticRenewal.Motif.cheapestRadix (C+5) (CentralDesign.levels z)+40)≤C:=by dsimp only [u];linarith only [paid]
  have cons:=VariableReserve.direct large fit.2 margin
  have eq:Y=u/H u:=ite_eq_left fit
  have calcY:(u/H u)/(2^143*p.ε*y^5*z)=u/(H u*p.ε*(2^(3*0+143:ℕ)*CentralFactor.boost z y)):=by
    dsimp only [CentralFactor.boost];norm_num1;ring
  change T≤⌊max X Y/_⌋₊ at t
  rw [max_eq_right (le_of_not_ge wins),eq,calcY] at t
  exact CentralResult.hard ep he rp yp step ⟨large,fit.2,uy.trans price,left,right⟩ price uy cons t

end LongTails.Proofs.SeparableLogisticIsotonic.PairedPrices
