import LongTails.Proofs.SeparableLogisticIsotonic.CentralResult
import LongTails.Proofs.SeparableLogisticIsotonic.PriceRatio
import LongTails.Proofs.SeparableLogisticIsotonic.PrecisionInterior

namespace LongTails.Proofs.SeparableLogisticIsotonic.PairedPrices
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticContactStep

lemma hard {p:Params} (ep:0<p.ε) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ)
    {η:ℝ} (step:0<η) (non:Nonempty (Instance p)) {T:ℕ} :
    let z:=Real.log (p.n:ℝ)
    let C:=(p.R/p.γ)^2
    let H:=fun v:ℝ=>scale (p.n:ℝ) v p.ε
    let y:=max (z^2) (C/2)
    let w:=RadixReserve.width z C
    let d:=VariableReserve.rounds z C
    let u:=C-100*z/w
    let limit:=min ((p.n:ℝ)^2/(y*z)) (1/(p.ε*p.n*y^5*z))
    let S:=max (if H C≤limit then C/(H C*2^(3*d)) else 0) (if C≤z^2 ∧ 2147483648*z≤u ∧ H u≤limit then u/H u else 0)
    band z C p.ε → T≤⌊S/(2^143*p.ε*y^5*z)⌋₊ →
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  intro z C H y w d u limit S reg t
  obtain ⟨large,floor,price,accuracy⟩:=reg
  have zp:0<z:=by linarith only [large]
  have cp:0<C:=by linarith only [floor,large]
  have wp:0<w:=zero_lt_one.trans_le (RadixReserve.positive z C)
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have y1:1≤y:=(one_le_pow₀ (n:=2) (by linarith only [large] : 1≤z)).trans (le_max_left ..)
  have yp':0<y:=zero_lt_one.trans_le y1
  have window (v:ℝ) (bound:H v≤limit):ResourceWindow.valid (p.n:ℝ) p.ε z v y:=by
    have a:=(le_div_iff₀ (mul_pos yp' zp)).mp (bound.trans (min_le_left ..))
    have b:=(le_div_iff₀ (mul_pos (mul_pos (mul_pos ep np) (pow_pos yp' 5)) zp)).mp (bound.trans (min_le_right ..))
    change H v*y*z≤_ ∧ H v*p.ε*(p.n:ℝ)*(y^5*z)≤1 ∧ _
    exact ⟨by linarith only [a],by linarith only [b],accuracy⟩
  let X:=if H C≤limit then C/(H C*2^(3*d)) else 0
  let Y:=if C≤z^2 ∧ 2147483648*z≤u ∧ H u≤limit then u/H u else 0
  have hx:0≤X:=by
    dsimp only [X];split
    · have hp:0<H C:=mul_pos (pow_pos (by norm_num) _) np
      exact div_nonneg cp.le (mul_nonneg hp.le (by positivity))
    · exact le_rfl
  by_cases wins:Y≤X
  · change T≤⌊max X Y/_⌋₊ at t
    rw [max_eq_left wins] at t
    by_cases hit:H C≤limit
    · have calcX:X/(2^143*p.ε*y^5*z)=C/(H C*p.ε*(2^(3*d+143)*CentralFactor.boost z y)):=by
        dsimp only [X,CentralFactor.boost];rw [ite_eq_left hit,pow_add];ring
      rw [calcX] at t
      exact CentralResult.hard ep he rp yp step large floor (window C hit) price le_rfl
        (VariableReserve.budget large floor) t
    · rw [show X=0 from ite_eq_right hit,zero_div,Nat.floor_zero] at t
      obtain ⟨I⟩:=non;refine ⟨I,fun j h=>?_⟩
      rw [Nat.eq_zero_of_le_zero (h.trans t),Function.iterate_zero_apply,loss_zero];exact he
  have fit:C≤z^2 ∧ 2147483648*z≤u ∧ H u≤limit:=by
    by_contra bad
    have zero:Y=0:=ite_eq_right bad
    exact wins (zero ▸ hx)
  have uy:u≤C:=sub_le_self _ (div_nonneg (by positivity) wp.le)
  have receipt:=RadixReserve.cost large floor fit.1
  have paid:2*LogisticRenewal.Motif.cheapestRadix (C+5) (CentralDesign.levels z)+40≤100*z/w:=
    (le_div_iff₀ wp).mpr receipt
  have margin:u+(2*LogisticRenewal.Motif.cheapestRadix (C+5) (CentralDesign.levels z)+40)≤C:=by dsimp only [u];linarith only [paid]
  have cons:=VariableReserve.direct large fit.2.1 margin
  have eq:Y=u/H u:=ite_eq_left fit
  have calcY:(u/H u)/(2^143*p.ε*y^5*z)=u/(H u*p.ε*(2^(3*0+143:ℕ)*CentralFactor.boost z y)):=by
    dsimp only [CentralFactor.boost];norm_num1;ring
  change T≤⌊max X Y/_⌋₊ at t
  rw [max_eq_right (le_of_not_ge wins),eq,calcY] at t
  exact CentralResult.hard ep he rp yp step large fit.2.1 (window u fit.2.2) price uy cons t

end LongTails.Proofs.SeparableLogisticIsotonic.PairedPrices
