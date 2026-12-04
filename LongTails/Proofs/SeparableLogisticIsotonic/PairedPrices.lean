import LongTails.Proofs.SeparableLogisticIsotonic.CapacityPrice
import LongTails.Proofs.SeparableLogisticIsotonic.PriceRatio
import LongTails.Proofs.SeparableLogisticIsotonic.PrecisionInterior

namespace LongTails.Proofs.SeparableLogisticIsotonic.PairedPrices
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticContactStep

lemma hard {p:Params} (ep:0<p.ε) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ)
    {η:ℝ} (step:0<η) (non:Nonempty (Instance p)) {T:ℕ} :
    let z:=Real.log (p.n:ℝ)
    let C:=(p.R/p.γ)^2
    let y:=max (z^2) (C/2)
    let w:=RadixReserve.width z C
    let d:=VariableReserve.rounds z C
    let u:=C-100*z/w
    let t:=CapacityScale.last (p.n:ℝ) z y
    let P:=CapacityScale.profile (p.n:ℝ) p.ε t
    let S:=max (P C/2^(3*d)) (if C≤z^2 ∧ 2147483648*z≤u then P u else 0)
    10000000000≤z ∧ 2147483648*z≤C ∧ C≤2*z^4 → T≤⌊S/(2^143*y^5*z)⌋₊ →
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  intro z C y w d u cutoff P S reg t
  obtain ⟨large,floor,price⟩:=reg
  have zp:0<z:=by linarith only [large]
  have cp:0<C:=by linarith only [floor,large]
  have wp:0<w:=zero_lt_one.trans_le (RadixReserve.positive z C)
  let X:=P C/2^(3*d)
  let Y:=if C≤z^2 ∧ 2147483648*z≤u then P u else 0
  have hx:0≤X:=by
    apply div_nonneg _ (by positivity)
    apply le_min _ (Nat.cast_nonneg _)
    exact div_nonneg cp.le (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) ep.le)
  change T≤⌊max X Y/_⌋₊ at t
  by_cases wins:Y≤X
  · rw [max_eq_left wins] at t
    have eq:X/(2^143*y^5*z)=P C/(2^(3*d+143)*CentralFactor.boost z y):=by
      dsimp only [X,CentralFactor.boost];rw [pow_add];ring
    rw [eq] at t
    exact CapacityPrice.hard ep he rp yp step non large floor price le_rfl (VariableReserve.budget large floor) t
  have fit:C≤z^2 ∧ 2147483648*z≤u:=by
    by_contra bad
    have eq:Y=0:=ite_eq_right bad
    exact wins (eq.symm ▸ hx)
  have uy:u≤C:=sub_le_self _ (div_nonneg (by positivity) wp.le)
  have receipt:=RadixReserve.cost large floor fit.1
  have paid:2*LogisticRenewal.Motif.cheapestRadix (C+5) (CentralDesign.levels z)+40≤100*z/w:=
    (le_div_iff₀ wp).mpr receipt
  have margin:u+(2*LogisticRenewal.Motif.cheapestRadix (C+5) (CentralDesign.levels z)+40)≤C:=by dsimp only [u];linarith only [paid]
  have cons:=VariableReserve.direct large fit.2 margin
  have eq:Y=P u:=ite_eq_left fit
  rw [max_eq_right (le_of_not_ge wins),eq] at t
  have calcY:P u/(2^143*y^5*z)=P u/(2^(3*0+143:ℕ)*CentralFactor.boost z y):=by
    dsimp only [CentralFactor.boost];ring
  rw [calcY] at t
  exact CapacityPrice.hard ep he rp yp step non large fit.2 price uy cons t

end LongTails.Proofs.SeparableLogisticIsotonic.PairedPrices
