import LongTails.Proofs.SeparableLogisticDimer.LargeMargin
import LongTails.Proofs.SeparableLogisticDimer.Result

namespace LongTails.Proofs.SeparableLogisticDimer

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate Real

lemma upperCap (p:Params):SeparableLogisticLossGD.budget p (0:Fin 1)≤commonCap p.n ((p.R/p.γ)^2) p.ε:=by
  unfold SeparableLogisticLossGD.budget
  apply le_trans (min_le_right ..)
  apply le_trans (min_le_right ..)
  dsimp only [commonCap,LongTails.Theorems.SeparableLogisticIntervals.binom]
  omega

lemma lowerCap (p:Params):allowance p≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  unfold SeparableLogisticLossGDLowerBound.budget
  exact (((le_max_right _ _).trans (le_max_left ..)).trans (le_max_right ..)).trans (le_max_left ..)

lemma power (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(rp:0<p.R)(gp:0<p.γ)(prec:(p.n:ℝ)^2*p.ε<1)
    (large:64≤(p.R/p.γ)^2)(small:(p.R/p.γ)^2≤1/sqrt p.ε):
    log (1+(SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))≤
      10^41*log (1+(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)):=by
  let c:=(p.R/p.γ)^2
  let n:ℝ:=p.n
  let S:=log (1/(n*p.ε))/12
  let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
  have paid (u:ℝ)(eq:min n c=u)(base:1024≤u)(warm:2048*(1+log (256*c))≤S):(horizon u c S:ℝ)≤D:=by
    have floor:=lowerCap p
    change (if 1024≤min n c ∧ 2048*(1+log (256*c))≤S then horizon (min n c) c S else 0)≤_ at floor
    rw [eq,ite_eq_left ⟨base,warm⟩] at floor
    dsimp only [D]
    exact_mod_cast floor
  rcases le_total c n with left|right
  · have high:=samples p ep rp gp prec large left D le_rfl (paid c (min_eq_right left))
    have pos:0≤log (1+D):=log_nonneg (by have nd:0≤D:=Nat.cast_nonneg _;linarith)
    exact high.trans (mul_le_mul_of_nonneg_right (by norm_num:(10:ℝ)^12≤10^41) pos)
  · apply margin p n5 ep prec (max_le large right) small _ D (Nat.cast_nonneg _) le_rfl _ le_rfl (paid n (min_eq_left right))
    exact_mod_cast upperCap p

end LongTails.Proofs.SeparableLogisticDimer
