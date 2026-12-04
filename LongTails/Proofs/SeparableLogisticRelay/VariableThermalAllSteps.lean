import LongTails.Proofs.SeparableLogisticRelay.VariableThermalHard
import LongTails.Proofs.SeparableLogisticRelay.WideThermalHard
import LongTails.Proofs.SeparableLogisticRelay.VariableThermalCold
import LongTails.Proofs.SeparableLogisticRelay.VariableThermalCut

namespace LogisticUniformCollision.VariablePrice
open Real LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma all_steps {p:Params} (hn:(p.n:ℕ)=3) {c F η:ℝ} (cg:c=(p.R/p.γ)^2) (rp:0<p.R) (gp:0<p.γ)
    (ep:0<p.ε) (eu:p.ε<log 2) (hp:0<η) (fp:0<F) (delay:16384≤log F) (slow:F≤log c)
    (deep:10^10*exp (2*10^31)≤log c) (risk:p.ε*(c*F)^2≤1):
    ∃I:Instance p,∀ t ≤ ⌊c^2*log F/10^52⌋₊,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0):=by
  let B:=η*p.R^2/3
  let g:=p.γ/p.R
  let T:=⌊c^2*log F/10^52⌋₊
  have bp:0<B:=div_pos (mul_pos hp (sq_pos_of_pos rp)) (by norm_num)
  have gg:0<g:=div_pos gp rp
  have cp:0<c:=cg ▸ sq_pos_of_pos (div_pos rp gp)
  have norm:c*g^2=1:=by rw [cg];dsimp only [g];field_simp
  have γ:p.R*g=p.γ:=by dsimp only [g];field_simp
  have id:3*B=η*p.R^2:=by dsimp only [B];ring
  have tc:(T:ℝ)≤c^2*log F/10^52:=Nat.floor_le (by positivity [show 0≤log F by linarith only [delay]])
  have f1:1≤F:=by linarith only [delay,log_le_sub_one_of_pos fp]
  have lp:10^12≤log c:=by linarith only [deep,add_one_le_exp (2*(10:ℝ)^31)]
  have large:10^120≤c:=by
    apply (log_le_log_iff (by positivity) cp).mp;rw [log_pow,Nat.cast_ofNat]
    linarith only [lp,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)]
  have sc:p.ε*c^2≤1:=by
    have q:c≤c*F:=by nlinarith only [mul_le_mul_of_nonneg_left f1 cp.le]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_self_le_mul_self cp.le q) ep.le,risk]
  have charge:0≤c^2*log F:=mul_nonneg (sq_nonneg _) (by linarith only [delay])
  by_cases short:B≤c*F
  · exact cold hn (by linarith only [large]) f1 slow gg norm rp γ ep eu risk bp id short T
      (by nlinarith only [tc,charge,sq_nonneg c])
  by_cases med:10^34*B≤c*log c
  · have cut:c≤10^28*B:=by nlinarith only [lt_of_not_ge short,mul_le_mul_of_nonneg_left f1 cp.le,bp]
    have exit:F≤B*(10^28/c):=by
      rw [←mul_div_assoc,le_div_iff₀ cp];nlinarith only [lt_of_not_ge short,bp]
    have l:=log_le_log fp exit
    obtain ⟨D,live⟩:=ShortSeed.wide_hard hn rp gp ep cg sc large deep cut med (by linarith only [delay,l]) id
    refine ⟨D,fun t z=>live t (z.trans (Nat.floor_mono ?_))⟩
    nlinarith only [mul_le_mul_of_nonneg_left l (sq_nonneg c),charge]
  let v:=B*(Adjustable.equipment/c)
  have burn:2000*log c≤v:=by
    dsimp only [v,Adjustable.equipment];rw [←mul_div_assoc,le_div_iff₀ cp]
    nlinarith only [lt_of_not_ge med,bp]
  by_cases high:(200*v)^2000≤c
  · exact Adjustable.variable_hard hn cp bp ep fp deep burn high sc slow delay rp gg γ norm id
  have hot':exp 1000*c*(log c)^2≤B:=by
    by_contra! fail;exact high (threshold bp cp lp fail.le)
  exact hot hn cp (by linarith only [large]) slow fp delay gg norm rp γ ep risk bp id hot' T (by linarith only [tc,charge])

end LogisticUniformCollision.VariablePrice
