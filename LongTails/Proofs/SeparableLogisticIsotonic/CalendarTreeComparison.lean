import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeExecution
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep LogisticRenewal.Thermal

lemma comparison {n C ε z Z:ℝ} {d:ℕ} (X:Window n C ε z Z d):
    let g:=scale n C ε
    let U:=C/(g*ε)
    let D:=lossFactor Z C d
    1≤U ∧ 1+n*C+U≤4*U ∧
    U=C*D*(1/(D*g*ε)) ∧ (z^2≤C → D≤2^(3*(1048576*10^d)+2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)):=by
  intro g U D
  obtain ⟨low,_,_,_,_,cf,nm,_⟩:=basic X
  obtain ⟨_,_,_,acc,_,_,_⟩:=compare X
  have zp:0<z:=by linarith only [X.large]
  have Zp:0<Z:=by linarith only [low]
  have n1:1≤n:=by rw [←Real.exp_log X.pop,←X.log];exact Real.one_le_exp_iff.mpr zp.le
  have c1:1≤C:=by linarith only [cf,low]
  have cp:=zero_lt_one.trans_le c1
  have Z1:1≤Real.exp Z:=Real.one_le_exp_iff.mpr Zp.le
  let h:=scale (Real.exp Z) C ε
  obtain ⟨mh,cross,_⟩:=Balance.crossing Z1 c1 X.acc
  have hp:0<h:=(Real.exp_pos Z).trans_le mh
  have gp:0<g:=X.pop.trans_le (Balance.crossing n1 c1 X.acc).1
  have ratio:g≤2*h:=PrecisionInterior.trial n1 c1 X.acc (nm.trans mh) cross
  have acc':n*(g*ε)≤2:=by nlinarith only [mul_le_mul_of_nonneg_right ratio (mul_nonneg X.acc.le X.pop.le),acc]
  have eps:0<g*ε:=mul_pos gp X.acc
  have small:g*ε≤2:=(le_mul_of_one_le_left eps.le n1).trans acc'
  have u1:1≤U:=by dsimp [U];rw [le_div_iff₀ eps];linarith only [small,cf,low]
  have nc:n*C≤2*U:=by
    have eq:U*(g*ε)=C:=div_mul_cancel₀ _ eps.ne'
    apply le_of_mul_le_mul_right (a:=g*ε) _ eps
    nlinarith only [mul_le_mul_of_nonneg_right acc' cp.le,eq]
  have dp:0<D:=by dsimp [D,lossFactor];positivity
  refine ⟨u1,by linarith only [u1,nc],by dsimp [U];field_simp,?_⟩
  intro rich
  have coin:=roundsBound X rich
  dsimp only [D,lossFactor]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_nonneg Zp.le _)

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
