import LongTails.Proofs.SeparableLogisticRelay.VariableThermalTime

namespace LogisticUniformCollision.Balanced.Wide.Variable

open Real

lemma supplies {B c v δ:ℝ} (cp:0<c) (bp:0<B) (vp:1≤v) (id:v*c=B*10^40) (slope:c*δ=2*10^40)
    (_dp:0<δ) (big:10^10*exp (2*10^31)≤log c) (burn:2000*log c≤v) (poly:(200*v)^2000≤c):
    let D:=log c/10000;let ν:=log c/(100*v)/128
    c≤B ∧ log B≤3*log c ∧ 10000≤log D ∧ 1000*D≤log B ∧ exp 100≤log B ∧
    600*δ*(log B)^2≤1 ∧ (B*δ)*exp 16≤exp (log B-exp 16) ∧
    D≤B*δ ∧ 1≤ν*exp (log B-100) ∧ 16*v≤exp (log B/4) ∧
    3*(1+100*B*exp (D/100+1))<c^2:=by
  intro D ν
  have vp':0<v:=zero_lt_one.trans_le vp
  have vch:(B*δ)*10^40=2*v*10^40:=by
    apply mul_right_cancel₀ cp.ne'
    nlinarith only [congrArg (fun z:ℝ=>B*10^40*z) slope,congrArg (fun z:ℝ=>2*10^40*z) id]
  have vd:B*δ=2*v:=by linarith only [vch]
  have lp:10^90≤log c:=by
    have z:=pow_div_factorial_le_exp (2*(10:ℝ)^31) (by positivity) 3
    norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.reduceMul,Nat.cast_one,Nat.cast_ofNat] at z
    norm_num1 at z big;linarith only [big,z]
  have high:10^40≤v:=by linarith only [lp,burn]
  have cB:c≤B:=by nlinarith only [id,mul_le_mul_of_nonneg_right high cp.le]
  have one:1≤c:=by linarith only [lp,log_le_sub_one_of_pos cp]
  have vbase:1≤200*v:=by linarith only [vp]
  have pv:(200*v)^4≤c:=(pow_le_pow_right₀ vbase (by norm_num : 4≤2000)).trans poly
  have vc:v≤c:=by
    have w:=pow_le_pow_right₀ vbase (by norm_num : 1≤4)
    rw [pow_one] at w;linarith only [w,pv,vp]
  have Bc:B≤c^2:=by nlinarith only [id,mul_le_mul_of_nonneg_right vc cp.le,bp]
  have lB:log B≤3*log c:=by
    have z:=log_le_log bp Bc;rw [log_pow,Nat.cast_ofNat] at z;linarith only [z,lp]
  have cl:=log_le_log cp cB
  have expD:exp 10000≤D:=by
    have e:=exp_le_exp.mpr (show (10000:ℝ)≤2*10^31 by norm_num)
    dsimp only [D];linarith only [big,e,exp_pos (2*(10:ℝ)^31)]
  have dpos:0<D:=by dsimp only [D];linarith only [lp]
  have e100:exp 100≤log B:=by
    have e:=exp_le_exp.mpr (by norm_num : (100:ℝ)≤10000)
    dsimp only [D] at expD;linarith only [e,expD,lp,cl]
  have ht:1000*D≤log B:=by dsimp only [D];linarith only [cl,lp]
  have lBp:0≤log B:=by linarith only [lp,cl]
  have sq:=pow_div_factorial_le_exp (log c) (by linarith only [lp]) 3
  rw [exp_log cp] at sq
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.reduceMul,Nat.cast_one,Nat.cast_ofNat] at sq
  have paid:600*δ*(log B)^2≤1:=by
    apply (mul_le_mul_iff_right₀ cp).mp
    have q:=mul_self_le_mul_self lBp lB
    nlinarith only [congrArg (fun z:ℝ=>z*(log B)^2) slope,sq,q,
      mul_le_mul_of_nonneg_right lp (sq_nonneg (log c))]
  have c16:exp 16≤log c/4:=by
    have e:=exp_le_exp.mpr (by norm_num:(16:ℝ)≤2*10^31)
    linarith only [e,big,exp_pos (2*(10:ℝ)^31)]
  have quarter:200*v≤exp (log c/4):=by
    have t:=log_le_log (pow_pos (by linarith only [vp]:0<200*v) 4) pv
    rw [log_pow,Nat.cast_ofNat] at t
    exact (exp_log (by linarith only [vp]:0<200*v)).symm.le.trans (exp_le_exp.mpr (by linarith only [t]))
  have guard:(B*δ)*exp 16≤exp (log B-exp 16):=by
    have q:2*v≤exp (log c/4):=by linarith only [quarter,vp]
    rw [vd];apply (mul_le_mul_of_nonneg_right q (exp_pos 16).le).trans
    rw [←exp_add];apply exp_le_exp.mpr;linarith only [c16,cl,lp]
  have av:1≤ν*exp (log B-100):=by
    rw [exp_sub,exp_log bp]
    have num:log c*c≥12800*10^40*exp 100:=by
      have q:=exp_le_exp.mpr (by norm_num : (100:ℝ)≤2*10^31)
      have z:12800*10^40≤c:=by linarith only [lp,log_le_sub_one_of_pos cp]
      nlinarith only [big,q,mul_le_mul_of_nonneg_left z (by linarith only [lp]:0≤log c),exp_pos (2*(10:ℝ)^31)]
    dsimp only [ν]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right num vp'.le,congrArg (fun z:ℝ=>z*log c) id]
  have e:exp (D/100+1)≤exp (log c/4):=exp_le_exp.mpr (by dsimp only [D];linarith only [lp])
  let Q:=exp (log c/4)
  have qp:0<Q:=exp_pos _
  have Q4:Q^4=c:=by dsimp only [Q];rw [←exp_nat_mul];norm_num only [Nat.cast_ofNat];rw [show 4*(log c/4)=log c by ring,exp_log cp]
  have Q1:1≤Q:=one_le_exp (by linarith only [lp])
  have Q2:Q^2≤c:=Q4 ▸ pow_le_pow_right₀ Q1 (by decide)
  have live:3*(1+100*B*exp (D/100+1))<c^2:=by
    change exp (D/100+1)≤Q at e
    have vc:200*v≤Q:=quarter
    have BQ:1000*B≤c*Q:=by nlinarith only [id,mul_le_mul_of_nonneg_left vc cp.le,bp]
    have cap:=mul_le_mul_of_nonneg_right BQ qp.le
    nlinarith only [cap,mul_le_mul_of_nonneg_right Q2 cp.le,mul_le_mul_of_nonneg_left e bp.le,
      mul_self_le_mul_self (by norm_num : (0:ℝ)≤100) (show 100≤c by linarith only [lp,log_le_sub_one_of_pos cp])]
  exact ⟨cB,lB,(le_log_iff_exp_le dpos).mpr expD,ht,e100,paid,guard,by dsimp only [D];linarith only [burn,vd,lp],
    av,(show 16*v≤exp (log c/4) by linarith only [quarter,vp]).trans (exp_le_exp.mpr (by linarith only [cl])),live⟩

end LogisticUniformCollision.Balanced.Wide.Variable
