import LongTails.Proofs.SeparableLogisticOrthogonalDelay

namespace LogisticUniformCollision.VariablePrice
open Real LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma cold {p:Params} (hn:(p.n:ℕ)=3) {c F B η g:ℝ} (hc:1000≤c) (f1:1≤F) (fl:F≤log c)
    (gp:0<g) (cg:c*g^2=1) (rp:0<p.R) (γ:p.R*g=p.γ) (ep:0<p.ε) (eu:p.ε<log 2)
    (risk:p.ε*(c*F)^2≤1) (bp:0<B) (step:3*B=η*p.R^2) (temp:B≤c*F)
    (t:ℕ) (price:(t:ℝ)≤c^2*(1+log F)/1000):
    ∃d:Instance p,∀ j ≤ t,p.ε<loss d.val ((stoppedStep d.val η)^[j] 0):=by
  have cp:0<c:=by linarith only [hc]
  have fp:0<F:=by linarith only [f1]
  have g2:g^2≤1/100:=by nlinarith only [cg,mul_le_mul_of_nonneg_right hc (sq_nonneg g)]
  let b:=sqrt (1-g^2)
  have bs:b^2=1-g^2:=sq_sqrt (by linarith only [g2])
  have pos:0<b:=sqrt_pos.mpr (by linarith only [g2])
  have inner:B*g^2≤F:=by nlinarith only [mul_le_mul_of_nonneg_right temp (sq_nonneg g),congrArg (fun z:ℝ=>z*F) cg]
  have ex:exp (B*g^2)≤c:=(exp_le_exp.mpr (inner.trans fl)).trans_eq (exp_log cp)
  have cost:(t:ℝ)≤c^2*F/1000:=by
    nlinarith only [price,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos fp) (sq_nonneg c)]
  have tCharge:(B*g^2)*(t:ℝ)≤(c*F)^2/1000:=by
    nlinarith only [mul_le_mul inner cost (Nat.cast_nonneg t (α:=ℝ)) fp.le]
  have hcf:1+c≤(c*F)^2/20:=by
    have ub:c≤c*F:=by nlinarith only [mul_le_mul_of_nonneg_left f1 cp.le]
    nlinarith only [mul_self_le_mul_self cp.le ub,mul_le_mul_of_nonneg_left hc cp.le,hc]
  have bound:3*(1+exp (B*g^2)+16*B*g^2*t)<(c*F)^2:=by
    nlinarith only [ex,tCharge,hcf,sq_pos_of_pos (mul_pos cp fp)]
  have rn:(p.n:ℝ)=3:=by exact_mod_cast hn
  have eta:B*(p.n:ℝ)/p.R^2=η:=by rw [rn,div_eq_iff (sq_pos_of_pos rp).ne'];linarith only [step]
  rw [←eta]
  apply SeparableLogisticOrthogonalDelay.three (k:=2) (by decide) (by omega) gp pos
    ((sq_le_sq₀ gp.le pos.le).mp (by linarith only [bs,g2])) (by linarith only [bs]) rp γ bp ep eu t
  rw [rn];nlinarith only [risk,mul_lt_mul_of_pos_right bound ep]

end LogisticUniformCollision.VariablePrice
