import LongTails.Proofs.SeparableLogisticRelay.RelayWarmSigns
import LongTails.Proofs.SeparableLogisticRelay.CollisionDamping
namespace LogisticUniformCollision.Warm
open Replay Set
lemma input {B:ℝ} {f:Frame} {w:State} (bp:0<B) (lg:220≤Real.log B)
    (a:f.a∈Icc (99/100:ℝ) 1) (bf:f.b∈Icc (0:ℝ) 1) (temp:B*w.E≤ -(3/5)*Real.log B)
    (raw:|w.X f B|≤8) (big:10^8≤B) (wp:W w f∈Icc (187/1000:ℝ) (188/1000)):
    B*(1-r B f w 0 0)≤1/10^8 ∧ 1/1000≤w.third f :=by
  have ad:0<f.a:=by linarith only [a.1]
  have l:w.X f B+B*w.E=f.a*(B*w.lam):=by dsimp [State.X,State.second];ring
  have q:B*w.lam≤B*w.E+9:=by
    apply (mul_le_mul_iff_right₀ ad).mp
    rw [←l,mul_add]
    have Eneg:B*w.E≤0:=by linarith only [temp,lg]
    have mult:=mul_le_mul_of_nonpos_right a.2 Eneg
    nlinarith only [(abs_le.mp raw).2,a.1,mult]
  have first:B*w.first≤ -(6/5)*Real.log B+9:=by dsimp only [State.first];nlinarith only [q,temp]
  have ne:B*w.first≤0:=by linarith only [first,lg]
  have p:= (Damping.sigmoid_bounds ne).2
  have diff:1-r B f w 0 0=Real.sigmoid (B*w.first):=by
    change 1-Real.sigmoid (-(B*w.first))=_
    rw [Real.sigmoid_neg];ring
  have e: B*Real.exp (B*w.first)≤Real.exp (-30):=by
    rw [←Real.exp_log bp,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Real.exp_log bp]
    linarith only [first,lg]
  have cap:Real.exp (-30:ℝ)≤1/10^8:=by
    rw [Real.exp_neg,←one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<10^8)]
    have two:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) Real.exp_one_gt_two.le 30
    rw [←Real.exp_nat_mul] at two
    norm_num at two ⊢
    linarith only [two]
  have den:|f.b/f.a|≤2:=by
    rw [abs_of_nonneg (div_nonneg bf.1 ad.le),div_le_iff₀ ad]
    linarith only [a.1,bf.2]
  have part:|f.b/f.a*w.X f B|≤16:=by rw [abs_mul];nlinarith only [mul_le_mul den raw (abs_nonneg _) (by norm_num : (0:ℝ)≤2)]
  have abs:=third w f B ad.ne'
  have q0:=mul_le_mul_of_nonneg_left wp.1 bp.le
  refine ⟨?_,?_⟩
  · rw [diff];exact (mul_le_mul_of_nonneg_left p bp.le).trans (e.trans cap)
  · apply (mul_le_mul_iff_right₀ bp).mp
    nlinarith only [abs,q0,(abs_le.mp part).2,big]
end LogisticUniformCollision.Warm
