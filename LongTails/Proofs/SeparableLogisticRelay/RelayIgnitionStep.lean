import LongTails.Proofs.SeparableLogisticRelay.RelayWeakLength
import LongTails.Proofs.SeparableLogisticRelay.RelayReset
namespace LogisticUniformCollision.Balanced
open Replay Real Set LogisticUniformRelay
lemma thermal_range {B y:ℝ} (bp:0<B) (lg:220≤Real.log B) (bot:-(68/100)*Real.log B≤y) (top:y≤41):
    100≤B*Real.exp y ∧ 100*Real.exp y≤B:=by
  have h:Real.log 100≤9:=by
    have t:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)
    have w:=Real.exp_one_gt_two
    have q:(100:ℝ)≤2^7:=by norm_num
    have e:(2:ℝ)^7≤(Real.exp 1)^7:=by gcongr
    have eq:Real.exp (7:ℝ)=(Real.exp 1)^7:=by simp
    have v:=Real.log_le_log (by norm_num:(0:ℝ)<100) (q.trans (e.trans_eq eq.symm))
    rw [Real.log_exp] at v;linarith only [v]
  constructor
  · apply (Real.log_le_log_iff (by norm_num) (mul_pos bp (Real.exp_pos _))).mp
    rw [Real.log_mul bp.ne' (Real.exp_pos _).ne',Real.log_exp];linarith only [h,lg,bot]
  · apply (Real.log_le_log_iff (mul_pos (by norm_num) (Real.exp_pos _)) bp).mp
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp];linarith only [h,lg,top]
lemma weak_cold {B:ℝ} {f:Frame} {w:State} (C:Coeff f) (b:10^50≤B) (height:15/100≤w.h)
    (raw:|B*w.lam|≤1) (top:B*w.E≤41):B*weights B f w 2≤1:=by
  have bp:0<B:=by linarith only [b]
  have L:w.lam≤1/B:=(le_div_iff₀ bp).mpr (by linarith only [(abs_le.mp raw).2])
  have E:w.E≤41/B:=(le_div_iff₀ bp).mpr (by linarith only [top])
  have sc:1/1000≤w.third f:=by
    have e0:41/B≤1/10000:=by rw [div_le_iff₀ bp];linarith only [b]
    have l0:1/B≤1/10000:=by rw [div_le_iff₀ bp];linarith only [b]
    dsimp only [State.third]
    nlinarith only [mul_le_mul_of_nonneg_left (E.trans e0) C.kk.1,mul_le_mul_of_nonneg_left (L.trans l0) (by linarith only [C.bb.1]:0≤f.b),C.kk.2,C.bb.2,height]
  have z:=cold bp.le sc
  have l:Real.log B≤B/1000:=by
    have w:=Real.log_le_sub_one_of_pos (div_pos bp (by norm_num:(0:ℝ)<10^5))
    rw [Real.log_div bp.ne' (by norm_num),Real.log_pow] at w
    linarith only [w,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10),b]
  have q:=Real.exp_le_exp.mpr l
  rw [Real.exp_log bp] at q
  rw [neg_div] at z
  change weights B f w 2≤Real.exp (-(B/1000)) at z
  rw [Real.exp_neg] at z
  have w0:=mul_le_mul_of_nonneg_left z bp.le
  have upper:=mul_le_mul_of_nonneg_right q (inv_nonneg.mpr (Real.exp_pos (B/1000)).le)
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at upper
  exact w0.trans upper
lemma weak_rate {B:ℝ} {f:Frame} {w:State} (C:Coeff f) (b:10^50≤B) (raw:|u f w B|≤1)
    (cap:100*U f w B≤B) (cold:B*weights B f w 2≤1) (pitch:f.k=4) (d:0≤f.δ):
    let v:=Real.exp (-f.a*u f w B)
    let q:=weights B f w 1
    let r:=weights B f w 2
    let y0:=y f w B
    let y':=y f (realStep B f w) B
    v∈Icc (0:ℝ) 4 ∧ q=1/(1+Real.exp y0*v) ∧ r∈Icc (0:ℝ) (1/B) ∧
      y'=y0+(B*f.δ)*(q-4*r) ∧ y0≤y' ∧ y'≤y0+B*f.δ:=by
  intro v q r y0 y'
  have bp:0<B:=by linarith only [b]
  have a:|f.a|≤1:=abs_le.mpr ⟨by linarith only [C.aa.1],C.aa.2⟩
  have z:|-f.a*u f w B|≤1:=by rw [abs_mul,abs_neg];exact (mul_le_mul a raw (abs_nonneg _) zero_le_one).trans (by norm_num)
  have uv:=odds (U f w B) (-f.a*u f w B) (Real.exp_pos _).le (abs_le.mp z)
  have qv:q=1/(1+U f w B*v):=(pair f w B).2
  have rc:r∈Icc (0:ℝ) (1/B):=⟨(Real.sigmoid_pos _).le,(le_div_iff₀ bp).mpr (by linarith only [cold])⟩
  have v0:0≤v:=(Real.exp_pos _).le
  have positive:0<U f w B:=Real.exp_pos _
  have vu:v≤4:=uv.2
  have den:0<1+U f w B*v:=by nlinarith only [mul_nonneg positive.le v0]
  have qlo:4/B≤q:=by
    rw [qv,div_le_div_iff₀ bp den]
    nlinarith only [cap,mul_le_mul_of_nonneg_left vu positive.le,b]
  have step:y'=y0+(B*f.δ)*(q-4*r):=by dsimp only [y',y0,y,realStep,State.add];rw [pitch];ring
  have qn:0≤q-4*r:=by
    have low:4*(1/B)≤q:=by simpa only [div_eq_mul_inv,one_mul] using qlo
    linarith only [low,rc.2]
  have qu:q≤1:=(Real.sigmoid_lt_one _).le
  refine ⟨⟨v0,uv.2⟩,qv,rc,step,?_,?_⟩
  · rw [step]; exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg bp.le d) qn)
  · rw [step];nlinarith only [mul_le_mul_of_nonneg_left (show q-4*r≤1 by linarith only [qu,rc.1]) (mul_nonneg bp.le d)]
end LogisticUniformCollision.Balanced
