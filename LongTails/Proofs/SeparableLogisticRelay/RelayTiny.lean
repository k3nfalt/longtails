import LongTails.Proofs.SeparableLogisticRelay.RelayWarmBand
namespace LogisticUniformCollision.Warm
open Replay Set
lemma ghost_small {B:ℝ} (b:10^8≤B) (_lg:220≤Real.log B):
    Real.exp (-B/1000)≤1/(10^8*B):=by
  have bp:0<B:=by linarith only [b]
  have g:=Real.log_le_sub_one_of_pos (div_pos bp (by norm_num:(0:ℝ)<10000))
  rw [Real.log_div bp.ne' (by norm_num:(10000:ℝ)≠0)] at g
  have u:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10000)
  have bound:Real.log B-B/1000≤ -30:=by linarith only [g,u,b]
  have ee:B*Real.exp (-B/1000)≤Real.exp (-30):=by
    calc B*Real.exp (-B/1000)=Real.exp (Real.log B-B/1000):=by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log bp];ring_nf
         _≤Real.exp (-30):=Real.exp_le_exp.mpr bound
  have cap:Real.exp (-30:ℝ)≤1/10^8:=by
    rw [Real.exp_neg,←one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<10^8)]
    have two:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) Real.exp_one_gt_two.le 30
    rw [←Real.exp_nat_mul] at two
    norm_num at two ⊢
    linarith only [two]
  rw [le_div_iff₀ (by positivity : 0<10^8*B)]
  nlinarith only [ee,cap]
lemma sensitive_near {B:ℝ} {f:Frame} {w:State} (H:Corridor B f w) (raw:|w.X f B|≤8)
    (t:r B f w 0 1∈Icc (1/8:ℝ) (7/8)):
    Near B f w (1/(10^8*B)):=by
  have b:0<B:=by linarith only [H.large]
  have ain:f.a∈Icc (99/100:ℝ) 1:=⟨by linarith only [H.angle1.1],H.angle1.2⟩
  have bin:f.b∈Icc (0:ℝ) 1:=⟨by linarith only [H.angle2.1],by linarith only [H.angle2.2]⟩
  obtain ⟨first,third⟩:=input b H.logarithm ain bin H.thermal raw H.large H.center
  have chart:f.a*w.lam=w.E+w.X f B/B:=by dsimp only [State.X,State.second];field_simp [b.ne'];ring
  have mag:|w.X f B/B|≤1/1000000:=by rw [abs_div,abs_of_pos b,div_le_iff₀ b];nlinarith only [H.large,raw]
  have f0:0<f.a:=by linarith only [ain.1]
  have lam:w.lam∈Icc (-31/1000:ℝ) (1/1000):=by
    constructor
    · apply (mul_le_mul_iff_right₀ f0).mp;rw [chart]
      nlinarith only [(abs_le.mp mag).1,H.energy.1,ain.1]
    · apply (mul_le_mul_iff_right₀ f0).mp;rw [chart]
      nlinarith only [(abs_le.mp mag).2,H.energy.2,ain.1]
  have small:1-r B f w 0 0≤1/(10^8*B):=by rw [le_div_iff₀ (by positivity :0<10^8*B)];nlinarith only [first]
  have soft:=ghost_small H.large H.logarithm
  apply near H.coeff b.le soft _ H.pitch H.theta H.delta H.axial H.height ⟨H.energy.1,by linarith only [H.energy.2]⟩ lam small ((cold b.le third).trans soft) t
  rw [div_le_div_iff₀ (by positivity :0<10^8*B) (by norm_num : (0:ℝ)<1000000)]
  linarith only [H.large]
end LogisticUniformCollision.Warm
