import LongTails.Proofs.SeparableLogisticRelay.WideThermalStep

namespace LogisticUniformCollision.Balanced.Wide.Variable

open Replay Param Real Set

lemma dynamics (B:ℝ) (f:Frame) (w:State):
    let v:=realStep B f w;let q:=weights B f w
    u f v B=u f w B+B*(q 0-q 1-f.θ*q 2) ∧
    y f v B=y f w B+(B*f.δ)*(q 1-f.k*q 2):=by
  intro v q;dsimp only [v,realStep,State.add,u,y];constructor <;> ring

lemma upper {B:ℝ} {f:Frame} {w:State} (bp:0≤B) (dp:0≤f.δ) (kp:0≤f.k):
    y f (realStep B f w) B≤y f w B+(B*f.δ)*weights B f w 1:=by
  rw [(dynamics B f w).2]
  nlinarith only [mul_nonneg (mul_nonneg bp dp) (mul_nonneg kp (Reset.probabilities B f w 2).1)]

lemma quiet {B:ℝ} {f:Frame} {w:State} (C:Coeff f) (big:10^50≤B) (height:100*log B≤B*w.h)
    (raw:u f w B≤10*log B) (en:y f w B≤2*log B):
    weights B f w 2≤1/B^32:=by
  have bp:0<B:=by linarith only [big]
  have lp:0≤log B:=log_nonneg (by linarith only [big])
  have score:32*log B≤B*w.third f:=by
    change B*w.lam≤10*log B at raw;change B*w.E≤2*log B at en
    dsimp only [State.third];nlinarith only [height,mul_le_mul_of_nonneg_left raw (by linarith only [C.bb.1]:0≤f.b),
        mul_le_mul_of_nonneg_left en C.kk.1,mul_le_mul_of_nonneg_right C.bb.2 lp,
        mul_le_mul_of_nonneg_right C.kk.2 lp,lp]
  have a:=exp_le_exp.mpr score
  rw [show (32:ℝ)*log B=↑(32:ℕ)*log B by norm_num,exp_nat_mul,exp_log bp] at a
  change sigmoid (-(B*w.third f))≤_
  rw [sigmoid_def,neg_neg,←one_div];exact one_div_le_one_div_of_le (by positivity) (by linarith only [a])

lemma positive_step {B:ℝ} {f:Frame} {w:State} (C:Coeff f) (pitch:f.k∈Icc (0:ℝ) 4) (b:10^50≤B)
    (height:100*log B≤B*w.h) (raw:|u f w B|≤10*log B) (en:y f w B≤2*log B) (heat:0≤B*f.δ):
    y f w B≤y f (realStep B f w) B:=by
  have bp:0<B:=by linarith only [b]
  have r:=quiet C b height (abs_le.mp raw).2 en
  let q:=weights B f w;let Y:=y f w B;let x:=u f w B
  have neg:0≤f.a:=by linarith only [C.aa.1]
  have aa:|f.a|≤1:=by rw [abs_of_nonneg neg];exact C.aa.2
  have ax:|f.a*x|≤10*log B:=by rw [abs_mul];exact ((mul_le_mul_of_nonneg_right aa (abs_nonneg x)).trans_eq (one_mul _)).trans raw
  have s:Y-f.a*x≤12*log B:=by linarith only [(abs_le.mp ax).1,en]
  have e:=exp_le_exp.mpr s
  rw [show 12*log B=↑(12:ℕ)*log B by norm_num,exp_nat_mul,exp_log bp] at e
  have b1:1≤B:=by linarith only [b]
  have pow:8≤B^20:=by linarith only [b,pow_le_pow_right₀ b1 (show 1≤20 by decide),pow_one B]
  have denom:4*(1+exp (Y-f.a*x))≤B^32:=by
    rw [show 32=12+20 by decide,pow_add]
    nlinarith only [e,mul_le_mul_of_nonneg_left pow (pow_nonneg bp.le 12),one_le_pow₀ (n:=12) b1]
  have ratio:4*(1/B^32)≤weights B f w 1:=by
    rw [(weight_eq B f w).2,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    change 4*(1+exp (Y-f.a*x))≤1*B^32;linarith only [denom]
  rw [(dynamics B f w).2]
  have d:0≤weights B f w 1-f.k*weights B f w 2:=by
    nlinarith only [ratio,r,mul_le_mul_of_nonneg_right pitch.2 (Reset.probabilities B f w 2).1]
  linarith only [mul_nonneg heat d]

lemma below {B β Y q:ℝ} (_bp:0<B) (heat:0≤β) (active:β≤exp Y) (edge:Y≤log B-1)
    (budget:β*exp 16≤exp (log B-exp 16)) (weak:q≤exp 16/exp Y): Y+β*q≤log B:=by
  have e:β*q≤exp 16:=by
    apply (mul_le_mul_iff_left₀ (exp_pos Y)).mp
    nlinarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ (exp_pos Y)).mp weak) heat,
      mul_le_mul_of_nonneg_right active (exp_pos 16).le]
  by_cases low:Y≤log B-exp 16
  · linarith only [e,low]
  have b:β*exp 16≤exp Y:=budget.trans (exp_le_exp.mpr (le_of_not_ge low))
  have d:β*q≤1:=by
    apply (mul_le_mul_iff_right₀ (exp_pos Y)).mp
    nlinarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ (exp_pos Y)).mp weak) heat,b]
  linarith only [d,edge]

lemma slow {B:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (pitch:f.k∈Icc (0:ℝ) 4)
    (dp:0≤f.δ) (du:f.δ≤1/100) (theta:0≤f.θ) (active:B*f.δ≤U f w B)
    (budget:(B*f.δ)*exp 16≤exp (log B-exp 16))
    (raw:|u f w B|≤width B (y f w B))
    (out:|u f (realStep B f w) B|≤width B (y f (realStep B f w) B)):
    1+excess B (y f (realStep B f w) B)≤(1+50*f.δ)*(1+excess B (y f w B)):=by
  let x:=u f w B;let Y:=y f w B;let g:=weights B f w
  let β:=B*f.δ
  let v:=realStep B f w
  have bp:0<B:=by linarith only [b]
  have ht:0≤β:=mul_nonneg bp.le dp
  have move:=(dynamics B f w).1
  have a:g 0=R (exp Y) x:=(pair f w B).1
  have d:g 1=R (exp Y) (-f.a*x):=(pair f w B).2
  have r:=Reset.probabilities B f w 2
  have energy:y f v B≤Y+f.δ*(B*g 1):=by
    have h:=upper (w:=w) bp.le dp pitch.1
    change y f v B≤Y+(B*f.δ)*g 1 at h;linarith only [h]
  by_cases near:log B-1≤Y
  · apply grow bp dp du theta r.1 raw out _ move energy
    change B*g 0≤3 ∨ B*g 1≤3;rw [a,d]
    exact smaller bp (by linarith only [C.aa.1]) near
  have y0:Y≤log B-1:=(lt_of_not_ge near).le
  have z:excess B Y=0:=max_eq_left (by linarith only [y0])
  have bd:|x|≤16:=by change |x|≤16+2*excess B Y at raw;rwa [z,mul_zero,add_zero] at raw
  have ax:f.a*x≤16:=by
    have aa:|f.a|≤1:=by rw [abs_of_nonneg (by linarith only [C.aa.1]:0≤f.a)];exact C.aa.2
    have x':|f.a*x|≤16:=by rw [abs_mul];exact (mul_le_mul_of_nonneg_right aa (abs_nonneg x)).trans ((one_mul _).le.trans bd)
    exact (le_abs_self _).trans x'
  have weak:g 1≤exp 16/exp Y:=by
    change weights B f w 1≤exp 16/exp Y
    rw [(weight_eq B f w).2]
    apply (one_div_le_one_div_of_le (exp_pos _) (le_add_of_nonneg_left (by norm_num):exp (Y-f.a*x)≤1+exp (Y-f.a*x))).trans
    rw [one_div,←exp_neg,←exp_sub];exact exp_le_exp.mpr (by linarith only [ax])
  have up:=below bp ht active y0 budget weak
  have v0:excess B (y f v B)=0:=by apply max_eq_left;dsimp only [β] at up;nlinarith only [up,energy]
  change 1+excess B (y f v B)≤(1+50*f.δ)*(1+excess B Y)
  rw [v0,z];linarith only [dp]

end LogisticUniformCollision.Balanced.Wide.Variable
