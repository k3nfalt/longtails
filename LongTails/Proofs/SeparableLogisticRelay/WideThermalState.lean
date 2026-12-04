import LongTails.Proofs.SeparableLogisticRelay.WideThermalEdges

namespace LogisticUniformCollision.Balanced.Wide

open Replay Param Real Set

lemma log_room {B:ℝ} (big:10^50≤B):100000*log B≤B:=by
  have bp:0<B:=by linarith only [big]
  have g:=log_le_sub_one_of_pos (div_pos bp (by norm_num:(0:ℝ)<10^7))
  rw [log_div bp.ne' (by norm_num),log_pow,Nat.cast_ofNat] at g
  linarith only [g,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10),big]

lemma weight_eq (B:ℝ) (f:Frame) (w:State):
    let x:=u f w B;let Y:=y f w B
    weights B f w 0=1/(1+exp (Y+x)) ∧ weights B f w 1=1/(1+exp (Y-f.a*x)):=by
  intro x Y;rw [(pair f w B).1,(pair f w B).2]
  change 1/(1+exp Y*exp x)=_ ∧ 1/(1+exp Y*exp (-f.a*x))=_
  rw [←exp_add,←exp_add,show Y+ -f.a*x=Y-f.a*x by ring];exact ⟨rfl,rfl⟩

lemma dynamics {B:ℝ} {f:Frame} {w:State} (pitch:f.k=4):
    let v:=realStep B f w;let q:=weights B f w
    u f v B=u f w B+B*(q 0-q 1-f.θ*q 2) ∧
    y f v B=y f w B+(B*f.δ)*(q 1-4*q 2):=by
  intro v q;dsimp only [v,realStep,State.add,u,y];rw [pitch]
  dsimp only [q];constructor <;> ring

lemma quiet {B:ℝ} {f:Frame} {w:State} (C:Coeff f) (b:10^50≤B) (height:1/8≤w.h)
    (raw:u f w B≤10*log B) (en:y f w B≤2*log B):
    weights B f w 2≤1/B^32:=by
  have bp:0<B:=by linarith only [b]
  have room:=log_room b
  have lg:0≤log B:=log_nonneg (by linarith only [b])
  have l:w.lam≤1/1000:=by apply (mul_le_mul_iff_right₀ bp).mp;dsimp [u] at raw;nlinarith only [room,raw,lg]
  have e:w.E≤1/1000:=by apply (mul_le_mul_iff_right₀ bp).mp;dsimp [y] at en;nlinarith only [room,en,lg]
  have third:(1/1000:ℝ)≤w.third f:=by
    dsimp only [State.third]
    nlinarith only [mul_le_mul_of_nonneg_left e C.kk.1,mul_le_mul_of_nonneg_left l (by linarith only [C.bb.1]:0≤f.b),C.kk.2,C.bb.2,height]
  have rc:=cold bp.le third
  change weights B f w 2≤exp (-B/1000) at rc
  have p:-(B/1000)≤ -(32*log B):=by linarith only [room,lg]
  rw [neg_div] at rc
  apply (rc.trans (exp_le_exp.mpr p)).trans_eq
  rw [exp_neg,show 32*log B=↑(32:ℕ)*log B by norm_num,exp_nat_mul,exp_log bp,one_div]

lemma positive_step {B:ℝ} {f:Frame} {w:State} (C:Coeff f) (pitch:f.k=4) (b:10^50≤B)
    (height:1/8≤w.h) (raw:|u f w B|≤10*log B) (en:y f w B≤2*log B) (heat:0≤B*f.δ):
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
  rw [(dynamics (B:=B) (w:=w) pitch).2]
  have d:0≤weights B f w 1-4*weights B f w 2:=by linarith only [ratio,r]
  linarith only [mul_nonneg heat d]

end LogisticUniformCollision.Balanced.Wide
