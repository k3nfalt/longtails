import LongTails.Proofs.SeparableLogisticRelay.VariableThermalState
import LongTails.Proofs.SeparableLogisticRelay.WideThermalFlip

namespace LogisticUniformCollision.Balanced.Wide.Variable
open Replay Param Real Set

lemma odds_gain {B:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (pitch:f.k∈Icc (0:ℝ) 4) (ht:100*log B≤B*w.h)
    (dp:0≤f.δ) (Y0:0≤y f w B) (Y1:y f w B≤log B) (lg:16≤log B)
    (raw:|u f w B|≤16):
    (B*f.δ)/10^9≤U f (realStep B f w) B-U f w B:=by
  let A:=U f w B;let q:=weights B f w;let β:=B*f.δ
  have bp:0<B:=by linarith only [b]
  have Ax:0<A:=exp_pos _
  have A1:1≤A:=one_le_exp Y0
  have Ab:A≤B:=by have z:=exp_le_exp.mpr Y1;rwa [exp_log bp] at z
  have aa:|f.a|≤1:=by rw [abs_of_nonneg (by linarith only [C.aa.1]:0≤f.a)];exact C.aa.2
  have x:|f.a*u f w B|≤16:=by rw [abs_mul];exact (mul_le_mul_of_nonneg_right aa (abs_nonneg _)).trans ((one_mul _).le.trans raw)
  have ex:exp (-f.a*u f w B)≤(10:ℝ)^8:=by
    have h:=exp_le_exp.mpr (show -f.a*u f w B≤16 by linarith only [(abs_le.mp x).1])
    have e:=pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 16
    rw [←exp_nat_mul] at e;norm_num at e
    linarith only [h,e]
  have lo:1/(2*10^8)≤A*q 1:=by
    change _≤A*weights B f w 1
    rw [(pair f w B).2];change _≤A*(1/(1+A*exp (-f.a*u f w B)))
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left ex Ax.le,A1]
  have rc:=quiet C b ht (by linarith only [(abs_le.mp raw).2,lg]) (by linarith only [Y1,lg])
  have b1:1≤B:=by linarith only [b]
  have big:B^2≤B^32:=pow_le_pow_right₀ b1 (by decide)
  have q0:=Reset.probabilities B f w 2
  have up:A*q 2≤1/10^10:=by
    have z:=mul_le_mul Ab (rc.trans (one_div_le_one_div_of_le (sq_pos_of_pos bp) big)) q0.1 bp.le
    have id:B*(1/B^2)=1/B:=by field_simp
    exact z.trans (id.le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [b])))
  have m:=mul_le_mul_of_nonneg_left (show 1/10^9≤A*(q 1-f.k*q 2) by nlinarith only [lo,up,mul_le_mul_of_nonneg_right pitch.2 (mul_nonneg Ax.le q0.1)]) (mul_nonneg bp.le dp)
  have e:=add_one_le_exp (β*(q 1-f.k*q 2))
  have eu:U f (realStep B f w) B=A*exp (β*(q 1-f.k*q 2)):=by
    change exp (y f (realStep B f w) B)=_;rw [(dynamics B f w).2,exp_add];rfl
  rw [eu];change _≤A*exp (β*(q 1-f.k*q 2))-A
  change β*(1/10^9)≤β*(A*(q 1-f.k*q 2)) at m
  change β/10^9≤_;nlinarith only [mul_le_mul_of_nonneg_left e Ax.le,m]

lemma endpoints {B s:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (pitch:f.k∈Icc (0:ℝ) 4)
    (dp:0≤f.δ) (du:f.δ≤1/100) (theta:f.θ∈Icc (0:ℝ) 1) (ht:100*log B≤B*w.h)
    (base:0≤y f w B) (en:y f w B≤2*log B) (edge:width B (y f w B)≤s) (hi:s≤10*log B):
    let v:=realStep B f w
    (u f w B= -s → 3*s+width B (y f v B)≤u f v B) ∧
    (u f w B=s → u f v B≤ -(3*s+width B (y f v B))):=by
  intro v
  let Y:=y f w B
  have bp:0<B:=by linarith only [b]
  have s16:16≤s:=by change 16+2*excess B Y≤s at edge;linarith only [edge,(show 0≤excess B Y from le_max_left ..)]
  have sp:0≤s:=by linarith only [s16]
  have room:1000*s≤B:=by linarith only [hi,log_room b,log_nonneg (show 1≤B by linarith only [b])]
  have small:9*s/10≤f.a*s:=by nlinarith only [mul_le_mul_of_nonneg_right C.aa.1 sp,sp]
  have ht0:9*s/10≤s:=by linarith only [sp]
  have z:=Reset.probabilities B f w 1
  have q:=Reset.probabilities B f w 0
  have r:=Reset.probabilities B f w 2
  have eq:=(dynamics B f w).1
  have tick:=upper (w:=w) bp.le dp pitch.1
  have at_edge (raw:u f w B≤s):=
    flip bp s16 dp du edge theta.1 theta.2 r.1 (show B*weights B f w 2≤1 by
      have c:=quiet C b ht (raw.trans hi) en
      have bb:1≤B:=by linarith only [b]
      have h:B≤B^32:=by simpa only [pow_one] using pow_le_pow_right₀ bb (show 1≤32 by decide)
      have z:weights B f w 2≤1/B:=c.trans (one_div_le_one_div_of_le bp h)
      nlinarith only [(le_div_iff₀ bp).mp z])
      q.1 z.1 tick (X:=u f v B)
  constructor
  · intro raw
    obtain ⟨gain,bal⟩:=gate bp base edge room small ht0
    have p:=pair f w B
    rw [raw,neg_mul_neg] at p
    apply (at_edge (raw.le.trans (by linarith only [sp]))).2
    · rwa [raw] at eq
    · rw [p.1,p.2];exact bal
    · rw [p.1];exact gain
  · intro raw
    obtain ⟨gain,bal⟩:=gate bp base edge room ht0 small
    have p:=pair f w B
    rw [raw,neg_mul] at p
    apply (at_edge raw.le).1
    · rwa [raw] at eq
    · rw [p.1,p.2];exact bal
    · rw [p.2];exact gain

end LogisticUniformCollision.Balanced.Wide.Variable
