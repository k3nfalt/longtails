import LongTails.Proofs.SeparableLogisticRelay.WideThermalState

namespace LogisticUniformCollision.Balanced.Wide

open Real Replay

lemma slow {B:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (pitch:f.k=4)
    (dp:0≤f.δ) (du:f.δ≤1/100) (theta:0≤f.θ) (band:1000*(B*f.δ)≤log B)
    (raw:|u f w B|≤width B (y f w B))
    (out:|u f (realStep B f w) B|≤width B (y f (realStep B f w) B)):
    1+excess B (y f (realStep B f w) B)≤(1+50*f.δ)*(1+excess B (y f w B)):=by
  let x:=u f w B;let Y:=y f w B;let g:=weights B f w
  let β:=B*f.δ
  let v:=realStep B f w
  have bp:0<B:=by linarith only [b]
  have ht:0≤β:=mul_nonneg bp.le dp
  obtain ⟨move,tick⟩:=dynamics (B:=B) (w:=w) pitch
  have a:g 0=R (exp Y) x:=(pair f w B).1
  have d:g 1=R (exp Y) (-f.a*x):=(pair f w B).2
  have r:=Reset.probabilities B f w 2
  have energy:y f v B≤Y+f.δ*(B*g 1):=by
    change y f v B=Y+β*(g 1-4*g 2) at tick
    have n:=mul_nonneg ht r.1
    change 0≤B*f.δ*g 2 at n;dsimp only [β] at tick
    nlinarith only [tick,n]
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
  have lg:100≤log B:=by
    have h:=log_le_log (by norm_num:(0:ℝ)<10^50) b
    rw [log_pow,Nat.cast_ofNat] at h
    have l:2≤log 10:=(le_log_iff_exp_le (by norm_num)).mpr (by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add];nlinarith only [mul_self_le_mul_self (exp_pos _).le exp_one_lt_three.le])
    linarith only [h,l]
  have big:β*exp 16≤exp (log B/2):=by
    have q:β≤exp (log B/2-16):=by
      dsimp only [β];linarith only [band,lg,add_one_le_exp (log B/2-16)]
    have k:=mul_le_mul_of_nonneg_right q (exp_pos 16).le
    rwa [←exp_add,sub_add_cancel] at k
  have up:=below (B:=B) bp ht (Reset.probabilities B f w 1).2 y0 (by dsimp only [β];linarith only [band,lg]) big weak
  have v0:excess B (y f v B)=0:=by apply max_eq_left;dsimp only [β] at up;nlinarith only [up,energy]
  change 1+excess B (y f v B)≤(1+50*f.δ)*(1+excess B Y)
  rw [v0,z];linarith only [dp]

lemma odds_gain {B:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (pitch:f.k=4) (ht:1/8≤w.h)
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
  have m:=mul_le_mul_of_nonneg_left (show 1/10^9≤A*(q 1-4*q 2) by nlinarith only [lo,up]) (mul_nonneg bp.le dp)
  have e:=add_one_le_exp (β*(q 1-4*q 2))
  have eu:U f (realStep B f w) B=A*exp (β*(q 1-4*q 2)):=by
    change exp (y f (realStep B f w) B)=_;rw [(dynamics (B:=B) (w:=w) pitch).2,exp_add];rfl
  rw [eu];change _≤A*exp (β*(q 1-4*q 2))-A
  change β*(1/10^9)≤β*(A*(q 1-4*q 2)) at m
  change β/10^9≤_;nlinarith only [mul_le_mul_of_nonneg_left e Ax.le,m]

end LogisticUniformCollision.Balanced.Wide
