import LongTails.Proofs.SeparableLogisticRelay.CollisionMap
import Mathlib.Tactic
namespace LogisticUniformCollision.Adjustable
open Real Set
noncomputable def drift (f:Frame):=f.s+f.K*(f.k-1)*f.δ
noncomputable def location (f:Frame) (q l:ℝ):State:=⟨l,-(f.k-1)*f.δ*q,f.s*q⟩
lemma reserves {f:Frame} {M t z l:ℝ} (th:f.θ=3/4) (kr:f.k∈Icc (5/4:ℝ) (13/10))
    (dp:0≤f.δ) (du:f.δ≤1/1000) (sp:0≤f.s)
    (zp:0≤t) (last:t≤M) (touch:M*drift f-f.b/8=z) (tap:|z|≤f.δ)
    (sites:l≤ -1/8 ∨ 3/8≤l ∨ l=1/8 ∧ t+4≤M):
    let v:=location f t l
    (l<0 ∧ v.first≤ -(1/20) ∧ 1/20≤v.second f ∧ 1/20≤v.third f) ∨
      (0<l ∧ 1/20≤v.first ∧ v.second f≤ -(1/20) ∧ v.third f≤ -f.δ):=by
  intro v
  have a:f.a∈Icc (99/100:ℝ) 1:=by change 99/100≤1-f.δ ∧ 1-f.δ≤1;constructor <;> linarith only [dp,du]
  have K:f.K∈Icc (3:ℝ) 4:=by change _≤f.θ+2*f.k ∧ f.θ+2*f.k≤_;constructor <;> linarith only [th,kr.1,kr.2]
  have b:f.b∈Icc (3/4:ℝ) (4/5):=by
    change _≤f.θ+f.k*f.δ ∧ f.θ+f.k*f.δ≤_
    constructor <;> nlinarith only [th,mul_nonneg (by linarith only [kr.1] : 0≤f.k) dp,mul_le_mul kr.2 du dp (by norm_num)]
  have vq:0≤(f.k-1)*f.δ*t:=by positivity [sub_nonneg.mpr (show 1≤f.k by linarith only [kr.1])]
  have co:3/4≤f.K*(f.k-1):=by nlinarith only [mul_le_mul K.1 (show 1/4≤f.k-1 by linarith only [kr.1]) (by norm_num) (by linarith only [K.1] :0≤f.K)]
  have driftLo:(3/4)*f.δ≤drift f:=by dsimp only [drift];nlinarith only [mul_le_mul_of_nonneg_right co dp,sp]
  have dn:0≤drift f:=by linarith only [dp,driftLo]
  have endcap:t*drift f≤z+f.b/8:=by linarith only [mul_le_mul_of_nonneg_right last dn,touch]
  have bound:(f.k-1)*f.δ*t≤1/25:=by
    dsimp only [drift] at endcap
    nlinarith only [endcap,mul_nonneg sp zp,mul_le_mul_of_nonneg_right K.1 vq,(abs_le.mp tap).2,du,b.2]
  have sc:v.third f=t*drift f-f.b*l:=by dsimp only [v,location,State.third,drift];ring
  have first:v.first=l-(f.k-1)*f.δ*t:=by dsimp only [v,location,State.first];ring
  have second:v.second f= -f.a*l-(f.k-1)*f.δ*t:=by dsimp only [v,location,State.second];ring
  rcases sites with neg|pos|⟨eq,early⟩
  · left;rw [sc,first,second]
    refine ⟨by linarith only [neg],by linarith only [neg,vq],?_,?_⟩
    · nlinarith only [mul_le_mul a.1 (neg_le_neg neg) (by norm_num) (by linarith only [a.1] : 0≤f.a),bound]
    · nlinarith only [mul_nonneg zp dn,mul_le_mul b.1 (neg_le_neg neg) (by norm_num) (by linarith only [b.1] : 0≤f.b)]
  · right;rw [sc,first,second]
    refine ⟨by linarith only [pos],by linarith only [pos,bound],?_,?_⟩
    · nlinarith only [mul_le_mul a.1 pos (by norm_num) (by linarith only [a.1] : 0≤f.a),vq]
    · nlinarith only [endcap,mul_le_mul_of_nonneg_left pos (by linarith only [b.1] : 0≤f.b),(abs_le.mp tap).2,b.1,du]
  · right;rw [sc,first,second,eq]
    refine ⟨by norm_num,by linarith only [bound],by linarith only [a.1,vq],?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right early dn,touch,driftLo,(abs_le.mp tap).2,dp]
end LogisticUniformCollision.Adjustable
