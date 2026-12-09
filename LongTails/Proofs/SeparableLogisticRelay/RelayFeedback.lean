import Mathlib.Tactic
namespace LogisticUniformRelay
open Set
lemma high_dose {p v b d W a x e:ℝ}
    (prob:p∈Icc (0:ℝ) 1) (third:v∈Icc (0:ℝ) 1)
    (a0:a∈Icc (99999/100000:ℝ) 1) (b0:b∈Icc (74999/100000:ℝ) (75001/100000))
    (d0:d∈Icc (74999/100000:ℝ) (75001/100000))
    (w0:W∈Icc (187/1000:ℝ) (188/1000))
    (middle:|W-b+d*p|≤1/10000)
    (output:|2*a-1-p-d*v|≤1/10000)
    (dose:x=1+p-4*v+e) (error:|e|≤1/1000) :
    p∈Icc (748/1000:ℝ) (752/1000) ∧ v∈Icc (330/1000:ℝ) (337/1000) ∧
    x∈Icc (398/1000:ℝ) (435/1000) :=by
  have dp:=mul_le_mul_of_nonneg_right d0.1 prob.1
  have dq:=mul_le_mul_of_nonneg_right d0.2 prob.1
  have dv:=mul_le_mul_of_nonneg_right d0.1 third.1
  have dw:=mul_le_mul_of_nonneg_right d0.2 third.1
  obtain ⟨m1,m2⟩:=abs_le.mp middle
  obtain ⟨o1,o2⟩:=abs_le.mp output
  obtain ⟨e1,e2⟩:=abs_le.mp error
  have pp:p∈Icc (748/1000:ℝ) (752/1000):=by constructor <;> linarith only [m1,m2,dp,dq,w0.1,w0.2,b0.1,b0.2]
  have vv:v∈Icc (330/1000:ℝ) (337/1000):=by constructor <;> linarith only [o1,o2,dv,dw,pp.1,pp.2,a0.1,a0.2]
  refine ⟨pp,vv,?_⟩
  constructor <;> linarith only [pp.1,pp.2,vv.1,vv.2,dose,e1,e2]
lemma low_dose {p v d a x e:ℝ}
    (third:v∈Icc (99999/100000:ℝ) 1)
    (a0:a∈Icc (99999/100000:ℝ) 1) (d0:d∈Icc (74999/100000:ℝ) (75001/100000))
    (output:|2*a-1-p-d*v|≤1/10000) (dose:x=1+p-4*v+e) (error:|e|≤1/1000):
    x∈Icc (-(2752/1000):ℝ) (-(2748/1000)):=by
  have dp:=mul_le_mul d0.1 third.1 (by norm_num : (0:ℝ)≤99999/100000) (by linarith only [d0.1]:0≤d)
  have dq:=mul_le_mul d0.2 third.2 (by linarith only [third.1]:0≤v) (by norm_num : (0:ℝ)≤75001/100000)
  obtain ⟨o1,o2⟩:=abs_le.mp output;obtain ⟨e1,e2⟩:=abs_le.mp error
  constructor <;> nlinarith only [dp,dq,third.1,third.2,a0.1,a0.2,o1,o2,dose,e1,e2]
lemma ten {p n:ℝ} (P:p∈Icc (398/1000:ℝ) (435/1000)) (N:n∈Icc (-(2752/1000):ℝ) (-(2748/1000))):
    (8/10:ℝ)≤9*p+n ∧ 8*p+2*n≤ -(19/10:ℝ) :=by constructor <;> linarith only [P.1,P.2,N.1,N.2]
end LogisticUniformRelay
