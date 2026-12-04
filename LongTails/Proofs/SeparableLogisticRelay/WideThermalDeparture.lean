import LongTails.Proofs.SeparableLogisticRelay.WideThermalState

namespace LogisticUniformCollision.Balanced.Wide

open Replay Real Set

lemma depart {B:ℝ} {f:Frame} {p:State} (C:Coeff f) (th:f.θ∈Icc (0:ℝ) 1) (b:1600≤B)
    (lo:1600≤B*U f p B) (hi:1600*U f p B≤B) (cold:B*weights B f p 2≤1):
    (u f p B=1 → u f (realStep B f p) B≤ -16) ∧ (u f p B= -1 → 16≤u f (realStep B f p) B) :=by
  let V:=U f p B
  have vp:0<V:=Real.exp_pos _
  obtain ⟨x,y⟩:=pair f p B
  have dp: (u f (realStep B f p) B)=u f p B+B*(weights B f p 0-weights B f p 1)-f.θ*(B*weights B f p 2):=by dsimp [u,realStep,State.add];ring
  have pp:0≤B*weights B f p 2:=mul_nonneg (by linarith only [b]) (Real.sigmoid_pos _).le
  have rpos:=mul_nonneg th.1 pp;have rup:=mul_le_mul th.2 cold pp zero_le_one
  rw [dp,x,y]
  have expa:2≤Real.exp f.a:=by
    have s:=Real.add_one_le_exp (f.a/2)
    have l:(149/100:ℝ)≤Real.exp (f.a/2):=by linarith only [s,C.aa.1]
    rw [show f.a=f.a/2+f.a/2 by ring,Real.exp_add]
    nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤149/100) l]
  have op:f.a∈Icc (-1:ℝ) 1:=⟨by linarith only [C.aa.1],C.aa.2⟩
  constructor
  · intro h;rw [h,mul_one]
    have neg:-f.a∈Icc (-1:ℝ) 1:=⟨by linarith only [op.2],by linarith only [op.1]⟩
    have small:=Real.exp_le_one_iff.mpr (show -f.a≤0 by linarith only [C.aa.1])
    have g:=Balanced.gate (B:=B/16) vp (by linarith only [b]) (by change 1600≤B*V at lo;nlinarith only [lo]) (by change 1600*V≤B at hi;linarith only [hi]) (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1) neg (by linarith only [Real.exp_one_gt_two,small])
    change _≤(B/16)*(R V (-f.a)-R V 1) at g
    change _+B*(R V 1-R V (-f.a))-_≤_
    nlinarith only [g,rpos]
  · intro h;rw [h,neg_mul_neg,mul_one]
    have small:=Real.exp_le_one_iff.mpr (by norm_num : -(1:ℝ)≤0)
    have g:=Balanced.gate (B:=B/16) vp (by linarith only [b]) (by change 1600≤B*V at lo;nlinarith only [lo]) (by change 1600*V≤B at hi;linarith only [hi]) op (by norm_num : (-1:ℝ)∈Icc (-1:ℝ) 1) (by linarith only [expa,small])
    change _≤(B/16)*(R V (-1)-R V f.a) at g
    change _≤ -1+B*(R V (-1)-R V f.a)-_
    nlinarith only [g,rup]

end LogisticUniformCollision.Balanced.Wide
