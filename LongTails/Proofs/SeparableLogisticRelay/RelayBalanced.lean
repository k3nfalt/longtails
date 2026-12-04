import LongTails.Proofs.SeparableLogisticRelay.CollisionReady
import LongTails.Proofs.SeparableLogisticRelay.RelayWork
namespace LogisticUniformCollision
namespace Balanced
open Replay Real Set
def u (_f:Frame) (w:State) (B:ℝ):=B*w.lam
def y (_f:Frame) (w:State) (B:ℝ):=B*w.E
noncomputable def U (f:Frame) (w:State) (B:ℝ):=Real.exp (y f w B)
noncomputable def R (U z:ℝ):=1/(1+U*Real.exp z)
lemma pair (f:Frame) (w:State) (B:ℝ):
    weights B f w 0=R (U f w B) (u f w B) ∧ weights B f w 1=R (U f w B) (-f.a*u f w B) :=by
  change Real.sigmoid (-(B*w.first))=_ ∧ Real.sigmoid (-(B*w.second f))=_
  simp only [Real.sigmoid_def,neg_neg,State.first,State.second,R,U,y,u,one_div]
  rw [show B*(w.lam+w.E)=B*w.E+B*w.lam by ring,show B*(-f.a*w.lam+w.E)=B*w.E+ -f.a*(B*w.lam) by ring,Real.exp_add,Real.exp_add]
  exact ⟨rfl,rfl⟩
lemma odds (U r:ℝ) (_up:0≤U) (ur:r∈Icc (-1:ℝ) 1):Real.exp r∈Icc (1/4:ℝ) 4 :=by
  have e0:=Real.exp_le_exp.mpr ur.1;have e1:=Real.exp_le_exp.mpr ur.2
  rw [Real.exp_neg] at e0
  have lo:1/4≤(Real.exp 1)⁻¹:=by rw [←one_div,div_le_div_iff₀ (by norm_num) (Real.exp_pos _)];linarith only [Real.exp_one_lt_three]
  exact ⟨lo.trans e0,by linarith only [e1,Real.exp_one_lt_three]⟩
lemma gate {U v w B:ℝ} (up:0<U) (b:100≤B) (min:100≤B*U) (max:100*U≤B)
    (v0:v∈Icc (-1:ℝ) 1) (w0:w∈Icc (-1:ℝ) 1) (gap:1≤Real.exp v-Real.exp w) :
    4≤B*(R U w-R U v) :=by
  let d:= (1+U*Real.exp v)*(1+U*Real.exp w)
  have pv:=Real.exp_pos v;have pw:=Real.exp_pos w
  have dp:0<d:=by dsimp [d];positivity
  have eq:(R U w-R U v)*d=U*(Real.exp v-Real.exp w):=by
    dsimp [R,d];field_simp [show 1+U*Real.exp v≠0 by positivity,show 1+U*Real.exp w≠0 by positivity];ring
  have ev:Real.exp v≤3:= (Real.exp_le_exp.mpr v0.2).trans Real.exp_one_lt_three.le
  have ew:Real.exp w≤3:= (Real.exp_le_exp.mpr w0.2).trans Real.exp_one_lt_three.le
  have dv:1+U*Real.exp v≤1+3*U:=by nlinarith only [mul_le_mul_of_nonneg_left ev up.le]
  have dw:1+U*Real.exp w≤1+3*U:=by nlinarith only [mul_le_mul_of_nonneg_left ew up.le]
  have d0:d≤(1+3*U)^2:=by dsimp [d];rw [pow_two];apply mul_le_mul dv dw (by positivity) (by positivity)
  have lb:4*d≤B*U:=by
    by_cases h:U≤1
    · have ub:1+3*U≤4:=by linarith only [h]
      nlinarith only [d0,mul_self_le_mul_self (by positivity) ub,min]
    · have ub:1+3*U≤4*U:=by linarith only [le_of_not_ge h]
      nlinarith only [d0,mul_self_le_mul_self (by positivity) ub,mul_le_mul_of_nonneg_right max up.le,sq_nonneg U]
  apply (mul_le_mul_iff_left₀ dp).mp
  nlinarith only [lb,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gap up.le) (by linarith only [b]:0≤B),congrArg (fun x:ℝ=>B*x) eq]
lemma transverse {B:ℝ} {f:Frame} {p:State} (C:Coeff f) (th:f.θ∈Icc (0:ℝ) 1) (b:100≤B)
    (lo:100≤B*U f p B) (hi:100*U f p B≤B) (cold:B*weights B f p 2≤1):
    (u f p B=1 → u f (realStep B f p) B≤ -1) ∧ (u f p B= -1 → 1≤u f (realStep B f p) B) :=by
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
    have g:=gate vp b lo hi (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1) neg (by linarith only [Real.exp_one_gt_two,small])
    change _≤B*(R V (-f.a)-R V 1) at g
    change _+B*(R V 1-R V (-f.a))-_≤_
    nlinarith only [g,rpos]
  · intro h;rw [h,neg_mul_neg,mul_one]
    have small:=Real.exp_le_one_iff.mpr (by norm_num : -(1:ℝ)≤0)
    have g:=gate vp b lo hi op (by norm_num : (-1:ℝ)∈Icc (-1:ℝ) 1) (by linarith only [expa,small])
    change _≤B*(R V (-1)-R V f.a) at g
    change _≤ -1+B*(R V (-1)-R V f.a)-_
    nlinarith only [g,rup]
end Balanced
end LogisticUniformCollision
