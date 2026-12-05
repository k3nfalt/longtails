import LongTails.Proofs.SeparableLogisticFifthFrame

namespace LongTails.Proofs.SeparableLogisticFifthContacts

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma read (W V Z x y : E) {h k d e κ β : ℝ} (hp : 2≤h) (kp : 2≤k)
    (dn : 0≤d) (en : 0≤e) (kn : 0≤κ) (_bn : 0≤β)
    (wx : 0≤⟪W,x⟫) (wy : 0≤⟪W,y⟫) (wz : 0≤⟪W,Z⟫)
    (hpx : 0≤⟪h • W+V,x⟫) (hpy : 0≤⟪h • W+V,y⟫) (hpz : 0≤⟪h • W+V,Z⟫)
    (hqx : 0≤⟪k • (h • W+V)+Z,x⟫) (hqy : 0≤⟪k • (h • W+V)+Z,y⟫)
    (dv : 1-‖V‖^2≤2*d) (dz : 1-‖Z‖^2≤2*d) (bnd : β≤d)
    (priceW : h*(⟪W,Z⟫+⟪W,x+y⟫)≤d) (priceP : k*⟪h • W+V,x+y⟫≤d)
    (first : 2*⟪W,V⟫≤(1-‖V‖^2)/2+e)
    (second : 2*⟪h • W+V,Z⟫≤(1-‖Z‖^2)/2+e)
    (last : ⟪k • (h • W+V)+Z,x+y⟫≤e+β/2) (wl : -β≤⟪x,y⟫) (wu : ⟪x,y⟫≤κ) :
    let a:=d+e+κ
    ⟪W,V⟫≤a ∧ ⟪W,Z⟫≤a ∧ ⟪W,x⟫≤a ∧ ⟪W,y⟫≤a ∧
      |⟪V,Z⟫|≤a ∧ |⟪V,x⟫|≤a ∧ |⟪V,y⟫|≤a ∧ |⟪Z,x⟫|≤a ∧ |⟪Z,y⟫|≤a ∧ |⟪x,y⟫|≤a := by
  intro a
  let P:=h • W+V
  let Q:=k • P+Z
  change 0≤⟪P,x⟫ at hpx
  change 0≤⟪P,y⟫ at hpy
  change 0≤⟪P,Z⟫ at hpz
  change 0≤⟪Q,x⟫ at hqx
  change 0≤⟪Q,y⟫ at hqy
  change k*⟪P,x+y⟫≤d at priceP
  change ⟪Q,x+y⟫≤_ at last
  change 2*⟪P,Z⟫≤_ at second
  simp only [inner_add_right,mul_add] at priceW priceP last
  have ip (u : E) : ⟪P,u⟫=h*⟪W,u⟫+⟪V,u⟫ := by simp only [P,inner_add_left,real_inner_smul_left]
  have iq (u : E) : ⟪Q,u⟫=k*⟪P,u⟫+⟪Z,u⟫ := by simp only [Q,inner_add_left,real_inner_smul_left]
  have cx:=mul_le_mul_of_nonneg_right hp wx
  have cy:=mul_le_mul_of_nonneg_right hp wy
  have cz:=mul_le_mul_of_nonneg_right hp wz
  have px:=mul_le_mul_of_nonneg_right kp hpx
  have py:=mul_le_mul_of_nonneg_right kp hpy
  dsimp only [a]
  simp only [abs_le]
  repeat' apply And.intro
  all_goals linarith only [first,second,last,wl,wu,dv,dz,bnd,priceW,priceP,dn,en,kn,
    cx,cy,cz,px,py,wx,wy,wz,hpx,hpy,hpz,hqx,hqy,ip Z,ip x,ip y,iq x,iq y]

end LongTails.Proofs.SeparableLogisticFifthContacts
