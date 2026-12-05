import LongTails.Proofs.SeparableLogisticFourthFrame

namespace LongTails.Proofs.SeparableLogisticFifthFrame

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma energy (W V Z x y : E) {h k b e κ β : ℝ} (bn : 0≤b) (bu : b≤1) (en : 0≤e)
    (first : 2*⟪W,V⟫≤(1-‖V‖^2)/2+e)
    (second : 2*⟪h • W+V,Z⟫≤(1-‖Z‖^2)/2+e)
    (last : ⟪k • (h • W+V)+Z,x+y⟫≤e+β/2) (weak : ⟪x,y⟫≤κ-β) :
    b^2*(1-‖W‖^2)+(1-b/2)*(1-‖V‖^2)+(1-‖Z‖^2)/2+
      (1-‖x‖^2)+(1-‖y‖^2)+β+2*(h-b)*(⟪W,Z⟫+⟪W,x+y⟫)+2*(k-1)*⟪h • W+V,x+y⟫≤
      b^2+4-‖b • W+V+Z+(x+y)‖^2+4*e+2*κ := by
  have f:=mul_le_mul_of_nonneg_left first bn
  simp only [norm_add_sq_real,inner_add_left,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,inner_add_right] at last second ⊢
  nlinarith only [f,second,last,weak,mul_le_mul_of_nonneg_right bu en]

lemma nonneg_costs (W V Z x y : E) {h k e κ β d : ℝ} (hh : 2≤h) (hk : 2≤k)
    (en : 0≤e) (wz : 0≤⟪W,Z⟫) (wt : 0≤⟪W,x+y⟫)
    (pt : 0≤⟪h • W+V,x+y⟫)
    (first : 2*⟪W,V⟫≤(1-‖V‖^2)/2+e)
    (second : 2*⟪h • W+V,Z⟫≤(1-‖Z‖^2)/2+e)
    (last : ⟪k • (h • W+V)+Z,x+y⟫≤e+β/2) (weak : ⟪x,y⟫≤κ-β)
    (price : 5-‖W+V+Z+(x+y)‖^2+4*e+2*κ≤d) :
    (1-‖W‖^2)+(1-‖V‖^2)/2+(1-‖Z‖^2)/2+(1-‖x‖^2)+(1-‖y‖^2)+β+
      h*(⟪W,Z⟫+⟪W,x+y⟫)+k*⟪h • W+V,x+y⟫≤d := by
  have z:=energy W V Z x y (h:=h) (k:=k) (b:=1) (by norm_num) le_rfl en first second last weak
  rw [one_smul] at z
  nlinarith only [z,price,mul_le_mul_of_nonneg_right hh (add_nonneg wz wt),mul_le_mul_of_nonneg_right hk pt]

lemma measured (W V Z x y : E) {h k e κ β : ℝ} (hk : 2≤k) (en : 0≤e)
    (pt : 0≤⟪h • W+V,x+y⟫) (first : 2*⟪W,V⟫≤(1-‖V‖^2)/2+e)
    (second : 2*⟪h • W+V,Z⟫≤(1-‖Z‖^2)/2+e)
    (last : ⟪k • (h • W+V)+Z,x+y⟫≤e+β/2) (weak : ⟪x,y⟫≤κ-β) :
    (1-‖V‖^2)+(1-‖Z‖^2)/2+(1-‖x‖^2)+(1-‖y‖^2)+β+
      2*h*(⟪W,Z⟫+⟪W,x+y⟫)+k*⟪h • W+V,x+y⟫≤4-‖V+Z+(x+y)‖^2+4*e+2*κ := by
  have z:=energy W V Z x y (h:=h) (k:=k) (b:=0) le_rfl (by norm_num) en first second last weak
  rw [zero_smul,zero_add] at z
  nlinarith only [z,mul_le_mul_of_nonneg_right hk pt]

end LongTails.Proofs.SeparableLogisticFifthFrame
