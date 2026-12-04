import LongTails.Proofs.SeparableLogisticCriticalGeometry

namespace LongTails.Proofs.SeparableLogisticFirstFaceBoundary

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma pair (x y : E) {α β : ℝ} (a : 1/2≤α) (b : 1/2≤β)
    (sx : 0≤⟪x+y,x⟫) (sy : 0≤⟪x+y,y⟫) :
    ‖x+y‖^2/4 ≤ ‖α • x+β • y‖^2 := by
  let v:=(α-1/2) • x+(β-1/2) • y
  have split : α • x+β • y=(1/2:ℝ) • (x+y)+v := by
    dsimp only [v];module
  have ip : 0≤⟪x+y,v⟫ := by
    simp only [v,inner_add_right,real_inner_smul_right]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr a) sx) (mul_nonneg (sub_nonneg.mpr b) sy)
  rw [split,norm_add_sq_real ((1/2:ℝ) • (x+y)) v,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),
    real_inner_smul_left];nlinarith only [ip,sq_nonneg ‖v‖]

lemma support (x y w : E) {α β l b ξ κ P : ℝ} (ap : 1/2≤α) (bp : 1/2≤β)
    (ab : α+β≤2) (lp : 8≤l) (bad : 0≤b) (tol : 0≤ξ)
    (sx : 0≤⟪x+y,x⟫) (sy : 0≤⟪x+y,y⟫)
    (xy : ‖x+y‖^2≤2-2*b+2*κ) (left : ⟪w,x⟫≤ξ+b) (right : ⟪w,y⟫≤ξ+b)
    (other : ‖w-(α • x+β • y)‖^2≤P) :
    ‖w+l • (x+y)‖^2≤P+2*(l^2-1/4)+(2*l^2-1/2)*κ+(4+4*l)*ξ := by
  have pp:=pair x y ap bp sx sy
  rw [norm_sub_sq_real,inner_add_right,real_inner_smul_right,real_inner_smul_right] at other
  have non : 0≤ξ+b := add_nonneg tol bad
  have debit:=calc
    α*⟪w,x⟫+β*⟪w,y⟫≤α*(ξ+b)+β*(ξ+b) :=
      add_le_add (mul_le_mul_of_nonneg_left left (by linarith only [ap])) (mul_le_mul_of_nonneg_left right (by linarith only [bp]))
    _ ≤ 2*(ξ+b) := by rw [←add_mul];exact mul_le_mul_of_nonneg_right ab non
  have lc : 0≤l^2-1/4 := by nlinarith only [lp,sq_nonneg (l-8)]
  have gain:=mul_le_mul_of_nonneg_left xy lc
  have lpos : 0≤l := by linarith only [lp]
  have excess:=mul_nonneg bad (show 0≤2*l^2-1/2-4*l-4 by nlinarith only [lp,sq_nonneg (l-8)])
  have touch:=mul_le_mul_of_nonneg_left (add_le_add left right) lpos
  rw [norm_add_sq_real,real_inner_smul_right,inner_add_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg lpos]
  nlinarith only [debit,other,pp,gain,excess,touch]

lemma scale {n k : ℝ} (np : 0<n) (kp : 2<k^2) :
    let l:=(k^2-2)/(2*n)
    (n/2+2*l)^2=(2+n^2/(k^2-2))*((k^2-2)/4+2*l^2) := by
  intro l;dsimp only [l]
  field_simp [np.ne',ne_of_gt (sub_pos.mpr kp)];ring

end LongTails.Proofs.SeparableLogisticFirstFaceBoundary
