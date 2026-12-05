import LongTails.Proofs.SeparableLogisticFourthPrice

namespace LongTails.Proofs.SeparableLogisticFourthSupport

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma separate (x y z : E) (hy : ‖y‖≤1) (hz : ‖z‖≤1) :
    -(3-‖x+(y+z)‖^2+(1-‖x‖^2))/2 ≤ ⟪x+(y+z),x⟫ := by
  have h : ‖y+z‖≤2 := (norm_add_le _ _).trans (by linarith only [hy,hz])
  have s:=pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_add_sq_real,inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm (y+z) x]
  linarith only [s]

lemma credit (x y z : E) {α β ρ K : ℝ} (ap : 1/2≤α) (bp : 1/2≤β) (rp : 1/2≤ρ)
    (weights : α+β+ρ≤2) (kn : 0≤K)
    (sx : -K≤⟪x+y+z,x⟫) (sy : -K≤⟪x+y+z,y⟫) (sz : -K≤⟪x+y+z,z⟫) :
    ‖x+y+z‖^2/4-K/2≤‖α • x+β • y+ρ • z‖^2 := by
  let v:=(α-1/2) • x+(β-1/2) • y+(ρ-1/2) • z
  have split : α • x+β • y+ρ • z=(1/2:ℝ) • (x+y+z)+v := by dsimp only [v];module
  have dot : -K/2≤⟪x+y+z,v⟫ := by
    simp only [v,inner_add_right,real_inner_smul_right]
    nlinarith only [mul_le_mul_of_nonneg_left sx (sub_nonneg.mpr ap),
      mul_le_mul_of_nonneg_left sy (sub_nonneg.mpr bp),mul_le_mul_of_nonneg_left sz (sub_nonneg.mpr rp),
      mul_le_mul_of_nonneg_right weights kn]
  rw [split,norm_add_sq_real ((1/2:ℝ) • (x+y+z)) v,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),real_inner_smul_left]
  nlinarith only [dot,sq_nonneg ‖v‖]

lemma reserve (x y z w : E) {α β ρ l D τ O : ℝ} (ap : 1/2≤α) (bp : 1/2≤β) (rp : 1/2≤ρ)
    (weights : α+β+ρ≤2) (lp : 1000≤l) (tn : 0≤τ) (fee : D=3-‖x+y+z‖^2)
    (kn : 0≤D+10*τ) (support : ‖x+y+z‖^2/4-2*(D+10*τ)≤‖α • x+β • y+ρ • z‖^2)
    (margins : ⟪w,x⟫+⟪w,y⟫+⟪w,z⟫≤100*(D+10*τ)+20*τ)
    (fx : 0≤⟪w,x⟫) (fy : 0≤⟪w,y⟫) (fz : 0≤⟪w,z⟫)
    (other : ‖w-(α • x+β • y+ρ • z)‖^2≤O) :
    ‖w+l • (x+y+z)‖^2+(l^2/2)*(D+10*τ)≤O+3*(l^2-1/4)+20*l^2*τ := by
  have aa : α≤2 := by linarith only [weights,bp,rp]
  have bb : β≤2 := by linarith only [weights,ap,rp]
  have cc : ρ≤2 := by linarith only [weights,bp,ap]
  have px:=mul_le_mul_of_nonneg_right aa fx
  have py:=mul_le_mul_of_nonneg_right bb fy
  have pz:=mul_le_mul_of_nonneg_right cc fz
  have ln : 0≤l := by linarith only [lp]
  have high:=mul_le_mul_of_nonneg_left margins ln
  have stiff:=mul_nonneg (show 0≤l^2/2-201*l-405 by nlinarith only [lp,sq_nonneg (l-1000)]) kn
  have thermal:=mul_nonneg (show 0≤10*l^2-40*l-80 by nlinarith only [lp,sq_nonneg (l-1000)]) tn
  rw [norm_sub_sq_real] at other
  simp only [inner_add_right,real_inner_smul_right] at other
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg ln]
  simp only [inner_add_right,real_inner_smul_right]
  rw [show ‖x+y+z‖^2=3-D by linarith only [fee]] at support
  rw [mul_pow,show ‖x+y+z‖^2=3-D by linarith only [fee]]
  nlinarith only [other,support,px,py,pz,margins,high,stiff,thermal,
    mul_nonneg ln kn,kn,tn,fee]

lemma scale {n k : ℝ} (np : 0<n) (kp : 3<k^2) :
    let l:=(k^2-3)/(2*n)
    (n/2+3*l)^2=(3+n^2/(k^2-3))*((k^2-3)/4+3*l^2) := by
  intro l
  dsimp only [l]
  field_simp [np.ne',ne_of_gt (sub_pos.mpr kp)]
  ring

end LongTails.Proofs.SeparableLogisticFourthSupport
