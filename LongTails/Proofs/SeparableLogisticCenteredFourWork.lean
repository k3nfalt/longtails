import LongTails.Proofs.SeparableLogisticFirstFaceSmallGeometry

namespace LongTails.Proofs.SeparableLogisticCenteredFourWork

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma work (x y v : E) {a b m N : ℝ} (an : 0≤a) (bn : 0≤b) (au : a≤1) (bu : b≤1)
    (mn : 0≤m) (mu : m≤N) (vn : ‖v‖≤m) (weak : -(3/5:ℝ)≤⟪x,y⟫)
    (left : -4*m/5≤⟪v,x+y⟫) (right : ⟪v,x+y⟫≤3*m/2) (gap : |⟪v,x-y⟫|≤9*m/5) :
    let d:=a • x+b • y+v
    ‖d‖^2-⟪d,x+y⟫≤(N+4/5)*(a+b+m) := by
  intro d
  have vv : ‖v‖^2≤N*m := by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) vn 2,mul_le_mul_of_nonneg_right mu mn]
  let F:=fun (a b : ℝ)=>‖v‖^2+(2*a*b-a-b)*⟪x,y⟫+(2*a-1)*⟪v,x⟫+(2*b-1)*⟪v,y⟫-(N+4/5)*(a+b+m)
  have c00 : F 0 0≤0 := by rw [inner_add_right] at left;dsimp only [F];linarith only [left,vv,mn]
  have c11 : F 1 1≤0 := by rw [inner_add_right] at right;dsimp only [F];linarith only [right,vv,mu,mn]
  rw [inner_sub_right] at gap
  have c10 : F 1 0≤0 := by dsimp only [F];linarith only [vv,(abs_le.mp gap).2,weak,mu]
  have c01 : F 0 1≤0 := by dsimp only [F];linarith only [vv,(abs_le.mp gap).1,weak,mu]
  have interp : F a b=(1-a)*(1-b)*F 0 0+(1-a)*b*F 0 1+a*(1-b)*F 1 0+a*b*F 1 1 := by dsimp only [F];ring
  have bound : F a b≤0 := by
    rw [interp]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr bu)) c00,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr au) bn) c01,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg an (sub_nonneg.mpr bu)) c10,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg an bn) c11]
  have aa:=mul_nonpos_of_nonneg_of_nonpos (mul_nonneg an (sq_nonneg ‖x‖)) (sub_nonpos.mpr au)
  have bb:=mul_nonpos_of_nonneg_of_nonpos (mul_nonneg bn (sq_nonneg ‖y‖)) (sub_nonpos.mpr bu)
  dsimp only [F] at bound
  dsimp only [d]
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg an,abs_of_nonneg bn,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    show ⟪x,v⟫=⟪v,x⟫ from real_inner_comm _ _,show ⟪y,v⟫=⟪v,y⟫ from real_inner_comm _ _,
    show ⟪y,x⟫=⟪x,y⟫ from real_inner_comm _ _]
  nlinarith only [bound,aa,bb]

lemma prices (x y z u : E) {g : ℝ} (gp : 0≤g) (gs : 1/5≤g^2) (hu : ‖u‖=1)
    (hx : ‖x‖≤1) (hy : ‖y‖≤1) (hz : ‖z‖≤1) (sx : g≤⟪u,x⟫) (sy : g≤⟪u,y⟫)
    (sz : g≤⟪u,z⟫) (weak : ⟪x,y⟫≤1/65536) :
    -(3/5:ℝ)≤⟪x,y⟫ ∧ -(4/5:ℝ)≤⟪z,x+y⟫ ∧ ⟪z,x+y⟫≤3/2 ∧ |⟪z,x-y⟫|≤9/5 := by
  have sg (w:E) {h:ℝ} (hp:0≤h) (p:h≤⟪u,w⟫) := pow_le_pow_left₀ hp (p.trans (by simpa only [hu,one_mul] using real_inner_le_norm u w)) 2
  have norm1 (w:E) (lim:‖w‖≤1) : ‖w‖^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) lim 2
  have price:=sg (x+y) (show 0≤2*g by positivity) (by rw [inner_add_right];linarith only [sx,sy])
  have mixed:=sg ((x+y)+(2:ℝ) • z) (show 0≤4*g by positivity) (by simp only [inner_add_right,real_inner_smul_right];linarith only [sx,sy,sz])
  rw [norm_add_sq_real] at price
  have lo : -(3/5:ℝ)≤⟪x,y⟫ := by nlinarith only [price,gs,norm1 x hx,norm1 y hy]
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0<(2:ℝ)),real_inner_smul_right,real_inner_comm z (x+y),norm_add_sq_real] at mixed
  have plus : ‖x+y‖≤3/2 := by
    have h:=norm_add_sq_real x y
    nlinarith only [h,weak,norm1 x hx,norm1 y hy,sq_nonneg (‖x+y‖-3/2)]
  have minus : ‖x-y‖≤9/5 := by
    have h:=norm_sub_sq_real x y
    by_contra! bad
    nlinarith only [h,lo,norm1 x hx,norm1 y hy,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤9/5) bad]
  exact ⟨lo,by nlinarith only [mixed,gs,norm1 x hx,norm1 y hy,norm1 z hz,weak],
    (real_inner_le_norm z _).trans ((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (by simpa only [one_mul] using plus)),
    (abs_real_inner_le_norm z _).trans ((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (by simpa only [one_mul] using minus))⟩

end LongTails.Proofs.SeparableLogisticCenteredFourWork
