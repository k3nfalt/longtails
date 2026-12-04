import LongTails.Proofs.SeparableLogisticCriticalGeometry

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCornerGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Cone (x y z : E) (c : ℝ) : Prop :=
  ∀ u v w : ℝ, 0≤u → 0≤v → 0≤w → (u+v+w)^2≤c*‖u • x+v • y+w • z‖^2

lemma squared (x y z : E) (a b : ℝ) :
    ‖z+a • x+b • y‖^2 = ‖z‖^2-a^2*‖x‖^2-b^2*‖y‖^2-2*a*b*⟪x,y⟫+
      2*a*⟪z+a • x+b • y,x⟫+2*b*⟪z+a • x+b • y,y⟫ := by
  simp only [norm_add_sq_real,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [show ⟪y,x⟫=⟪x,y⟫ from real_inner_comm _ _]
  ring

lemma mass (x y z : E) {a b c τ : ℝ} (ha : 0≤a) (hb : 0≤b) (_hτ : 0≤τ) (he : τ≤1/1000)
    (hc : 0≤c) (hc' : c≤17/2) (hC : Cone x y z c) (hz : ‖z‖≤1)
    (hx' : ⟪z+a • x+b • y,x⟫≤4*τ) (hy' : ⟪z+a • x+b • y,y⟫≤4*τ) : a+b≤2 := by
  let W := z+a • x+b • y
  have heW : W=z+(a • x+b • y) := by dsimp [W]; abel
  have hdual : ‖W‖^2+‖a • x+b • y‖^2 = ‖z‖^2+2*a*⟪W,x⟫+2*b*⟪W,y⟫ := by
    rw [← show W-(a • x+b • y)=z from by rw [heW]; abel,norm_sub_sq_real]
    simp only [inner_add_right,real_inner_smul_right]
    ring
  have hnorm : ‖W‖^2≤1+8*(a+b)*τ := by
    change ⟪W,x⟫≤_ at hx'
    change ⟪W,y⟫≤_ at hy'
    nlinarith only [hdual,pow_le_pow_left₀ (norm_nonneg _) hz 2,sq_nonneg ‖a • x+b • y‖,
      mul_le_mul_of_nonneg_left hx' ha,mul_le_mul_of_nonneg_left hy' hb]
  have hlo := hC a b 1 ha hb zero_le_one
  rw [one_smul,add_comm (a • x+b • y) z,← heW] at hlo
  by_contra! h
  have hnorm₂ : ‖W‖^2≤1+8*(a+b)/1000 := by
    nlinarith only [hnorm,mul_le_mul_of_nonneg_left he (show 0≤a+b from add_nonneg ha hb)]
  nlinarith only [hlo,mul_le_mul hnorm₂ hc' hc (by positivity : 0≤1+8*(a+b)/1000),
    sq_nonneg (a+b-2),h]

lemma adjusted (x y z : E) {a b c τ : ℝ} (ha : 0≤a) (hb : 0≤b) (hS : a+b≤2)
    (hc : 0≤c) (hC : Cone x y z c) (hτ : 0≤τ) (hxy : ⟪x,y⟫≤τ)
    (hx' : ⟪z+a • x+b • y,x⟫≤4*τ) (hy' : ⟪z+a • x+b • y,y⟫≤4*τ) :
    let T := max 0 (-⟪x,y⟫)
    let D := ‖z‖^2-a^2*‖x‖^2-b^2*‖y‖^2+2*a*b*T+32*τ
    ∀ u v w : ℝ,0≤u → 0≤v → 0≤w → (u+v+(1+a+b)*w)^2≤
      c*((‖x‖^2+5*τ)*u^2+(‖y‖^2+5*τ)*v^2-2*T*u*v+D*w^2) := by
  let W := z+a • x+b • y
  let T := max 0 (-⟪x,y⟫)
  have h₁ : -T≤⟪x,y⟫ := by dsimp only [T]; linarith only [le_max_right 0 (-⟪x,y⟫)]
  have h₂ : ⟪x,y⟫≤ -T+τ := by
    dsimp only [T]
    rcases le_total 0 (-⟪x,y⟫) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hnorm : ‖W‖^2≤‖z‖^2-a^2*‖x‖^2-b^2*‖y‖^2+2*a*b*T+16*τ := by
    change ‖z+a • x+b • y‖^2≤_
    rw [squared]
    nlinarith only [mul_le_mul_of_nonneg_left hx' ha,mul_le_mul_of_nonneg_left hy' hb,
      mul_le_mul_of_nonneg_right hS hτ,mul_le_mul_of_nonneg_left h₁ (mul_nonneg ha hb)]
  dsimp only
  intro u v w hu hv hw
  have h := hC (u+w*a) (v+w*b) w (by positivity) (by positivity) hw
  have hvec : (u+w*a) • x+(v+w*b) • y+w • z = u • x+v • y+w • W := by
    simp only [W,smul_add,add_smul,smul_smul]; abel
  rw [hvec,show u+w*a+(v+w*b)+w=u+v+(1+a+b)*w by ring] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hc
  simp only [norm_add_sq_real,inner_add_left,real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  rw [show ⟪x,W⟫=⟪W,x⟫ from real_inner_comm _ _,show ⟪y,W⟫=⟪W,y⟫ from real_inner_comm _ _]
  change ⟪W,x⟫≤_ at hx'
  change ⟪W,y⟫≤_ at hy'
  dsimp only [T] at hnorm h₂
  nlinarith only [mul_le_mul_of_nonneg_right hnorm (sq_nonneg w),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hu hv),mul_le_mul_of_nonneg_left hx' (mul_nonneg hu hw),
    mul_le_mul_of_nonneg_left hy' (mul_nonneg hv hw),mul_nonneg hτ (sq_nonneg (u-v)),
    mul_nonneg hτ (sq_nonneg (u-w)),mul_nonneg hτ (sq_nonneg (v-w)),mul_nonneg hτ (sq_nonneg w)]

end LongTails.Proofs.SeparableLogisticCornerGeometry
