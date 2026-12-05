import LongTails.Proofs.SeparableLogisticCornerData
import LongTails.Proofs.SeparableLogisticCriticalSegment

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCriticalRegion

open SeparableLogisticCornerBoxes SeparableLogisticCornerBounds SeparableLogisticCornerGeometry SeparableLogisticCornerData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Estimates (x y z : E) (a b q : ℝ) : Prop where
  xz : -(37/100:ℝ)≤⟪x,z⟫ ∧ ⟪x,z⟫≤ -(11/40:ℝ)
  yz : -(37/100:ℝ)≤⟪y,z⟫ ∧ ⟪y,z⟫≤ -(11/40:ℝ)
  zz : 47/100≤‖z‖^2
  core : q*(a+b)-1≤2/5
  firstX : 11/40≤⟪x+y+z,x⟫/2
  firstY : 11/40≤⟪x+y+z,y⟫/2

lemma estimate (x y z : E) {a b q c : ℝ} (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hc : c≤33/4+1/1000) (hC : Cone x y z c) (hl : neighborhood (data x y z a b))
    (ht : ⟪x,y⟫≤(tol:ℝ))
    (hi : 0≤⟪z+a • x+b • y,x⟫ ∧ ⟪z+a • x+b • y,x⟫≤4*tol)
    (hj : 0≤⟪z+a • x+b • y,y⟫ ∧ ⟪z+a • x+b • y,y⟫≤4*tol)
    (hstop : q*⟪z+a • x+b • y,z⟫≤‖z‖^2+2*tol+
      q*a*max 0 ⟪z,x⟫+q*b*max 0 ⟪z,y⟫) : Estimates x y z a b q := by
  obtain ⟨X,Y,hT,al,bl,au,bu⟩ := hl
  change 19/20≤‖x‖^2 at X
  change 19/20≤‖y‖^2 at Y
  change max 0 (-⟪x,y⟫)≤1/40 at hT
  change 3/10≤a at al
  change 3/10≤b at bl
  change a≤11/30 at au
  change b≤11/30 at bu
  have e : (tol:ℝ)≤1/10^5 := by norm_num [tol]
  have xy : -(1/40:ℝ)≤⟪x,y⟫ := by linarith only [(le_max_right 0 (-⟪x,y⟫)).trans hT]
  have xy' := ht.trans e
  have AP : 0≤a := by linarith only [al]
  have BP : 0≤b := by linarith only [bl]
  have hx' : ‖x‖^2≤1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hy' : ‖y‖^2≤1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hy 2
  have cc : ⟪y,x⟫=⟪x,y⟫ := real_inner_comm _ _
  have zx : ⟪z,x⟫=⟪x,z⟫ := real_inner_comm _ _
  have zy : ⟪z,y⟫=⟪y,z⟫ := real_inner_comm _ _
  let W := z+a • x+b • y
  have w₁ : ⟪W,x⟫=⟪x,z⟫+a*‖x‖^2+b*⟪x,y⟫ := by simp [W,inner_add_left,real_inner_smul_left,cc,zx]
  have w₂ : ⟪W,y⟫=⟪y,z⟫+a*⟪x,y⟫+b*‖y‖^2 := by simp [W,inner_add_left,real_inner_smul_left,zy]
  change 0≤⟪W,x⟫ ∧ ⟪W,x⟫≤4*tol at hi
  change 0≤⟪W,y⟫ ∧ ⟪W,y⟫≤4*tol at hj
  have bound (r s U V w : ℝ) (r₀ : 3/10≤r) (r₁ : r≤11/30) (s₀ : 0≤s) (s₁ : s≤11/30)
      (hu : 19/20≤U) (hu' : U≤1) (w₀ : 0≤w) (w₁ : w≤4*tol) (he : w=V+r*U+s*⟪x,y⟫) :
      -(37/100:ℝ)≤V ∧ V≤ -(11/40:ℝ) := by
    constructor <;> nlinarith only [he,w₀,w₁,e,mul_le_mul r₀ hu (by norm_num) (by linarith : 0≤r),
      mul_le_mul r₁ hu' (by linarith : 0≤U) (by norm_num),
      mul_le_mul_of_nonneg_left xy s₀,mul_le_mul_of_nonneg_left xy' s₀,s₁]
  have h₁ := bound a b _ _ _ al au BP bu X hx' hi.1 hi.2 w₁
  have h₂ := bound b a _ ⟪y,z⟫ _ bl bu AP au Y hy' hj.1 hj.2 (by linarith only [w₂])
  have hW := hC a b 1 AP BP zero_le_one
  rw [one_smul,add_comm (a • x+b • y) z,←add_assoc] at hW
  change (a+b+1)^2≤c*‖W‖^2 at hW
  have hn : (31/100:ℝ)≤‖W‖^2 := by
    nlinarith only [hW,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖W‖),
      pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/5) (by linarith : 8/5≤a+b+1) 2]
  have expand : ‖W‖^2=⟪W,z⟫+a*⟪W,x⟫+b*⟪W,y⟫ := by
    convert (real_inner_self_eq_norm_sq W).symm using 1
    conv_rhs => arg 2; change z+a • x+b • y
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hmar : 309/1000≤⟪W,z⟫ := by
    nlinarith only [hn,expand,mul_le_mul_of_nonneg_left hi.2 AP,mul_le_mul_of_nonneg_left hj.2 BP,
      mul_le_mul_of_nonneg_left e AP,mul_le_mul_of_nonneg_left e BP,au,bu]
  have wz : ⟪W,z⟫=‖z‖^2+a*⟪x,z⟫+b*⟪y,z⟫ := by simp [W,inner_add_left,real_inner_smul_left]
  rw [zx,zy,max_eq_left (by linarith only [h₁.2]),max_eq_left (by linarith only [h₂.2])] at hstop
  change q*⟪W,z⟫≤_ at hstop
  have hq : q≤19/10 := by
    by_contra! hq
    nlinarith only [hstop,wz,hmar,mul_pos (sub_pos.mpr hq) (by linarith only [hmar] : 0<⟪W,z⟫),
      mul_le_mul_of_nonneg_left h₁.1 AP,mul_le_mul_of_nonneg_left h₂.1 BP,au,bu,e]
  refine ⟨h₁,h₂,?_,?_,?_,?_⟩
  · nlinarith only [hmar,wz,mul_le_mul_of_nonneg_left h₁.2 AP,mul_le_mul_of_nonneg_left h₂.2 BP,al,bl]
  · nlinarith only [mul_le_mul_of_nonneg_right hq (add_nonneg AP BP),au,bu]
  · rw [inner_add_left,inner_add_left,cc,zx,real_inner_self_eq_norm_sq]
    linarith only [X,xy,h₁.1]
  · rw [inner_add_left,inner_add_left,zy,real_inner_self_eq_norm_sq]
    linarith only [Y,xy,h₂.1]

end LongTails.Proofs.SeparableLogisticCriticalRegion
