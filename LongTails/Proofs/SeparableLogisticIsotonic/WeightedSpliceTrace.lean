import LongTails.Proofs.SeparableLogisticIsotonic.ResidualSplice

namespace LogisticRenewal.Weighted
open LogisticRenewal.Splice
noncomputable section
open scoped RealInnerProductSpace
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

structure Trace (E I T : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  u : E
  pos : T → E
  row : I → E
  pulse : I → ℝ
  radius : I → ℝ
  first : T
  last : T
  pre : I → T
  post : I → T
  origin : pos first=0
  size : ∀ i, 0<pulse i
  unit : ∀ i, ⟪row i,row i⟫=(radius i)^2
  sep : ∀ i, ⟪u,row i⟫=1
  exact : ∀ i, pos (post i)=pos (pre i)+pulse i • row i
  touches : ∀ i, ⟪pos (pre i),row i⟫=0
  support : ∀ t i, 0≤⟪pos t,row i⟫
  mass : ∀ t, 0≤⟪u,pos t⟫ ∧ ⟪u,pos t⟫≤⟪u,pos last⟫

variable {I T I' T' : Type*}

def Dominated (A : Trace E I T) (h : ℝ) : Prop := ∀ t, ⟪A.pos A.last,A.pos t⟫≤h*⟪A.u,A.pos t⟫

lemma left_linear (x y : E) (a : ℝ) :
    left (K:=K) (x+a • y)=left x+a • left y := by
  apply WithLp.ofLp_injective 2
  simp [left]

lemma right_linear (U : E) (v y z : K) (k a : ℝ) :
    right U v (y+a • z) k=right U v y k+a • right U v z k := by
  have h : ⟪v,y+a • z⟫/k=⟪v,y⟫/k+a*(⟪v,z⟫/k) := by rw [inner_add_right,real_inner_smul_right]; ring
  apply WithLp.ofLp_injective 2
  simp only [right,h,WithLp.ofLp_toLp,WithLp.ofLp_add,WithLp.ofLp_smul,Prod.mk_add_mk,Prod.smul_mk,
    add_smul,mul_smul]
  congr 1
  rw [smul_sub]
  abel

lemma right_zero (U : E) (v : K) (k : ℝ) : right U v 0 k=0 := by simp [right]

lemma right_right_after (D U : E) (v x y : K) {k : ℝ} (hk : 0<k)
    (od : ⟪D,U⟫=0) (hu : ⟪U,U⟫=k) (hv : ⟪v,v⟫=k) :
    ⟪left D+right U v x k,right U v y k⟫=⟪x,y⟫ := by
  rw [inner_add_left,left_right,od,mul_zero,zero_add,right_right _ _ _ _ hk hu hv]

lemma left_terminal {U D u p : E} {v y : K} {j k : ℝ} (hk : 0<k) (hj : 0<j)
    (form : U=u-j⁻¹ • D) (dom : ⟪D,p⟫≤j*⟪u,p⟫) (ycap : ⟪v,y⟫≤k*j) :
    ⟪left D+right U v y k,left p⟫≤j*⟪left u,left (K:=K) p⟫ := by
  rw [inner_add_left,left_left,left_left,real_inner_comm (left p) (right U v y k),left_right,real_inner_comm U p,
    form,inner_sub_left,real_inner_smul_left]
  have h1 : 0≤⟪u,p⟫-j⁻¹*⟪D,p⟫ := by
    rw [sub_nonneg,inv_mul_eq_div,div_le_iff₀ hj]; linarith only [dom,mul_comm j ⟪u,p⟫]
  have h2 : ⟪v,y⟫/k≤j := (div_le_iff₀ hk).mpr (by linarith only [ycap,mul_comm k j])
  have h3 :=mul_le_mul_of_nonneg_right h2 h1
  have rr : j*(⟪u,p⟫-j⁻¹*⟪D,p⟫)=j*⟪u,p⟫-⟪D,p⟫ := by field_simp
  rw [rr] at h3
  linarith only [h3]

lemma both_terminal {U D u : E} {v y z : K} {j k : ℝ} (hk : 0<k)
    (od : ⟪D,U⟫=0) (hu : ⟪U,U⟫=k) (hv : ⟪v,v⟫=k) (axis : ⟪u,U⟫=k)
    (height : ⟪D,D⟫=j*⟪u,D⟫) (cap : ⟪y,z⟫≤j*⟪v,z⟫) :
    ⟪left D+right U v y k,left D+right U v z k⟫≤j*⟪left u,left D+right U v z k⟫ := by
  rw [inner_add_right,inner_add_left,left_left,real_inner_comm (left D) (right U v y k),left_right,od,mul_zero,add_zero,
    right_right_after _ _ _ _ _ hk od hu hv,inner_add_right,left_left,left_right,axis,div_mul_cancel₀ _ hk.ne',height,mul_add]
  linarith only [cap]

lemma pooled_height {h j i p s q : ℝ} (hbase : j≤h) (hchild : j*p+i*s=h*(p+s))
    (np : 0≤p) (nq : 0≤q) (qs : q≤s) :
    j*p+i*q≤h*(p+q) := by
  by_cases ci : i≤h
  · nlinarith only [mul_le_mul_of_nonneg_right hbase np,mul_le_mul_of_nonneg_right ci nq]
  · nlinarith only [mul_le_mul_of_nonneg_left qs (sub_nonneg.mpr (le_of_not_ge ci)),hchild]

end
end LogisticRenewal.Weighted
