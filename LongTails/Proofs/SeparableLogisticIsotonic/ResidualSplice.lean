import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic

namespace LogisticRenewal.Splice
noncomputable section
open scoped RealInnerProductSpace
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def residual (u D : E) (s v : ℝ) : E := u-(s/v) • D

lemma residual_sq {u D : E} {s v c : ℝ} (vpos : 0<v)
    (hD : ⟪D,D⟫=v) (hu : ⟪u,u⟫=c) (hs : ⟪u,D⟫=s) :
    ⟪residual u D s v,residual u D s v⟫=c-s^2/v := by
  have hd : ⟪D,u⟫=s := by rw [real_inner_comm,hs]
  simp only [residual,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hD,hu,hs,hd]
  field_simp
  ring

lemma residual_orthogonal {u D : E} {s v : ℝ} (vpos : 0<v)
    (hD : ⟪D,D⟫=v) (hs : ⟪u,D⟫=s) : ⟪residual u D s v,D⟫=0 := by
  rw [residual,inner_sub_left,real_inner_smul_left,hD,hs,div_mul_cancel₀ _ vpos.ne',sub_self]

def left (x : E) : WithLp 2 (E × K) := WithLp.toLp 2 (x,0)
def right (U : E) (v x : K) (k : ℝ) : WithLp 2 (E×K) :=
  let z:= ⟪v,x⟫/k
  WithLp.toLp 2 (z • U,x-z • v)

lemma left_left (x y : E) : ⟪left (K:=K) x,left y⟫=⟪x,y⟫ := by
  simp [left]
lemma left_right (x U : E) (v y : K) (k : ℝ) :
    ⟪left x,right U v y k⟫=(⟪v,y⟫/k)*⟪x,U⟫ := by
  simp [left,right,real_inner_smul_right]
lemma right_right (U : E) (v x y : K) {k : ℝ} (hk : 0<k)
    (hn : ⟪U,U⟫=k) (hv : ⟪v,v⟫=k) :
    ⟪right U v x k,right U v y k⟫=⟪x,y⟫ := by
  simp only [right,WithLp.prod_inner_apply,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right,hn,hv,real_inner_comm x v]
  field_simp
  ring

lemma capacity_ceiling {s v k a b : ℝ} (hs : 0<s) (hv : 0<v) (hk : 0<k)
    (ha : 0≤a) (cone : a^2≤k*b) (height : b≤(v/s)*a) : a≤k*v/s := by
  by_cases h : a=0
  · rw [h]; positivity
  have hpos : 0<a := lt_of_le_of_ne ha (Ne.symm h)
  have bnd : a*a≤(k*v/s)*a := by
    calc a*a=a^2 := by ring
         _ ≤ k*b := cone
         _ ≤ k*((v/s)*a) := mul_le_mul_of_nonneg_left height hk.le
         _ = (k*v/s)*a := by ring
  exact le_of_mul_le_mul_right bnd hpos

lemma left_support {u D p : E} {v z : K} {s V k : ℝ} (hk : 0<k)
    (hs : 0<s) (hV : 0<V) (dom : ⟪D,p⟫≤(V/s)*⟪u,p⟫) (pos : 0≤⟪v,z⟫) :
    0≤⟪left p,right (residual u D s V) v z k⟫ := by
  rw [left_right]
  apply mul_nonneg (div_nonneg pos hk.le)
  rw [real_inner_comm, residual,inner_sub_left,real_inner_smul_left]
  have mult := mul_le_mul_of_nonneg_left dom (div_nonneg hs.le hV.le)
  have ident : (s/V)*((V/s)*⟪u,p⟫)=⟪u,p⟫ := by field_simp
  linarith only [mult,ident]

lemma right_support {u D r : E} {v z : K} {s V k : ℝ} (hk : 0<k)
    (hs : 0<s) (hV : 0<V) (dr : 0≤⟪r,D⟫) (progress : 1≤⟪r,u⟫)
    (pos : 0≤⟪v,z⟫) (cap : ⟪v,z⟫≤k*V/s) :
    0≤⟪left r,left D+right (residual u D s V) v z k⟫ := by
  rw [inner_add_right,left_left,left_right,residual,inner_sub_right,real_inner_smul_right]
  have a : 0≤⟪v,z⟫/k := div_nonneg pos hk.le
  have b : 0≤1-(⟪v,z⟫/k)*(s/V) := by
    rw [sub_nonneg]
    have hc := (le_div_iff₀ hs).mp cap
    field_simp
    nlinarith only [hc]
  have h := add_nonneg (mul_nonneg a ((by norm_num : (0:ℝ)≤1).trans progress)) (mul_nonneg dr b)
  linarith only [show ⟪r,D⟫+⟪v,z⟫/k*(⟪r,u⟫-s/V*⟪r,D⟫)=⟪v,z⟫/k*⟪r,u⟫+⟪r,D⟫*(1-(⟪v,z⟫/k)*(s/V)) by ring,h]

lemma separator {u D : E} {v z : K} {s V k : ℝ} (horth : ⟪residual u D s V,D⟫=0)
    (hn : ⟪residual u D s V,residual u D s V⟫=k) (hk : 0<k) :
    ⟪left u,right (residual u D s V) v z k⟫=⟪v,z⟫ := by
  have h : ⟪u,residual u D s V⟫=k := by
    calc ⟪u,residual u D s V⟫=⟪residual u D s V,u⟫ := real_inner_comm _ _
         _ = ⟪residual u D s V,residual u D s V⟫ := by
           change ⟪residual u D s V,u⟫=⟪residual u D s V,u-(s/V) • D⟫
           rw [inner_sub_right,real_inner_smul_right,horth,mul_zero,sub_zero]
         _ = k := hn
  rw [left_right,h,div_mul_cancel₀ _ hk.ne']

end
end LogisticRenewal.Splice
