import LongTails.Proofs.PowerMarginPacking

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginArray

open PowerMarginPacking

variable {ι : Type} [Fintype ι]

abbrev Vec (ι : Type) := EuclideanSpace ℝ ι
abbrev Mat (ι : Type) := EuclideanSpace ℝ (ι × ι)
abbrev Op (ι : Type) := Vec ι →ₗ[ℝ] Vec ι

noncomputable def quad (x : Vec ι) : Mat ι :=
  WithLp.toLp 2 fun p => x p.1*x p.2

noncomputable def vec (D : Op ι) : Mat ι :=
  WithLp.toLp 2 fun p => (D (EuclideanSpace.basisFun ι ℝ p.1)) p.2

lemma pair (D G : Op ι) :
    ⟪vec D,vec G⟫ = ∑ j,
      ⟪LinearMap.adjoint D (basis (Vec ι) j),LinearMap.adjoint G (basis (Vec ι) j)⟫ := by
  let X := EuclideanSpace.basisFun ι ℝ
  let Y := basis (Vec ι)
  have he : ⟪vec D,vec G⟫ = ∑ i, ⟪D (X i),G (X i)⟫ := by
    simp only [vec,PiLp.inner_apply,Fintype.sum_prod_type,X]
  rw [he]
  have hh (i : ι) : ⟪D (X i),G (X i)⟫ =
      ∑ j, ⟪LinearMap.adjoint D (Y j),X i⟫ * ⟪X i,LinearMap.adjoint G (Y j)⟫ := by
    simp only [LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right]
    simp_rw [real_inner_comm (D (X i)) (Y _),real_inner_comm (Y _) (G (X i))]
    rw [Y.sum_inner_mul_inner]
  simp_rw [hh]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => X.sum_inner_mul_inner _ _

lemma apply_vec (D : Op ι) (x : Vec ι) :
    ⟪quad x,vec D⟫ = ⟪x,D x⟫ := by
  let X := EuclideanSpace.basisFun ι ℝ
  have he : ∑ i, x i • X i = x := X.sum_repr x
  have hh : D x = ∑ i, x i • D (X i) := by simpa only [map_sum,map_smul] using (congrArg D he.symm)
  rw [hh,inner_sum]
  simp only [quad,vec,Fintype.sum_prod_type,PiLp.smul_apply,smul_eq_mul,
    PiLp.inner_apply,Real.inner_apply,X]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

noncomputable def diag (c : ι → ℝ) : Op ι where
  toFun x := WithLp.toLp 2 fun i => c i * x i
  map_add' x y := by ext; simp [mul_add]
  map_smul' r x := by ext; simp [mul_left_comm]

omit [Fintype ι] in
lemma cell (c : ι → ℝ) (x : Vec ι) (i : ι) : diag c x i = c i*x i := rfl

lemma legal (c : ι → ℝ) : (diag c).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply,Real.inner_apply,cell]
  exact sum_congr rfl fun _ _ => by ring

lemma small {c : ι → ℝ} {B : ℝ} (hb : 0 ≤ B) (hc : ∀ i, |c i| ≤ B)
    (x : Vec ι) : ‖diag c x‖ ≤ B * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_le_sum
  intro i _
  rw [cell,norm_mul,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc i) 2) (sq_nonneg _)

lemma scalar (c : ι → ℝ) (x : Vec ι) :
    ⟪quad x,vec (diag c)⟫ = ∑ i, c i * (x i)^2 := by
  rw [apply_vec]
  simp only [PiLp.inner_apply,Real.inner_apply,cell]
  exact sum_congr rfl fun _ _ => by ring

end LongTails.Proofs.PowerMarginArray
