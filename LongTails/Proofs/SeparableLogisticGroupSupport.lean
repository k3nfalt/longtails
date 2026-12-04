import LongTails.Proofs.SeparableLogisticGroupGram
import LongTails.Proofs.SeparableLogisticFifthSupport

namespace LongTails.Proofs.SeparableLogisticGroupSupport

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma reserve (x : ι → E) (G : Finset ι) (q : ι → ℝ) (half : ∀ i,1/2≤q i)
    (small : ∀ i∈G,q i≤1) (w : E) (feas : ∀ i,0≤⟪w,x i⟫)
    (pos : ∀ i∈G,0≤⟪∑ j∈G,x j,x i⟫) {O k l M t : ℝ} (lp : 1≤l) (tn : 0≤t)
    (absorb : 2*(l+1)*M≤l^2/4)
    (outside : ‖w-(∑ i∈G,q i • x i)‖^2≤O) :
    let U:=∑ j∈G,x j
    let D:=k-‖U‖^2+t
    0≤D → ⟪w,U⟫≤M*(D+t) → ‖w+l • U‖^2+l^2/2*D≤O+k*(l^2-1/4)+2*l^2*t := by
  intro U D dn score
  let V:=∑ i∈G,q i • x i
  have credit : ‖U‖^2/4≤‖V‖^2:=SeparableLogisticFifthSupport.support x G q half pos
  have h : ⟪w,V⟫≤⟪w,U⟫ := by
    simp only [V,U,inner_sum,real_inner_smul_right]
    exact Finset.sum_le_sum (fun i hi=>by simpa only [one_mul] using mul_le_mul_of_nonneg_right (small i hi) (feas i))
  change ‖w-V‖^2≤O at outside
  rw [norm_sub_sq_real] at outside
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith only [lp]),real_inner_smul_right,mul_pow]
  have mag : 1≤l^2 := by nlinarith only [lp,sq_nonneg (l-1)]
  have ident : ‖U‖^2=k-D+t := by dsimp only [D];ring
  rw [ident] at credit ⊢
  nlinarith only [outside,credit,h,mul_le_mul_of_nonneg_left score (by linarith only [lp] : 0≤2*(l+1)),
    mul_le_mul_of_nonneg_right absorb (add_nonneg dn tn),mul_le_mul_of_nonneg_right mag dn,
    mul_nonneg (sq_nonneg l) tn,tn,real_inner_comm V w]

lemma price {n k c S V D t : ℝ} (np : 0<n) (kn : 0≤k) (cp : 0<c)
    (initial : n/2≤S) (outside : 0<(n-k)^2-k) :
    let Q:=(n-k)^2-k
    let l:=Q/(2*n)
    let C:=k+n^2/Q
    (S+k*l)^2≤c*V →
    V+l^2/2*D≤Q/4+k*l^2+l^2*t →
      D≤2*max 0 (c-C)+2*t := by
  intro Q l C cone cash
  have qp : 0<Q := outside
  have lp : 0<l := div_pos qp (by positivity)
  have cn : 0≤C := add_nonneg kn (div_nonneg (sq_nonneg _) qp.le)
  have exact1 : Q/4+k*l^2=C*l^2 := by dsimp only [C,l];field_simp [np.ne',qp.ne'];ring
  have exact2 : n/2+k*l=C*l := by dsimp only [C,l];field_simp [np.ne',qp.ne'];ring
  rw [exact1] at cash
  have cmp:=pow_le_pow_left₀ (by positivity : 0≤n/2+k*l) (by linarith only [initial] : n/2+k*l≤S+k*l) 2
  rw [exact2,mul_pow] at cmp
  have gap : (c-C)*C≤c*max 0 (c-C) := by
    by_cases h:C≤c
    · rw [max_eq_right (sub_nonneg.mpr h),mul_comm c];exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h)
    · rw [max_eq_left (by linarith only [le_of_not_ge h] : c-C≤0),mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [le_of_not_ge h]) cn
  apply (mul_le_mul_iff_right₀ (mul_pos cp (sq_pos_of_pos lp))).mp
  nlinarith only [cmp,cone,mul_le_mul_of_nonneg_left cash cp.le,mul_le_mul_of_nonneg_right gap (sq_nonneg l)]

end LongTails.Proofs.SeparableLogisticGroupSupport
