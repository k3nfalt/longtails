import LongTails.Proofs.SeparableLogisticTrajectory

namespace LongTails.Proofs.SeparableLogisticIntervalEnergy

open LongTails.Proofs.SeparableLogisticMass
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma shifted_work (s A : ℝ) : (s-A)*Real.sigmoid (-s) ≤ Real.exp (-A) := by
  rw [Real.sigmoid_def,neg_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have h := Real.add_one_le_exp (s-A)
  rw [sub_eq_add_neg,Real.exp_add] at h
  nlinarith only [h,Real.exp_pos (-A)]

lemma update (x : ι → E) (v w : E) {B A : ℝ} (hB : 0 < B)
    (hx : ∀ i,‖x i‖ ≤ 1) (hv : ∀ i,0 ≤ ⟪v,x i⟫) :
    let q := fun i => Real.sigmoid (-(B*⟪w,x i⟫))
    let M := ∑ i,q i
    ‖w+(∑ i,q i • x i)-v‖^2 ≤ ‖w-v‖^2+M^2+2*(A*M+(Fintype.card ι:ℝ)*Real.exp (-A))/B := by
  let q := fun i => Real.sigmoid (-(B*⟪w,x i⟫))
  let M := ∑ i,q i
  let d := ∑ i,q i • x i
  have hq (i : ι) : 0 ≤ q i := Real.sigmoid_nonneg _
  have hd : ‖d‖ ≤ M := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum; intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hq i)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx i) (hq i)
  have hdot : B*⟪w-v,d⟫ ≤ A*M+(Fintype.card ι:ℝ)*Real.exp (-A) := by
    have h (i : ι) : B*(q i*⟪w-v,x i⟫) ≤ A*q i+Real.exp (-A) := by
      have hs := shifted_work (B*⟪w,x i⟫) A
      change (B*⟪w,x i⟫-A)*q i ≤ _ at hs
      rw [inner_sub_left]
      nlinarith only [hs,mul_nonneg (mul_nonneg hB.le (hq i)) (hv i)]
    simpa only [d,M,inner_sum,real_inner_smul_right,Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  change ‖w+d-v‖^2 ≤ ‖w-v‖^2+M^2+_
  rw [show w+d-v=(w-v)+d by abel,norm_add_sq_real]
  have he := (le_div_iff₀ hB).mpr (show (2*⟪w-v,d⟫)*B ≤ 2*(A*M+(Fintype.card ι:ℝ)*Real.exp (-A)) by linarith)
  linarith only [he,pow_le_pow_left₀ (norm_nonneg d) hd 2]

noncomputable def mass (x : ι → E) (B : ℝ) (t : ℕ) := ∑ i,weight x B t i

end LongTails.Proofs.SeparableLogisticIntervalEnergy
