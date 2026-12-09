import LongTails.Proofs.SeparableLogisticCoverage

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSeparatorDecrement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma subtract_mean {x : ι → E} {u v : E} {C δ : ℝ} (A : Finset ι)
    (hC : 1 ≤ C) (hu : ‖u‖^2 ≤ C) (hδ : 0 ≤ δ) (hsmall : 64*C*δ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hh : 7/8 ≤ ⟪u,v⟫)
    (hsep : ∀ i ∈ A,1 ≤ ⟪u,x i⟫) (hlo : ∀ i ∈ A,⟪v,x i⟫ ≤ 2*δ) :
    ∃ u' : E, ‖u'‖^2 ≤ ‖u‖^2-1/2 ∧ ∀ i ∈ A,1 ≤ ⟪u',x i⟫ := by
  have hd : δ ≤ 1/64 := by nlinarith [mul_le_mul_of_nonneg_right hC hδ]
  have hp : 0 < 1-2*δ := by linarith
  let w := (1-2*δ)⁻¹ • (u-v)
  refine ⟨w,?_,fun i hi => ?_⟩
  · rw [show ‖w‖^2=‖u-v‖^2/(1-2*δ)^2 by simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos hp,div_eq_inv_mul,mul_pow]]
    rw [div_le_iff₀ (sq_pos_of_pos hp),norm_sub_sq_real]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hv 2
    have hu0 : 1/2 ≤ ‖u‖^2 := by
      have h := real_inner_le_norm u v
      have h' := mul_le_mul_of_nonneg_left hv (norm_nonneg u)
      nlinarith [sq_nonneg (‖u‖-7/8)]
    have hdrop := mul_nonneg (sub_nonneg.mpr hu0) (sq_nonneg δ)
    nlinarith only [hdrop,hsq,hh,mul_le_mul_of_nonneg_right hu hδ,hsmall,hδ]
  · dsimp only [w]; rw [real_inner_smul_left,inner_sub_left,← div_eq_inv_mul,le_div_iff₀ hp]
    linarith [hsep i hi,hlo i hi]

lemma ghost_bound (x : ι → E) {B θ : ℝ} (A : Finset ι) (s t T : ℕ)
    (hst : s ≤ t) (htT : t ≤ T) (hθ : 0 ≤ θ)
    (hA : ∀ k,s ≤ k → k < t → touch x B θ k ⊆ A) :
    (∑ i ∈ Aᶜ, (coeff x B t i-coeff x B s i)) ≤ (Fintype.card ι : ℝ)*T*θ := by
  calc
    _ ≤ ∑ _i ∈ Aᶜ,(T : ℝ)*θ := by
      apply Finset.sum_le_sum
      intro i hi
      apply (coeff_interval_le x B θ s t hst i (fun j hs' ht' => ?_)).trans
      · apply mul_le_mul_of_nonneg_right _ hθ; exact_mod_cast (by omega : t-s ≤ T)
      · by_contra! h
        exact (Finset.mem_compl.mp hi) (hA j hs' ht' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.le⟩))
    _ ≤ _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]; gcongr; exact Finset.card_le_univ _

lemma weighted_separator (x : ι → E) (u : E) (A : Finset ι) (c : ι → ℝ) {C : ℝ}
    (hc : ∀ i,0 ≤ c i) (hC : 1 ≤ C) (hu : ‖u‖^2 ≤ C) (hx : ∀ i,‖x i‖ ≤ 1)
    (hsep : ∀ i ∈ A,1 ≤ ⟪u,x i⟫) :
    (∑ i,c i)-(1+C)*(∑ i ∈ Aᶜ,c i) ≤ ⟪u,∑ i,c i • x i⟫ := by
  have hu' : ‖u‖ ≤ C := by nlinarith [sq_nonneg (‖u‖-1)]
  have hlo (i) : -C ≤ ⟪u,x i⟫ := by
    have h := abs_real_inner_le_norm u (x i)
    have hh := mul_le_mul_of_nonneg_left (hx i) (norm_nonneg u)
    linarith [(abs_le.mp h).1]
  have h₁ := Finset.sum_le_sum (s := A) (fun i hi => mul_le_mul_of_nonneg_left (hsep i hi) (hc i))
  have h₂ := Finset.sum_le_sum (s := Aᶜ) (fun i _ => mul_le_mul_of_nonneg_left (hlo i) (hc i))
  simp only [mul_one] at h₁
  rw [← Finset.sum_mul] at h₂
  rw [inner_sum]; simp only [real_inner_smul_right]
  linarith only [Finset.sum_add_sum_compl A c,Finset.sum_add_sum_compl A (fun i => c i*⟪u,x i⟫),h₁,h₂]

end LongTails.Proofs.SeparableLogisticSeparatorDecrement
