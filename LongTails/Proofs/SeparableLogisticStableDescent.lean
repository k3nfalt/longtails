import LongTails.Proofs.SeparableLogisticStable

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticComparator
open LongTails.Proofs.SeparableLogisticStable
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticStableDescent

lemma work {p : Params} (D : Data p) (w : Point p) :
    (∑ i,Real.sigmoid (-⟪w,signed D i⟫)*⟪gradient D w,signed D i⟫) =
      -(p.n : ℝ)*‖gradient D w‖^2 := by
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have h : ⟪gradient D w,gradient D w⟫ = -(p.n : ℝ)⁻¹*
      (∑ i,Real.sigmoid (-⟪w,signed D i⟫)*⟪gradient D w,signed D i⟫) := by
    conv_lhs => rhs; unfold gradient
    simp only [inner_neg_right,real_inner_smul_right,inner_sum,neg_mul]
  rw [real_inner_self_eq_norm_sq] at h
  field_simp [hn.ne'] at h
  linarith

lemma step_bound {p : Params} (D : Instance p) {w : Point p} {η : ℝ} (hη : 0 < η)
    (hR : 0 < p.R) (hsmall : η*p.R^2*loss D.val w ≤ 1/8) :
    loss D.val (step D.val η w) ≤ loss D.val w-η/2*‖gradient D.val w‖^2 := by
  let G := gradient D.val w
  let δ := η*‖G‖*p.R
  let q := fun i => Real.sigmoid (-⟪w,signed D.val i⟫)
  let v := fun i => η*⟪G,signed D.val i⟫
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hnG : ‖G‖ ≤ mass D.val w*p.R := (gradient_norm_le D.val w).trans_eq (by rw [D.property.2])
  have hm := mass_le_loss D.val w
  have hr : δ ≤ 1/8 := by
    have hh := mul_le_mul_of_nonneg_right hm hR.le
    have h := mul_le_mul_of_nonneg_right (hnG.trans hh) (mul_nonneg hη.le hR.le)
    dsimp only [δ]
    nlinarith only [h,hsmall]
  have hd (i : Fin p.n) : |v i| ≤ δ := by
    dsimp only [v,δ]
    rw [abs_mul,abs_of_pos hη,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hη.le
    apply (abs_real_inner_le_norm _ _).trans
    exact mul_le_mul_of_nonneg_left ((norm_signed_le D.val i).trans_eq D.property.2) (norm_nonneg G)
  have hi (i : Fin p.n) :
      term ⟪step D.val η w,signed D.val i⟫ ≤
        term ⟪w,signed D.val i⟫+η*(q i*⟪G,signed D.val i⟫)+q i*δ^2 := by
    rw [step,inner_sub_left,real_inner_smul_left]
    have hh := local_model ⟪w,signed D.val i⟫ (v i) ((hd i).trans (by linarith))
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    rw [sq_abs] at hs
    change _ ≤ term _+q i*(v i+(v i)^2) at hh
    have hsq := mul_le_mul_of_nonneg_left hs (show 0 ≤ q i from Real.sigmoid_nonneg _)
    dsimp only [v,G] at hh hsq ⊢
    nlinarith only [hh,hsq]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hsum
  have hw : (∑ i,q i*⟪G,signed D.val i⟫) = -(p.n : ℝ)*‖G‖^2 := work D.val w
  rw [hw] at hsum
  have hs : loss D.val (step D.val η w) ≤ loss D.val w-η*‖G‖^2+mass D.val w*δ^2 := by
    change (∑ i,term _)/_ ≤ ((∑ i,term _)/_)-_+((∑ i,q i)/_)*_
    rw [div_le_iff₀ hn]
    field_simp [hn.ne'] at *
    linarith only [hsum]
  have hcorr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (mul_nonneg hη.le (sq_nonneg p.R))) (mul_nonneg hη.le (sq_nonneg ‖G‖))
  have hc := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hη.le (sq_nonneg ‖G‖))
  dsimp only [δ] at hs
  change _ ≤ _-η/2*‖G‖^2
  nlinarith only [hc,hcorr,hs,mul_nonneg hη.le (sq_nonneg ‖G‖)]

lemma stable_decrease {p : Params} (D : Instance p) {w : Point p} {η : ℝ}
    (hη : 0 < η) (hγ : 0 < p.γ) (hR : 0 < p.R)
    (hlarge : (p.n : ℝ) ≤ η*p.R^2) (hsmall : η*p.R^2*loss D.val w ≤ 1/8) :
    loss D.val (step D.val η w) ≤ loss D.val w-(η*p.γ^2/32)*(loss D.val w)^2 := by
  have hp := (loss_pos D.val w).le
  have htail := loss_le_mass D.val w ((mul_le_mul_of_nonneg_right hlarge hp).trans hsmall)
  have hl := lower_grad D w hγ
  have h₁ : p.γ/4*loss D.val w ≤ ‖gradient D.val w‖ := by
    nlinarith [mul_le_mul_of_nonneg_left htail hγ.le]
  have hh := pow_le_pow_left₀ (mul_nonneg (by positivity) hp) h₁ 2
  nlinarith only [step_bound D hη hR hsmall,mul_le_mul_of_nonneg_left hh hη.le]

end LongTails.Proofs.SeparableLogisticStableDescent
