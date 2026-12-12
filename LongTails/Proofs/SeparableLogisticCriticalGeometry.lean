import LongTails.Proofs.SeparableLogisticNormalization

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticComparator
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCriticalGeometry

noncomputable def row {p : Params} (D : Data p) (i : Fin p.n) := p.R⁻¹ • signed D i

lemma row_norm {p : Params} (D : Instance p) (hR : 0 < p.R) (i : Fin p.n) :
    ‖row D.val i‖ ≤ 1 := by
  rw [row,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  have h := mul_le_mul_of_nonneg_left ((norm_signed_le D.val i).trans_eq D.property.2) (inv_pos.mpr hR).le
  simpa [hR.ne'] using h

lemma cone_margin {p : Params} (D : Instance p) (hR : 0 < p.R)
    (c : Fin p.n → ℝ) (hc : ∀ i,0 ≤ c i) (ht : 0 < ∑ i,c i) :
    (∑ i,c i)*(p.γ/p.R) ≤ ‖∑ i,c i • row D.val i‖ := by
  let e : Point p := EuclideanSpace.single (0 : Fin p.n) (1 : ℝ)
  have : Nonempty {u : Point p // ‖u‖=1} := ⟨⟨e,by simp [e]⟩⟩
  let W := ∑ i,c i • row D.val i
  have hlim : margin D.val ≤ p.R*‖W‖/(∑ i,c i) := by
    apply ciSup_le
    intro u
    rw [le_div_iff₀ ht]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left
        (ciInf_le (Finite.bddBelow_range (fun j => ⟪u.val,signed D.val j⟫)) i) (hc i))
    have he : (∑ i,c i*⟪u.val,signed D.val i⟫) = p.R*⟪u.val,W⟫ := by
      simp only [W,inner_sum,real_inner_smul_right,row,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp
    rw [← Finset.sum_mul,he] at h
    have hinner := real_inner_le_norm u.val W
    rw [u.property,one_mul] at hinner
    nlinarith only [h,mul_le_mul_of_nonneg_left hinner hR.le]
  rw [D.property.1,le_div_iff₀ ht] at hlim
  change _ ≤ ‖W‖
  rw [← mul_div_assoc,div_le_iff₀ hR]
  linarith

end LongTails.Proofs.SeparableLogisticCriticalGeometry
