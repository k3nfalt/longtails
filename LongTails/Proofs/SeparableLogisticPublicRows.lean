import LongTails.Proofs.SeparableLogisticPublicShadow
import LongTails.Proofs.SeparableLogisticPublicGeometry

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGDPublicData
open LongTails.Algorithms.SeparableLogisticPublicCertificate
open LongTails.Proofs.SeparableLogisticPublicShadow

namespace LongTails.Proofs.SeparableLogisticPublicRows

set_option maxRecDepth 4096

abbrev Space := EuclideanSpace ℝ (Fin 512)

noncomputable def axis (i : Fin 512) : Space := EuclideanSpace.single i 1

noncomputable def plane (x y : ℝ) : Space := x • axis 0 + y • axis 1

noncomputable abbrev data (g θ : ℝ) : Params where
  n := ⟨512,by decide⟩
  ε := 1/512
  x := Fin.append (fun _ : Fin 256 => plane g (2*θ)) (fun _ : Fin 256 => plane g (-2*(1-θ)))
  positive := fun _ => true

lemma axis_inner (i : Fin 512) (w : Space) : ⟪axis i,w⟫ = w i := by
  simp [axis,EuclideanSpace.inner_single_left]

lemma plane_inner (x y s t : ℝ) : ⟪plane x y, plane s t⟫ = x*s+y*t := by
  simp [plane,inner_add_left,real_inner_smul_left,axis,EuclideanSpace.inner_single_left]

lemma row_sum {M : Type*} [AddCommMonoid M] (g θ : ℝ) (f : Space → M) :
    ∑ i, f (signed (data g θ) i) =
      256 • f (plane g (2*θ)) + 256 • f (plane g (-2*(1-θ))) := by
  change (∑ i : Fin (256+256), f (Fin.append (fun _ : Fin 256 => plane g (2*θ)) (fun _ : Fin 256 => plane g (-2*(1-θ))) i)) = _
  rw [Fin.sum_univ_add (a := 256) (b := 256)]
  simp only [Fin.append_left,Fin.append_right,Finset.sum_const,Finset.card_univ,Fintype.card_fin]

noncomputable def embed (g η : ℝ) (v : ℝ × ℝ) := plane (η*g*v.1) (η*v.2)

lemma loss_embed (g θ η : ℝ) (v : ℝ × ℝ) :
    loss (data g θ) (embed g η v) =
      (Real.log (1+Real.exp (-(η*plus g θ v))) + Real.log (1+Real.exp (-(η*minus g θ v))))/2 := by
  unfold loss
  erw [row_sum g θ (fun r => Real.log (1+Real.exp (-⟪embed g η v,r⟫)))]
  simp only [embed,plane_inner,nsmul_eq_mul]
  change _ / (512:ℝ) = _
  rw [show η*g*v.1*g+η*v.2*(2*θ)=η*plus g θ v by unfold plus; ring,
    show η*g*v.1*g+η*v.2*(-2*(1-θ))=η*minus g θ v by unfold minus; ring]
  ring

lemma next_embed (g θ η : ℝ) (v : ℝ × ℝ) :
    next (data g θ) η (embed g η v) = embed g η (update g θ η v) := by
  unfold next gradient
  erw [row_sum g θ (fun r => Real.sigmoid (-⟪embed g η v,r⟫) • r)]
  simp only [embed,plane_inner,update]
  rw [show η*g*v.1*g+η*v.2*(2*θ)=η*plus g θ v by unfold plus; ring,
    show η*g*v.1*g+η*v.2*(-2*(1-θ))=η*minus g θ v by unfold minus; ring]
  change plane _ _ - η • -((512:ℝ)⁻¹ • _) = _
  unfold plane
  module

lemma path_eq (g θ η : ℝ) (j : ℕ) :
    (next (data g θ) η)^[j] 0 = embed g η (state g θ η j) := by
  induction j with
  | zero => simp [state,embed,plane]; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,next_embed]
    simp only [state,Function.iterate_succ_apply' (n := j)]
    rfl

end LongTails.Proofs.SeparableLogisticPublicRows
