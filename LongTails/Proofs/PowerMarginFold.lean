import LongTails.Proofs.PowerMarginBackdrop
import LongTails.Proofs.PowerMarginFieldBound

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBackdrop

open PowerMarginPrefix PowerMarginArray PowerMarginHash PowerMarginReport
  PowerMarginLogBook PowerMarginRegistry PowerMarginExposure PowerMarginTerrain PowerMarginValley
  PowerMarginSlots PowerMarginRequest PowerMarginResponse PowerMarginFields PowerMarginForest
  PowerMarginReserve PowerMarginSpin PowerMarginBand PowerMarginCargoPath

variable {d n : ℕ} {τ : ℝ}

namespace Grid

variable (B : Grid d) (Q : Request n d) (A : Space d →L[ℝ] Space d) (ht : 0 < τ) (M : Model)

open PowerMarginFieldBound PowerMarginView

noncomputable def principal (x : B.E) :=
  LinearMap.adjoint (main d B.J B.I).toLinearMap x

noncomputable def firstAt (x : B.E) (j : B.J) :=
  LinearMap.adjoint (side d B.I j true).toLinearMap x

noncomputable def secondAt (x : B.E) (j : B.J) :=
  LinearMap.adjoint (area d B.I j).toLinearMap x

noncomputable def direction (x : B.E) := (√d)⁻¹ • B.principal x

noncomputable def smallField (x : B.E) (z : Space d) :=
  ∑ j : B.J, (B.amp j/√d) * field (atom (band B.l j)) (B.firstAt x j) z

noncomputable def largeField (x : B.E) (z : Space d) :=
  ∑ j : B.J, (B.amp j/√d) * field (PowerMarginFields.square (band B.l j)) (B.secondAt x j) z

noncomputable def scene (τ : ℝ) (x : B.E) (e : Entry d) :=
  PowerMarginValley.target (B.smallField x) (B.largeField x) (B.direction x) e.1 (offset A τ e)

lemma first_eq (hd : 0 < d) (x : B.E) (e : Entry d) (j : B.J) :
    let z := offset A τ e
    let v := cutoff z
    ⟪side d B.I j true (B.amp j • paint B.m B.g (band B.l j) v z),x⟫ =
      √d * (v*(B.amp j/√d * field (atom (band B.l j)) (B.firstAt x j) z)) := by
  intro z v
  rw [show ⟪side d B.I j true _,x⟫ = ⟪B.amp j • paint B.m B.g (band B.l j) v z,B.firstAt x j⟫
    from (LinearMap.adjoint_inner_right _ _ _).symm,paint,real_inner_smul_left,
    real_inner_smul_left,field]
  field_simp

lemma second_eq (hd : 0 < d) (x : B.E) (e : Entry d) (j : B.J) :
    let z := offset A τ e
    let v := cutoff z
    ⟪area d B.I j (B.amp j • quad (paint B.m B.g (band B.l j) v z)),x⟫ =
      √d * (v^2*(B.amp j/√d * field (PowerMarginFields.square (band B.l j))
        (B.secondAt x j) z)) := by
  intro z v
  rw [show ⟪area d B.I j _,x⟫ =
    ⟪B.amp j • quad (paint B.m B.g (band B.l j) v z),B.secondAt x j⟫
    from (LinearMap.adjoint_inner_right _ _ _).symm,paint_quad,real_inner_smul_left,
    real_inner_smul_left,field]
  field_simp

lemma main_eq (hd : 0 < d) (x : B.E) (e : Entry d) :
    let v := cutoff (offset A τ e)
    ⟪main d B.J B.I (v^2 • e.1),x⟫ = √d * (v^2*⟪e.1,B.direction x⟫) := by
  intro v
  rw [show ⟪main d B.J B.I _,x⟫ = ⟪v^2 • e.1,B.principal x⟫
    from (LinearMap.adjoint_inner_right _ _ _).symm,real_inner_smul_left,direction,
    real_inner_smul_right]
  field_simp

end Grid

end LongTails.Proofs.PowerMarginBackdrop
