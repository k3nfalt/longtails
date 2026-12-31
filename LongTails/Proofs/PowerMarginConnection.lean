import LongTails.Proofs.PowerMarginFold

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

lemma joined (hd : 0 < d) (x : B.E) (e : Entry d) :
    let z := offset A τ e
    let v := cutoff z
    ⟪main d B.J B.I (v^2 • e.1),x⟫ +
      ∑ j : B.J, (⟪side d B.I j true (B.amp j • paint B.m B.g (band B.l j) v z),x⟫ +
        ⟪area d B.I j (B.amp j • quad (paint B.m B.g (band B.l j) v z)),x⟫) =
      √d * (B.scene A τ x e - Request.foundation d A τ e) := by
  have hu := B.main_eq (τ:=τ) A hd x e
  have hv := B.first_eq (τ:=τ) A hd x e
  have hw := B.second_eq (τ:=τ) A hd x e
  dsimp only at hu hv hw ⊢
  simp_rw [hu,hv,hw]
  rw [sum_add_distrib]
  simp only [scene,PowerMarginValley.target,Request.foundation,smallField,largeField,←mul_sum]
  ring

lemma gap_eq (hd : 0 < d) (x : B.E) (i : Fin n) (t : Tape n) :
    (B.expmt Q A ht M).gap i t x =
      √d * (B.scene A τ x (Q.x i t true) - B.scene A τ x (Q.x i t false)) := by
  have hh := B.joined (τ:=τ) A hd x (Q.x i t true)
  have hg := B.joined (τ:=τ) A hd x (Q.x i t false)
  dsimp only at hh hg
  rw [Forest.gap]
  simp only [expmt,PowerMarginSlots.join,X,Y,Z,tile,Q.tile_eq A ht,Q.value_eq A ht,
    smul_sub,map_sub,inner_add_left,inner_sub_left,sum_inner,sum_add_distrib,sum_sub_distrib]
  simp only [sum_add_distrib] at hh hg
  linarith only [hh,hg]

end Grid

end LongTails.Proofs.PowerMarginBackdrop
