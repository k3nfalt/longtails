import LongTails.Proofs.SeparableLogisticCornerSlack
import LongTails.Proofs.SeparableLogisticTriple
import LongTails.Proofs.SeparableLogisticCriticalRegion

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCriticalAngle

open SeparableLogisticTrajectory SeparableLogisticTriple SeparableLogisticCriticalRegion SeparableLogisticCornerGeometry
open SeparableLogisticCriticalSegment

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma angle (x : ι → E) {i j k : ι} (C : Triple i j k) {B θ δ a b q c d : ℝ} (t : ℕ)
    (hB : 0<B) (hθ : 0<θ) (he : 1/(B*θ)≤δ) (hθδ : θ≤δ)
    (ht : 1≤t) (hx : ∀ l,‖x l‖≤1)
    (hc : c≤33/4+d) (hd : 0≤d) (hC : Cone (x i) (x j) (x k) c)
    (H : Estimates (x i) (x j) (x k) a b q) (hi : 19/20≤‖x i‖^2) (hj : 19/20≤‖x j‖^2)
    (hxy : -(1/40:ℝ)≤⟪x i,x j⟫) (hfirst : score x B 1 k≤δ)
    (hq : coeff x B t k≤3/2+δ) (hsmall : weight x B t j≤1/100)
    (hk : weight x B t k≤θ) (hit : θ≤weight x B t j) (hnext : θ≤weight x B (t+1) i) :
    -(40*(δ+d))≤⟪x i,x j⟫ := by
  have hδ : 0≤δ := hθ.le.trans hθδ
  by_cases h : 0≤⟪x i,x j⟫
  · linarith
  let ρ := -⟪x i,x j⟫
  let A := ‖(2:ℝ)⁻¹ • (x i+x j)‖^2
  let D := -⟪x i+x j,x k⟫
  let Z := ‖x k‖^2
  have hp : 0≤ρ := by dsimp only [ρ]; linarith
  have hu (l) : ‖x l‖^2≤1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hx l) 2
  have eA : 4*A=‖x i‖^2+‖x j‖^2-2*ρ := by
    dsimp only [A,ρ]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0<(2:ℝ)⁻¹),mul_pow,norm_add_sq_real]; ring
  have eD : D= -⟪x i,x k⟫-⟪x j,x k⟫ := by dsimp only [D]; rw [inner_add_left]; ring
  have hD : 0<D := by linarith only [eD,H.xz.2,H.yz.2]
  have hD' : D≤1 := by linarith only [eD,H.xz.1,H.yz.1]
  have ha : 9/20≤A := by dsimp only [ρ] at eA; linarith only [eA,hxy,hi,hj]
  have hb : 2*A≤1-ρ := by linarith only [eA,hu i,hu j]
  have hz : Z≤D+2*δ := by
    rw [C.first,inner_add_left,real_inner_self_eq_norm_sq] at hfirst
    dsimp only [Z,D]; linarith only [hfirst]
  have hc' : Cone (x i) (x j) (x k) (33/4+d) := by
    intro u v w hu hv hw
    exact (hC u v w hu hv hw).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  have hh := gap (Z:=Z+d) ha (by linarith only [hb,hp]) hp (add_nonneg hδ hd) hb
    (by linarith only [hz,hd] : Z+d≤D+2*(δ+d))
    (SeparableLogisticCornerSlack.relaxed_segment (x i) (x j) (x k) hc' rfl rfl rfl ha
      (by linarith only [hb,hp]) (hu k) hD hd)
  have hf : 2*A-3*D/2-δ≤score x B t i+score x B t j := by
    have ei : 0≤‖x i‖^2+⟪x i,x j⟫ := by linarith only [hi,hxy]
    have ej : 0≤‖x j‖^2+⟪x i,x j⟫ := by linarith only [hj,hxy]
    have eu := mul_le_mul_of_nonneg_right hq hD.le
    dsimp only [score]; rw [C.form x B t]
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      show ⟪x j,x i⟫=⟪x i,x j⟫ from real_inner_comm _ _,show ⟪x k,x i⟫=⟪x i,x k⟫ from real_inner_comm _ _,
      show ⟪x k,x j⟫=⟪x j,x k⟫ from real_inner_comm _ _]
    rw [eD] at eu hD'
    dsimp only [ρ] at eA
    nlinarith only [eA,eD,eu,mul_le_mul_of_nonneg_left hD' hδ,
      mul_le_mul_of_nonneg_right (initial_weight x B t ht i) ei,mul_le_mul_of_nonneg_right (initial_weight x B t ht j) ej]
  have hj' := (margin_touched x hB hθ t j hit).trans he
  have hi' := (margin_touched x hB hθ (t+1) i hnext).trans he
  change score x B (t+1) i≤δ at hi'
  change score x B t j≤δ at hj'
  rw [C.update,real_inner_self_eq_norm_sq,show ⟪x j,x i⟫=⟪x i,x j⟫ from real_inner_comm _ _,
    show ⟪x k,x i⟫=⟪x i,x k⟫ from real_inner_comm _ _] at hi'
  have hpos (l) : 0≤weight x B t l := Real.sigmoid_nonneg _
  dsimp only [ρ] at hh hp
  nlinarith only [hf,hh,hi',hj',mul_le_mul_of_nonneg_right hsmall hp,mul_nonneg (hpos i) (sq_nonneg ‖x i‖),
    mul_le_mul_of_nonneg_left H.xz.1 (hpos k),hk,hθδ,hδ,hd]

end LongTails.Proofs.SeparableLogisticCriticalAngle
