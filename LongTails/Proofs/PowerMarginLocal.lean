import LongTails.Proofs.PowerMarginReceipt
import LongTails.Proofs.PowerMarginBand
import LongTails.Proofs.PowerMarginSpin

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

lemma localized (m : Model) (hs : Shape w b) (hr : 0 < r) (hw : w ≤ 2)
    (p : Posterior E) (v : E) (c : ℝ)
    (hu : ∃ u, p.Calm u ∧ r/2 ≤ ⟪v,u⟫) :
    (∫ x, p.f x * (tone m w b (⟪v,x⟫ + c))^2 ∂stdGaussian E) ≤
      6144*m.δ^2*w^2/r * ∫ x, p.f x ∂stdGaussian E := by
  obtain ⟨u,⟨hn,s,hd,hi,hc⟩,hv⟩ := hu
  have h := hs.hw
  let a := w⁻¹ • v
  let k (x : E) := 1 / (1 + (⟪a,x⟫ + c/w)^2)
  have hki : Integrable k (stdGaussian E) := by
    refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold k; fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < k x by unfold k; positivity)]
    exact (div_le_iff₀ (by positivity : 0 < 1 + (⟪a,x⟫ + c/w)^2)).mpr
      (by nlinarith [sq_nonneg (⟪a,x⟫ + c/w)])
  have hp : Integrable (fun x => k x * ⟪a,u⟫ * p.f x) (stdGaussian E) :=
    (hki.mul_const _).mul_bdd (c:=1) p.int.aestronglyMeasurable (ae_of_all _ p.hb)
  let C := 768*m.δ^2*w^2/r
  have he : 6144*m.δ^2*w^2/r = C * 8 := by unfold C; ring
  rw [he,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (PowerMarginSlab.concentration hn p.hd p.hn p.hb hd hi hc a (c/w))
    (show 0 ≤ C by unfold C; positivity))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (p.hn x) (sq_nonneg _)) (hp.const_mul C) (ae_of_all _ fun x => ?_)
  change p.f x * _ ≤ C * (k x * ⟪a,u⟫ * p.f x)
  rw [mul_comm (p.f x),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((pinch m hs hw _).trans ?_) (p.hn x)
  have he' : (⟪v,x⟫ + c)/w = ⟪a,x⟫ + c/w := by
    unfold a; rw [add_div,real_inner_smul_left,div_eq_inv_mul]
  rw [he']
  have hx : 384*m.δ^2*w ≤ C * ⟪a,u⟫ := by
    unfold a C
    rw [real_inner_smul_left]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity))
    field_simp
    ring
  rw [mul_left_comm C,mul_comm (k x)]
  exact mul_le_mul_of_nonneg_right hx (by positivity)

end LongTails.Proofs.PowerMarginBand
