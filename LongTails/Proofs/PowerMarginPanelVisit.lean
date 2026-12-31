import LongTails.Proofs.PowerMarginPanelClusters
import LongTails.Proofs.PowerMarginPanelSum

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginErosion
open scoped Classical

variable {D : Decoder k d} {L r v : ℝ}
    {B : Grid k d} {P : Memory k d} {x : Point d}

lemma visit_total (hL : 0 < L) (hr : 0 < r) (hv : 0 < v)
    (ht : 2*(2*r/v) ≤ (2^20*L^8)⁻¹)
    (hw : ∀ G, ((D.find P x B G).card:ℝ) ≤ L^8)
    {f : Grid k d → ℝ} (hf : Light f) (hp : Past P f) (δ : ℝ) (y : Grid k d) :
    (∑ J : Finset (Fin k), weight δ J *
      ∫ Z in visit B y (permit D P x J r) v, f Z ∂stdGaussian (Grid k d)) ≤
      exp (δ^2*2^22*L^8)*(∫ Z, f Z ∂stdGaussian (Grid k d)) := by
  let t := 2*(2*r/v)
  let w (J : Finset (Fin k)) := weight δ J*t^(J.card-1)
  let S (J : Finset (Fin k)) := visit B y (pool D P x J) v
  have h (Z : Grid k d) : (∑ J, if Z ∈ S J then w J else 0) ≤ exp (δ^2*2^22*L^8) := by
    refine le_trans ?_ (priced hL (by positivity) ht _ (hw (y+v • Z)))
    apply le_of_eq
    refine sum_congr rfl fun J _ => ?_
    by_cases h : J ⊆ D.find P x B (y+v • Z)
    · rw [ite_eq_left h,ite_eq_left (show Z ∈ S J from h)]
    rw [ite_eq_right h,ite_eq_right (show Z ∉ S J from h)]
  refine le_trans ?_ (combine hf w S (fun J => visit_meas _ _ (pool_meas _ _ _ _)) _ h)
  apply sum_le_sum
  intro J _
  unfold w
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (price_visit _ _ _ _ _ _ hf hp hr hv) (weight_nn _ _)

end LongTails.Proofs.PowerMarginPanel
