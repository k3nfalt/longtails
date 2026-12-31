import LongTails.Proofs.PowerMarginPanelVisit

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginErosion

variable {D : Decoder k d} {L δ r v : ℝ}
    {B y : Grid k d} {P : Memory k d} {x : Point d}

noncomputable def fork (D : Decoder k d) (L δ r : ℝ) (xs : List (Point d))
    (x : Point d) (P : Memory k d) (p : Grid k d × Grid k d) :=
  ∑ J : Finset (Fin k), weight δ J *
    (permit D P x J r).indicator (tally D L δ r xs (store P x J)) p

lemma fork_light (xs : List (Point d)) : Light (fork D L δ r xs x P) :=
  light_sum fun J => light_scale (weight_nn _ J)
    (mask (tally_light _ _ _ _ _ _) (permit_meas _ _ _ _ _))

def Till (D : Decoder k d) (L δ r v : ℝ) (B y : Grid k d) (xs : List (Point d)) (c : ℝ) :=
  ∀ (P : Memory k d) (f : Grid k d → ℝ), Light f → Past P f →
    (∫ Z, f Z*tally D L δ r xs P (B,y+v • Z) ∂stdGaussian (Grid k d)) ≤
      c*∫ Z, f Z ∂stdGaussian (Grid k d)

lemma fork_total (hL : 0 < L) (hr : 0 < r) (hv : 0 < v)
    (ht : 2*(2*r/v) ≤ (2^20*L^8)⁻¹)
    (hw : ∀ G, ((D.find P x B G).card:ℝ) ≤ L^8)
    {f : Grid k d → ℝ} (hf : Light f) (hp : Past P f)
    {xs : List (Point d)} {c : ℝ} (hc : 0 ≤ c) (ih : Till D L δ r v B y xs c) :
    (∫ Z, f Z * fork D L δ r xs x P (B,y+v • Z) ∂stdGaussian (Grid k d)) ≤
      c*(exp (δ^2*2^22*L^8)*(∫ Z, f Z ∂stdGaussian (Grid k d))) := by
  let g (J : Finset (Fin k)) (Z : Grid k d) :=
    (permit D P x J r).indicator (tally D L δ r xs (store P x J)) (B,y+v • Z)
  have hg (J) : Light (g J) :=
    (mask (tally_light _ _ _ _ _ _) (permit_meas _ _ _ _ _)).comp (by fun_prop)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (visit_total hL hr hv ht hw hf hp δ y) hc)
  change (∫ Z, f Z * ∑ J, weight δ J * g J Z ∂stdGaussian (Grid k d)) ≤ _
  rw [Finset.mul_sum,distribute hf (weight δ) hg]
  apply sum_le_sum
  intro J _
  rw [mul_left_comm c (weight δ J)]
  apply mul_le_mul_of_nonneg_left _ (weight_nn _ _)
  let S := visit B y (permit D P x J r) v
  have hs : MeasurableSet S := visit_meas _ _ (permit_meas _ _ _ _ _)
  have h := ih _ _ (mask hf hs) (visited _ _ _ _ _ _ hp)
  rw [integral_indicator hs] at h
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  apply ae_of_all
  intro Z
  dsimp only
  by_cases hz : Z ∈ S
  · rw [Set.indicator_of_mem hz]
    unfold g
    rw [Set.indicator_of_mem (show (B,y+v • Z) ∈ permit D P x J r from hz)]
  rw [Set.indicator_of_notMem hz,zero_mul]
  unfold g
  rw [Set.indicator_of_notMem (show (B,y+v • Z) ∉ permit D P x J r from hz),mul_zero]

end LongTails.Proofs.PowerMarginPanel
