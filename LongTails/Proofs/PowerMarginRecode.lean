import LongTails.Proofs.PowerMarginRequest

open Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginRequest

open PowerMarginPrefix PowerMarginArray PowerMarginHash PowerMarginReport
  PowerMarginLogBook PowerMarginRegistry PowerMarginExposure PowerMarginTerrain PowerMarginValley

variable {d n : ℕ} {τ : ℝ}

namespace Request

variable (Q : Request n d) (A : Space d →L[ℝ] Space d) (ht : 0 < τ)

lemma value_eq (i : Fin n) (t : Tape n) (o : Bool) :
    (Q.chart A ht).value i t o =
      cutoff (offset A τ (Q.x i t o))^2 • (Q.x i t o).1 := by
  simp only [Chart.value,chart,path,get]
  unfold keep
  split
  · rfl
  next hh =>
    have hx : cutoff (offset A τ (Q.x i t o)) = 0 := by
      simp [cutoff,HsProfile.cut_of_nonpos
        (by nlinarith : 1-4*‖offset A τ (Q.x i t o)‖^2 ≤ 0)]
    rw [hx]
    simp

lemma tile_eq (m g : ℕ) (h : ℝ) (i : Fin n) (t : Tape n) (o : Bool) :
    (Q.chart A ht).tile m g h i t o =
      paint m g h (cutoff (offset A τ (Q.x i t o))) (offset A τ (Q.x i t o)) := by
  simp only [Chart.tile,chart,path,get]
  unfold keep
  split
  · rfl
  next hh =>
    have hx : cutoff (offset A τ (Q.x i t o)) = 0 := by
      simp [cutoff,HsProfile.cut_of_nonpos
        (by nlinarith : 1-4*‖offset A τ (Q.x i t o)‖^2 ≤ 0)]
    simp [paint,hx]

lemma value_known (i : Fin n) : Past i ((Q.chart A ht).value i) := by
  intro t u he
  funext o
  rw [value_eq,value_eq,Q.past _ _ _ he]

lemma tile_known (m g : ℕ) (h : ℝ) (i : Fin n) : Past i ((Q.chart A ht).tile m g h i) := by
  intro t u he
  funext o
  rw [tile_eq,tile_eq,Q.past _ _ _ he]

noncomputable def foundation (d : ℕ) (A : Space d →L[ℝ] Space d) (τ : ℝ) (x : Entry d) :=
  268435456*√(1+‖offset A τ x‖^2) + (1/1024:ℝ)*‖x.1‖^2

end Request

end LongTails.Proofs.PowerMarginRequest
