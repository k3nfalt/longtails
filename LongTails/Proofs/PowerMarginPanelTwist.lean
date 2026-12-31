import LongTails.Proofs.PowerMarginPanelMask

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit PowerMarginErosion

namespace Mask

variable (z : Mask k d) (A B : Grid k d) (σ : ℝ)

noncomputable def view (A B : Grid k d) (σ : ℝ) (z : Mask k d) :=
  (normer σ)⁻¹ • A + (σ/normer σ) • twist z B

noncomputable def target (σ : ℝ) (x : Point d) (G : Grid k d) :=
  (normer σ / σ)^2 * ‖(∑ i, G i) - x‖^2

lemma target_eq (hσ : 0 < σ) (x : Point d) :
    -target σ x (view A B σ z) =
    loss (fun i j => A i j / σ) (fun i j => B i j) (fun j => normer σ / σ * x j) z := by
  have he (i : Fin k) (j : Fin d) :
      normer σ / σ * view A B σ z i j = flipValue (A i j / σ) (B i j) (z i j) := by
    have := normer_pos σ
    simp only [view,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,twist_apply,flipValue]
    split <;> field_simp
    ring
  rw [target,EuclideanSpace.real_norm_sq_eq,mul_sum,loss]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [←mul_pow,PiLp.sub_apply,WithLp.ofLp_sum,Finset.sum_apply,mul_sub,mul_sum]
  simp_rw [he]

lemma target_fund (hσ : 0 < σ) (x : Point d) :
    pressure (fun z => -target σ x (view A B σ z)) ≤ allowance (fun i j => B i j) := by
  simp_rw [target_eq _ _ _ _ hσ]
  exact terminal _ _ _

end Mask

end LongTails.Proofs.PowerMarginPanel
