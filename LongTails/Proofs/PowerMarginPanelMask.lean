import LongTails.Proofs.PowerMarginOrbitEntropy
import LongTails.Proofs.PowerMarginPanelRows
import LongTails.Proofs.PowerMarginPanelTurn

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit PowerMarginErosion

abbrev Mask (k d : ℕ) := Fin k → Bits d

namespace Mask

variable (z : Mask k d) (A B : Grid k d)

noncomputable def twist (z : Mask k d) (B : Grid k d) : Grid k d :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => if z i j then B i j else -B i j

lemma twist_apply (i : Fin k) (j : Fin d) :
    twist z B i j = if z i j then B i j else -B i j := rfl

lemma twist_norm : ‖twist z B‖ = ‖B‖ := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply sum_congr rfl
  intro i _
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply sum_congr rfl
  intro j _
  rw [twist_apply]; split <;> simp

lemma twice : twist z (twist z B) = B := by
  ext i j
  simp only [twist_apply]
  split <;> simp

noncomputable def iso (z : Mask k d) : Grid k d ≃ₗᵢ[ℝ] Grid k d where
  toFun := twist z
  invFun := twist z
  left_inv := twice z
  right_inv := twice z
  norm_map' := twist_norm z
  map_add' X Y := by
    ext i j
    simp only [PiLp.add_apply,twist_apply]
    split <;> ring
  map_smul' c X := by
    ext i j
    simp only [PiLp.smul_apply,twist_apply,RingHom.id_apply,smul_eq_mul]
    split <;> ring

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma twist_int {g : Grid k d → ℝ} (hg : Measurable g) :
    (∫ B, g (twist z B) ∂stdGaussian (Grid k d)) = ∫ B, g B ∂stdGaussian (Grid k d) := by
  have he := integral_map (μ:=stdGaussian (Grid k d))
    (show AEMeasurable (iso z) _ from by fun_prop) hg.aestronglyMeasurable
  rw [stdGaussian_map] at he
  exact he.symm

end Mask

end LongTails.Proofs.PowerMarginPanel
