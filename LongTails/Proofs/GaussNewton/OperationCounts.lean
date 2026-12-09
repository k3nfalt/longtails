import LongTails.Proofs.GaussNewton.CGModel
import LongTails.Proofs.GaussNewton.Sketch

namespace GaussNewtonJMLR.Implementation
open Finset Real
noncomputable section
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem global_phase_products {N : ℕ} (f : Fin N → ℝ) (J : Fin N → E →L[ℝ] Y)
    {L μ B : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hB : ∀ k, ‖J k‖ ≤ B)
    (global : ∀ k, μ/L ≤ f k) :
    let j (k : Fin N) := ⌈(0.63:ℝ)*sqrt (1+‖J k‖^2/(L*f k))⌉₊
    ∑ k, 2*j k ≤ 2*N*⌈(0.63:ℝ)*sqrt (1+B^2/μ)⌉₊ := by
  dsimp only
  have uniform (k : Fin N) : ‖J k‖^2/(L*f k) ≤ B^2/μ := by
    have hg := (div_le_iff₀ hL).mp (global k)
    have hg' : μ ≤ L*f k := by linarith
    have hb' : 0 ≤ B := (norm_nonneg _).trans (hB k)
    exact div_le_div₀ (sq_nonneg _) ((sq_le_sq₀ (norm_nonneg _) hb').mpr (hB k)) hμ hg'
  calc
    _ ≤ ∑ _ : Fin N, 2*⌈(0.63:ℝ)*sqrt (1+B^2/μ)⌉₊ := by
      apply Finset.sum_le_sum
      intro k _
      exact Nat.mul_le_mul_left 2 (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith [uniform k])) (by norm_num)))
    _ = _ := by simp; ring

theorem sketch_condition {η a b : ℝ} (hη : 0 ≤ η) (hd : η < 1)
    (ha : 1/(1+η) ≤ a) (hb : b ≤ 1/(1-η)) :
    b/a ≤ (1+η)/(1-η) := by
  have hp : 0 < 1+η := by linarith
  have hm : 0 < 1-η := by linarith
  have h := (div_le_iff₀ hp).mp ha
  apply (div_le_iff₀ ((one_div_pos.mpr hp).trans_le ha)).mpr
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  nlinarith [(le_div_iff₀ hm).mp hb]

end
end GaussNewtonJMLR.Implementation
