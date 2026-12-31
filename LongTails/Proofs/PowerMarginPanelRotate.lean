import LongTails.Proofs.PowerMarginPanelTurn

open MeasureTheory ProbabilityTheory Real

namespace LongTails.Proofs.PowerMarginPanel

open PowerMarginErosion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s σ : ℝ}

lemma rotate_pair (hσ : 0 < σ) (hs : σ ≤ s) {f : E → ℝ} (hf : Light f) :
    (∫ Z, ∫ W, f (σ • W + √(s^2-σ^2) • Z) ∂stdGaussian E ∂stdGaussian E) =
      ∫ W, f (s • W) ∂stdGaussian E := by
  have ht := hσ.trans_le hs
  let a := √(s^2-σ^2)
  have hv : normer (a/σ) = s/σ := by
    have h : a^2 = s^2-σ^2 := sq_sqrt (by nlinarith)
    rw [normer,←sq_eq_sq₀ (by positivity) (by positivity),sq_sqrt (by positivity)]
    field_simp
    linarith
  let g (p : E × E) := f (s • p.2)
  have he := turn_mean (a/σ) (f:=g) (hf.comp (by fun_prop))
  have h₁ : s*(s/σ)⁻¹ = σ := by field_simp
  have h₂ : s*(a/σ/(s/σ)) = a := by field_simp
  simp only [g,hv,integral_const,probReal_univ,one_smul,smul_add,smul_smul,h₁,h₂] at he
  have hh : Light (fun p : E × E => f (σ • p.1 + a • p.2)) := hf.comp (by fun_prop)
  rw [he]
  exact (integral_integral_swap hh.integrable).symm

end LongTails.Proofs.PowerMarginPanel
