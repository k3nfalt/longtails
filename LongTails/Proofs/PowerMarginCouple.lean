import LongTails.Proofs.PowerMarginReport

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginReport

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking
  PowerMarginDual PowerMarginSpin PowerMarginBand PowerMarginTriangle

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V}

variable (S : Shelf F V) {k : ℕ}

lemma vanishing (hk : k ≤ n) (t : Tape n) (u : E) :
    (∫ x, F.likelihood k t x * ⟪u,rest F k t x⟫ ∂stdGaussian E) = 0 := by
  have hh := against (full F) u hk t (PowerMarginFlow.Flow.const _ (1:ℝ)) (memLp_const _)
    (integrable_const _)
  simpa only [rest_eq,mul_one,mul_zero,integral_zero] using hh

lemma product (hk : k ≤ n) (t : Tape n) (u : E) (v : V) :
    (∫ x, F.likelihood k t x * (⟪u,rest F k t x⟫ * ⟪v,latent S x⟫) ∂stdGaussian E) =
    weight F k t * ⟪u,S.J v⟫ := by
  have hh := PowerMarginSignal.initial (full F) hk t (S.J v) u
  rw [real_inner_comm]
  simp only [rest_eq,self] at hh
  simpa only [PowerMarginDual.coord] using hh

lemma constant (hk : k ≤ n) (t : Tape n) (M : E →ₗ[ℝ] V) (v : V) :
    (∫ x, F.likelihood k t x * ⟪M (rest F k t x),v⟫ ∂stdGaussian E) = 0 := by
  simp_rw [real_inner_comm v,← LinearMap.adjoint_inner_left]
  exact vanishing hk t _

lemma dual (hk : k ≤ n) (t : Tape n) (M : E →ₗ[ℝ] V) (hm : ∀ v, M (S.J v) = v)
    (D : V →ₗ[ℝ] V) :
    (∫ x, F.likelihood k t x * ⟪M (rest F k t x),D (latent S x)⟫ ∂stdGaussian E) =
    weight F k t * ∑ j, ⟪D (basis V j),basis V j⟫ := by
  let a := basis V
  have ht (j : Fin (finrank ℝ V)) (_ : j ∈ univ) := weighted F
    (((rest_nice F k t).const_inner (LinearMap.adjoint M (a j))).integrable_mul
      ((prior S).const_inner (LinearMap.adjoint D (a j)))) k hk t
  simp only [Pi.mul_apply] at ht
  rw [mul_sum]
  have he (j : Fin (finrank ℝ V)) : weight F k t * ⟪D (basis V j),basis V j⟫ =
      ∫ x, F.likelihood k t x * (⟪LinearMap.adjoint M (a j),rest F k t x⟫ *
        ⟪LinearMap.adjoint D (a j),latent S x⟫) ∂stdGaussian E := by
    rw [product S hk t,LinearMap.adjoint_inner_left,hm,LinearMap.adjoint_inner_right]
  simp_rw [he]
  rw [← integral_finsetSum _ ht]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← mul_sum]
  simp only [LinearMap.adjoint_inner_left]
  simp_rw [real_inner_comm (M (rest F k t x)) _]
  rw [a.sum_inner_mul_inner]

end LongTails.Proofs.PowerMarginReport
