import LongTails.Proofs.RelativeMonotoneEmbedding
import LongTails.Proofs.RelativeMonotoneSpectrum

noncomputable section

open scoped RealInnerProductSpace
open OracleTemplate.HiddenDecompositionResistance

namespace LongTails.Proofs.RelativeMonotone

structure Data (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N : ℕ) where
  H : E →ₗ[ℝ] E
  B : E →ₗ[ℝ] E
  A : E →ₗ[ℝ] E
  u : E
  μ : ℝ
  α : ℝ
  c : ℝ
  R : ℝ
  β : ℝ
  hμ : 0 < μ
  hμ2 : μ ≤ 2
  hα : 0 < α
  hc : 0 < c
  hc1 : c ≤ 1
  hR : 0 < R
  hβ : 0 < β
  small : ((N : ℝ) + 1) * β ≤ 1 / 100
  slack : 256 * ((N : ℝ) + 1) * β ≤ α * c * μ ^ 2
  size : ‖u‖ = R
  shift : ∀ x, A x = μ • x + B x
  sign : ∀ x, 0 ≤ ⟪H x, x⟫
  bound : ∀ x, ‖H x‖ ≤ 2 / c * ‖x‖
  err : ∀ x, ‖B x - H x‖ ^ 2 = α ^ 2 * ‖H x‖ ^ 2
  bnd : ∀ x, ‖B x‖ ≤ 2 * ‖x‖
  far : ∀ x ∈ krylov A (A u) N, R / 2 ≤ ‖u - x‖

namespace Data

variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {N M : ℕ} (d : Data E N)

def flag := spaces d.A (d.A d.u) N

def linear (U : E →ₗᵢ[ℝ] D) : D →ₗ[ℝ] D :=
  d.μ • LinearMap.id + U.toLinearMap.comp (d.H.comp (pull U))

lemma linear_apply (U : E →ₗᵢ[ℝ] D) (x : D) :
    d.linear U x = d.μ • x + U (d.H (pull U x)) := rfl

lemma positive (U : E →ₗᵢ[ℝ] D) (x : D) :
    0 ≤ ⟪U (d.H (pull U x)), x⟫ := by
  rw [pull_inner]
  exact d.sign _

lemma linear_inner (U : E →ₗᵢ[ℝ] D) (x : D) :
    d.μ * ‖x‖ ^ 2 ≤ ⟪d.linear U x, x⟫ := by
  rw [linear_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (d.positive U x)

lemma linear_lower (U : E →ₗᵢ[ℝ] D) (x : D) :
    d.μ * ‖x‖ ≤ ‖d.linear U x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  rw [mul_assoc, ← sq]
  exact (d.linear_inner U x).trans (real_inner_le_norm _ _)

lemma linear_upper (U : E →ₗᵢ[ℝ] D) (x : D) :
    ‖d.linear U x‖ ≤ 4 / d.c * ‖x‖ := by
  rw [linear_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos d.hμ, LinearIsometry.norm_map]
  have hc := d.hc
  have h : d.μ + 2 / d.c ≤ 4 / d.c := by
    field_simp
    nlinarith [d.hμ2, d.hc1]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  rw [add_mul]
  exact add_le_add le_rfl ((d.bound _).trans
    (mul_le_mul_of_nonneg_left (pull_bound U x) (by positivity)))

lemma reserve (U : E →ₗᵢ[ℝ] D) (x : D) :
    ‖d.B (pull U x) - d.H (pull U x)‖ + d.α * d.c * d.μ ^ 2 * ‖x‖ / 8 ≤
      d.α * ‖d.linear U x‖ := by
  have ha := d.hα
  have hc := d.hc
  have hh : d.μ ^ 2 * ‖x‖ ^ 2 + ‖d.H (pull U x)‖ ^ 2 ≤ ‖d.linear U x‖ ^ 2 := by
    rw [linear_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos d.hμ,
      mul_pow, LinearIsometry.norm_map, real_inner_smul_left, real_inner_comm _ x]
    nlinarith [mul_nonneg d.hμ.le (d.positive U x)]
  let a := ‖d.B (pull U x) - d.H (pull U x)‖
  let b := d.α * ‖d.linear U x‖
  have hsq : d.α ^ 2 * (d.μ ^ 2 * ‖x‖ ^ 2) ≤ (b - a) * (b + a) := by
    rw [mul_comm (b - a), ← sq_sub_sq, show a ^ 2 = _ from d.err (pull U x)]
    unfold b
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg d.α)]
  have hab : a ≤ b := by
    have hb : 0 ≤ b := by unfold b; positivity
    nlinarith [show 0 ≤ d.α ^ 2 * (d.μ ^ 2 * ‖x‖ ^ 2) by positivity,
      show 0 ≤ a from norm_nonneg _]
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  have hub : b + a ≤ 8 * d.α * ‖x‖ / d.c := by
    apply le_trans (add_le_add le_rfl hab)
    unfold b
    have := mul_le_mul_of_nonneg_left (d.linear_upper U x) ha.le
    linarith [show 2 * (d.α * (4 / d.c * ‖x‖)) = 8 * d.α * ‖x‖ / d.c by ring]
  apply le_of_mul_le_mul_right _ (show 0 < 8 * d.α * ‖x‖ / d.c by positivity)
  have h := hsq.trans (mul_le_mul_of_nonneg_left hub (sub_nonneg.mpr hab))
  change (a + _) * _ ≤ b * _
  have he : d.α * d.c * d.μ ^ 2 * ‖x‖ / 8 * (8 * d.α * ‖x‖ / d.c) =
      d.α ^ 2 * (d.μ ^ 2 * ‖x‖ ^ 2) := by field_simp
  rw [add_mul, he]
  linarith only [h]

end Data
end LongTails.Proofs.RelativeMonotone
