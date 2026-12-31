import LongTails.Proofs.PowerMarginReserve
import LongTails.Proofs.PowerMarginFrame

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginPacking

open PowerMarginReserve PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginFrame

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} (F : Forest n E)

noncomputable def basis (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] := stdOrthonormalBasis ℝ V

abbrev ArraySpace (n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  PiLp 2 (fun _ : Tape n => PiLp 2 (fun _ : Fin (finrank ℝ V) => V))

noncomputable def enlist :
    (Tape n → V →ₗ[ℝ] V) →ₗ[ℝ] ArraySpace n V where
  toFun D := WithLp.toLp 2 fun t => WithLp.toLp 2 fun j =>
    √(weight F n t) • LinearMap.adjoint (D t) (basis V j)
  map_add' D G := by ext t j; simp [smul_add]
  map_smul' a D := by ext t j; simp [smul_comm _ a]

lemma entries (D G : Tape n → V →ₗ[ℝ] V) :
    ⟪enlist F D,enlist F G⟫ = ∑ t, weight F n t *
      ∑ j, ⟪LinearMap.adjoint (D t) (basis V j),LinearMap.adjoint (G t) (basis V j)⟫ := by
  simp only [enlist,LinearMap.coe_mk,AddHom.coe_mk,PiLp.inner_apply,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
    sq_sqrt (alive F n le_rfl _).le,mul_sum]

lemma trace (U : Submodule ℝ V) : ∑ j, ‖U.starProjection (basis V j)‖^2 =
    (finrank ℝ U : ℝ) := by
  let X := basis V
  let Y := basis U
  have he (j) : ‖U.starProjection (X j)‖^2 =
      ∑ i, ⟪(Y i : V),X j⟫^2 := by
    have hi i : ⟪Y i,U.orthogonalProjectionOnto (X j)⟫ = ⟪(Y i : V),X j⟫ := by
      change ⟪(Y i : V),U.starProjection (X j)⟫ = _
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Y i).property]
    simp_rw [← hi,Y.sum_sq_inner_right]
    rfl
  change ∑ j, ‖U.starProjection (X j)‖^2 = _
  simp_rw [he]
  rw [sum_comm]
  simp only [X.sum_sq_inner_left,Submodule.norm_coe,Y.orthonormal.1,one_pow]
  simp

lemma rank_cost (D : V →ₗ[ℝ] V) {B : ℝ} (h : ∀ x, ‖D x‖ ≤ B*‖x‖)
    {U : Submodule ℝ V} (hu : ∀ x, D x ∈ U) :
    ∑ j, ‖LinearMap.adjoint D (basis V j)‖^2 ≤ B^2 * finrank ℝ U := by
  rw [← trace U,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_pow]
  let x := LinearMap.adjoint D (basis V j)
  rcases (norm_nonneg x).eq_or_lt with hx|hx
  · change ‖x‖^2 ≤ _
    rw [← hx]; simpa using sq_nonneg (B * ‖U.starProjection (basis V j)‖)
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ hx
  change ‖x‖ * ‖x‖ ≤ _
  rw [← sq,← real_inner_self_eq_norm_sq,show ⟪x,x⟫ = ⟪basis V j,D x⟫ from
    LinearMap.adjoint_inner_left D x (basis V j)]
  have he : ⟪U.starProjection (basis V j),D x⟫ = ⟪basis V j,D x⟫ := by
    rw [Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr (hu x)]
  rw [← he]
  exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (h x)
    (norm_nonneg _)).trans_eq (by ring))

lemma weighed {D : Fin n → Tape n → V →ₗ[ℝ] V} {B R : ℝ} (hB : 0 ≤ B)
    (hd : ∀ t, Family (fun i => D i t) B)
    {U : Tape n → Submodule ℝ V} (hu : ∀ i t x, D i t x ∈ U t)
    (hr : ∑ t, weight F n t * finrank ℝ (U t) ≤ R) :
    Checked (fun i => enlist F (D i)) (B*√R) := by
  intro u he
  let G := ∑ i : Fin n, u i • D i
  have hg t x : G t x ∈ U t := by
    simp only [G,Finset.sum_apply,Pi.smul_apply,LinearMap.sum_apply,LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu _ _ _)
  have hh t x : ‖G t x‖ ≤ B*‖x‖ := by
    simpa only [G,combine,Finset.sum_apply,Pi.smul_apply,LinearMap.sum_apply,LinearMap.smul_apply]
      using hd t x u he
  have hp : 0 ≤ R := le_trans (sum_nonneg fun t _ =>
    mul_nonneg (alive F n le_rfl t).le (Nat.cast_nonneg _)) hr
  have eq : combine u (fun i => enlist F (D i)) = enlist F G := by
    simp only [G,combine,map_sum,map_smul]
  rw [eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hp,← real_inner_self_eq_norm_sq,entries]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  simp only [real_inner_self_eq_norm_sq]
  rw [mul_left_comm (B^2)]
  exact mul_le_mul_of_nonneg_left (rank_cost _ (hh t) (hg t)) (alive F n le_rfl t).le

end LongTails.Proofs.PowerMarginPacking
