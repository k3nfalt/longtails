import LongTails.Proofs.FractionalPolar
import LongTails.Proofs.FractionalTriangle

noncomputable section

open Finset Matrix LongTails.Algorithms.Fractional
open scoped Real RealInnerProductSpace

namespace LongTails.Proofs.Fractional

variable {n d : ℕ} {p : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mix (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → E) (i : Fin n) : E :=
  ∑ j, A i j • x j

lemma mix_mul (A B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → E) :
    mix (A * B) x = mix A (mix B x) := by
  ext i
  simp only [mix, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [sum_comm]

lemma mix_smul (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → E) (t : ℝ) :
    mix A (fun j => t • x j) = fun i => t • mix A x i := by
  ext i
  simp only [mix, Finset.smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

lemma mix_adjoint (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → E) :
    ∑ i, ⟪mix A x i, y i⟫ = ∑ i, ⟪x i, mix Aᵀ y i⟫ := by
  simp only [mix, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    transpose_apply]
  rw [sum_comm]

lemma phase_energy {A : Matrix (Fin n) (Fin n) ℝ} (ha : IsUnit A) (x : Fin n → E) :
    ∑ i, ‖mix (phase A) x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [mix_adjoint, ← mix_mul, phase_orthogonal ha]
  simp [mix, Matrix.one_apply]

lemma mix_coord (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (j : Fin d) :
    mix A x i j = (A *ᵥ fun k => x k j) i := by
  change EuclideanSpace.proj j (∑ k, A i k • x k) = _
  rw [map_sum]
  simp [Matrix.mulVec, dotProduct]

lemma phase_angle (hp : 0 < p) (hp' : p < 1) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Real.cos (p * (π / 2)) * (∑ i, ‖x i‖ ^ 2) ≤
      ∑ i, ⟪x i, mix (phase (triangle p n)) x i⟫ := by
  simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Real.inner_apply, mix_coord]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun i j =>
    x i j * ((phase (triangle p n)) *ᵥ fun k => x k j) i), Finset.mul_sum]
  apply sum_le_sum
  intro j _
  exact phase_lower (tri_unit p n) (form_sector hp hp') (fun i => x i j)

lemma phase_pairing (hp : 0 < p) (hp' : p < 1) {a : ℝ} (ha : 0 ≤ a)
    (x f : Fin n → EuclideanSpace ℝ (Fin d)) (he : ∀ i, ‖x i - f i‖ ≤ a * ‖x i‖) :
    (Real.cos (p * (π / 2)) - a) * (∑ i, ‖x i‖ ^ 2) ≤
      ∑ i, ⟪f i, mix (phase (triangle p n)) x i⟫ := by
  let y := mix (phase (triangle p n)) x
  have hh : ∑ i, ⟪x i - f i, y i⟫ ≤ ∑ i, a / 2 * (‖x i‖ ^ 2 + ‖y i‖ ^ 2) := by
    refine sum_le_sum fun i _ => ?_
    have h := (real_inner_le_norm (x i - f i) (y i)).trans
      (mul_le_mul_of_nonneg_right (he i) (norm_nonneg _))
    nlinarith only [h, mul_nonneg ha (sq_nonneg (‖x i‖ - ‖y i‖))]
  simp only [inner_sub_left, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, y, phase_energy (tri_unit p n)] at hh
  linarith only [hh, phase_angle hp hp' x]

end LongTails.Proofs.Fractional
