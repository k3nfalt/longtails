import LongTails.Proofs.GaussNewton.SecularModel
import LongTails.Proofs.GaussNewton.AffineSystems

open Filter Set WithLp
open scoped Topology RealInnerProductSpace
open LongTails.Proofs.GaussNewtonWoodbury
open GaussNewtonJMLR
namespace GaussNewtonJMLR.Spectral.Diagonalization
noncomputable section
variable {E Y ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {J : E →L[ℝ] Y} (D : Diagonalization J ι)

def pseudoinverse (r : Y) : E := J.adjoint (D.dual r 0)

private theorem adjoint_eq {u v : Y}
    (h : ∀ i, D.value i ≠ 0 → D.basis.repr u i = D.basis.repr v i) : J.adjoint u = J.adjoint v := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← norm_eq_zero, ← sq_eq_zero_iff, Affine.gram_form D]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : D.value i = 0 <;> simp [hi, h, PiLp.sub_apply]

private def rangeDual (r : Y) (t : ℝ) : Y :=
  D.basis.repr.symm (toLp 2 fun i ↦ if D.value i = 0 then 0 else D.basis.repr r i / (D.value i+t))

private theorem adjoint_rangeDual (r : Y) (t : ℝ) : J.adjoint (D.rangeDual r t) = J.adjoint (D.dual r t) := by
  apply D.adjoint_eq
  intro i hi
  simp [rangeDual,hi]

theorem tendsto_step_zero (r : Y) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then step J ht r else -D.pseudoinverse r)
      (𝓝[>] 0) (𝓝 (-D.pseudoinverse r)) := by
  have coords : ContinuousAt (fun t : ℝ ↦ fun i ↦
      if D.value i = 0 then 0 else D.basis.repr r i / (D.value i+t)) 0 := by
    apply continuousAt_pi.mpr
    intro i
    by_cases h : D.value i = 0
    · simpa only [h,ite_true] using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0:ℝ)) 0)
    · simp only [h,ite_false]
      exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simpa using h)
  have cont : ContinuousAt (D.rangeDual r) 0 :=
    D.basis.repr.symm.continuous.continuousAt.comp ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).continuousAt.comp coords)
  have hcont := (J.adjoint.continuous.continuousAt.comp cont).neg
  have hlim : Tendsto (fun t ↦ -J.adjoint (D.rangeDual r t)) (𝓝[>] 0) (𝓝 (-D.pseudoinverse r)) := by
    change Tendsto _ _ (𝓝 (-J.adjoint (D.dual r 0)))
    rw [← D.adjoint_rangeDual r 0]
    exact hcont.continuousWithinAt
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (α := ℝ) (s := Ioi 0) (a := 0)] with t ht
  change 0 < t at ht
  simp [ht,D.step_eq,D.adjoint_rangeDual]

private theorem normal_pseudoinverse (r : Y) : J.adjoint (r + J (-D.pseudoinverse r)) = 0 := by
  rw [← map_zero J.adjoint]
  apply D.adjoint_eq
  intro i hi
  simp [pseudoinverse,D.gram,PiLp.add_apply,PiLp.neg_apply]
  field_simp
  ring

theorem least_squares_identity (r : Y) (v : E) :
    ‖r+J v‖^2 = ‖r+J (-D.pseudoinverse r)‖^2 + ‖J (v - (-D.pseudoinverse r))‖^2 := by
  let h := -D.pseudoinverse r
  have he : r+J v = (r+J h)+J (v-h) := by rw [map_sub]; abel
  rw [he,norm_add_sq_real, ← J.adjoint_inner_left, D.normal_pseudoinverse,inner_zero_left]
  ring

theorem minimum_norm_least_squares (r : Y) :
    let h := -D.pseudoinverse r
    IsMinOn (fun v ↦ ‖r+J v‖) univ h ∧
      ∀ v, IsMinOn (fun w ↦ ‖r+J w‖) univ v → ‖h‖ ≤ ‖v‖ ∧ (‖h‖ = ‖v‖ → v = h) := by
  let h := -D.pseudoinverse r
  have hmin : IsMinOn (fun v ↦ ‖r+J v‖) univ h := by
    intro v _
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (D.least_squares_identity r v).symm
  refine ⟨hmin,fun v hv ↦ ?_⟩
  have he : ‖r+J h‖ = ‖r+J v‖ := le_antisymm (hmin (mem_univ v)) (hv (mem_univ h))
  have hz : J (v-h) = 0 := by
    have hs := D.least_squares_identity r v
    change ‖r+J v‖^2 = ‖r+J h‖^2+‖J (v-h)‖^2 at hs
    change ‖r+J h‖ = ‖r+J v‖ at he
    rw [he] at hs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hort : inner ℝ h (v-h) = 0 := by
    change inner ℝ (-J.adjoint (D.dual r 0)) (v-h) = 0
    rw [inner_neg_left,J.adjoint_inner_left,hz,inner_zero_right,neg_zero]
  have hp := norm_add_sq_real h (v-h)
  rw [add_sub_cancel h v,hort] at hp
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖v-h‖]),?_⟩
  intro heq
  change ‖h‖ = ‖v‖ at heq
  rw [heq] at hp
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

theorem value_ge_nondegeneracy {μ : ℝ} (nd : ∀ y, μ*‖y‖^2 ≤ ‖J.adjoint y‖^2) (i : ι) :
    μ ≤ D.value i := by
  classical
  have he := D.gram (D.basis i) i
  rw [D.basis.repr_apply_apply,← J.adjoint_inner_left,real_inner_self_eq_norm_sq,
    D.basis.repr_apply_apply,real_inner_self_eq_norm_sq,D.basis.orthonormal.norm_eq_one,one_pow,mul_one] at he
  simpa [he,D.basis.orthonormal.norm_eq_one] using nd (D.basis i)

theorem nondegenerate_zero_shift (r : Y) {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β)
    (nd : ∀ y, μ*‖y‖^2 ≤ ‖J.adjoint y‖^2) (small : β*‖r‖ ≤ μ) :
    Secular.perp (D.basis.repr r) D.value = 0 ∧ β*‖D.dual r 0‖ ≤ 1 := by
  have lo := D.value_ge_nondegeneracy nd
  refine ⟨(D.consistent_iff r).mpr (fun i hi ↦ ((hμ.trans_le (lo i)).ne' hi).elim),?_⟩
  have hnorm : (μ*‖D.dual r 0‖)^2 ≤ ‖r‖^2 := by
    rw [mul_pow, D.dual_norm, ← D.total_eq]
    unfold Secular.moment Secular.total
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := hμ.trans_le (lo i)
    have hsq := (sq_le_sq₀ hμ.le hi.le).mpr (lo i)
    simp only [add_zero]
    rw [mul_div_assoc',div_le_iff₀ (sq_pos_of_pos hi)]
    nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (D.basis.repr r i))]
  have hl := (sq_le_sq₀ (mul_nonneg hμ.le (norm_nonneg _)) (norm_nonneg _)).mp hnorm
  apply (mul_le_mul_iff_right₀ hμ).mp
  nlinarith only [small,mul_le_mul_of_nonneg_left hl hβ.le]

end
end GaussNewtonJMLR.Spectral.Diagonalization
