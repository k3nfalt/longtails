import LongTails.Proofs.GaussNewton.SecularRoot
import LongTails.Proofs.GaussNewton.SpectralStep
import LongTails.Proofs.GaussNewton.Newton

open Set
open scoped RealInnerProductSpace
open LongTails.Proofs.GaussNewtonWoodbury
open GaussNewtonJMLR.Secular
namespace GaussNewtonJMLR.Spectral.Diagonalization
noncomputable section
variable {E Y ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {J : E →L[ℝ] Y} (D : Diagonalization J ι) (r : Y)

theorem coeff_nonzero (hr : r ≠ 0) : ∃ i, D.basis.repr r i ≠ 0 := by
  by_contra! h
  apply hr
  apply D.basis.repr.injective
  ext i
  simpa using h i

theorem total_eq : total (D.basis.repr r) = ‖r‖^2 := by
  rw [← D.basis.repr.norm_map r]
  exact (EuclideanSpace.real_norm_sq_eq _).symm

theorem consistent_iff : perp (D.basis.repr r) D.value = 0 ↔
    ∀ i, D.value i = 0 → D.basis.repr r i = 0 := by
  constructor
  · intro h i hi
    have hterm : (if D.value i = 0 then D.basis.repr r i ^ 2 else 0) ≤
        perp (D.basis.repr r) D.value :=
      Finset.single_le_sum (f := fun j ↦ if D.value j = 0 then D.basis.repr r j ^ 2 else 0)
        (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i)
    simp [h, hi] at hterm
    nlinarith
  · intro h
    unfold perp
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : D.value i = 0 <;> simp [hi, h]

theorem fixed_iff_theta {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (hr : r ≠ 0) :
    t = β * ‖r + J (step J ht r)‖ ↔ theta (D.basis.repr r) D.value t = β := by
  have h := D.residual_norm_sq r ht
  have hm := moment_pos (fun i ↦ add_pos_of_nonneg_of_pos (D.nonneg i) ht)
    (D.coeff_nonzero r hr) 2
  have hs := Real.sqrt_pos.mpr hm
  have hs' : ‖r + J (step J ht r)‖ = t * Real.sqrt (moment (D.basis.repr r) D.value 2 t) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ht.le hs.le)).mp
    rwa [mul_pow, Real.sq_sqrt hm.le]
  rw [hs']
  unfold theta
  constructor
  · intro he
    apply inv_eq_of_mul_eq_one_left
    apply (mul_right_cancel₀ ht.ne')
    nlinarith only [he]
  · rintro rfl
    field_simp [hs.ne']

theorem shift_bounds {β t : ℝ} (hβ : 0 < β) (ht : 0 < t)
    (root : t = β * ‖r + J (step J ht r)‖) :
    β * Real.sqrt (perp (D.basis.repr r) D.value) ≤ t ∧ t ≤ β * ‖r‖ := by
  obtain ⟨lo, hi⟩ := residual_bracket (a := (D.basis.repr r : ι → ℝ)) D.nonneg ht
  rw [← D.residual_norm_sq r ht] at lo hi
  rw [D.total_eq] at hi
  have hlo := Real.sqrt_le_sqrt lo
  rw [Real.sqrt_sq (norm_nonneg _)] at hlo
  rw [root]
  exact ⟨mul_le_mul_of_nonneg_left hlo hβ.le,
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hi) hβ.le⟩

theorem zero_shift (h0 : perp (D.basis.repr r) D.value = 0) {β : ℝ}
    (hβ : 0 < β) (hsmall : β * ‖D.dual r 0‖ ≤ 1) :
    let u := D.dual r 0
    let h := -J.adjoint u
    r + J h = 0 ∧ (∀ v, r + J v = 0 → ‖h‖ ≤ ‖v‖) ∧
    (∀ v, β / 2 * ‖v-h‖^2 ≤ (‖r + J v‖ + β / 2 * ‖v‖^2) - (‖r + J h‖ + β / 2 * ‖h‖^2)) := by
  dsimp only
  have fit := D.residual r 0 (by simpa only [add_zero] using (D.consistent_iff r).mp h0)
  rw [zero_smul] at fit
  have hfit : r = J (J.adjoint (D.dual r 0)) := by rw [map_neg] at fit; exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using fit)
  refine ⟨fit, ?_, undamped_gap r _ hβ.le hfit hsmall⟩
  intro v hv
  have hh := undamped_gap r _ hβ.le hfit hsmall v
  rw [fit, hv, norm_zero, zero_add, zero_add] at hh
  have hp : 0 ≤ β/2 * ‖v - -J.adjoint (D.dual r 0)‖^2 := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (mul_le_mul_iff_right₀ (show 0 < β/2 by positivity)).mp
  linarith

theorem positive_shift (hr : r ≠ 0) {β : ℝ} (hβ : 0 < β)
    (branch : ¬ (perp (D.basis.repr r) D.value = 0 ∧ β * ‖D.dual r 0‖ ≤ 1)) :
    ∃ (t : ℝ) (ht : 0 < t),
      (t = β * ‖r + J (step J ht r)‖) ∧
      (∀ y (hy : 0 < y), y = β * ‖r + J (step J hy r)‖ → y = t) ∧
      (β * Real.sqrt (perp (D.basis.repr r) D.value) ≤ t ∧ t ≤ β * ‖r‖) ∧
      IsMinOn (fun h ↦ ‖r + J h‖ + β / 2 * ‖h‖^2) univ (step J ht r) ∧
      ∀ v, IsMinOn (fun h ↦ ‖r + J h‖ + β / 2 * ‖h‖^2) univ v → v = step J ht r := by
  have br : 0 < perp (D.basis.repr r) D.value ∨ 1 < β^2 * moment (D.basis.repr r) D.value 2 0 := by
    by_cases hp : perp (D.basis.repr r) D.value = 0
    · right
      have hh : 1 < β * ‖D.dual r 0‖ := lt_of_not_ge (fun h ↦ branch ⟨hp,h⟩)
      rw [← D.dual_norm, ← mul_pow]
      nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) hh]
    · exact Or.inl (lt_of_le_of_ne perp_nonneg (Ne.symm hp))
  obtain ⟨t, ⟨ht, hθ⟩, hu⟩ := positive_root D.nonneg (D.coeff_nonzero r hr) hβ br
  have fixpt := (D.fixed_iff_theta r hβ ht hr).mpr hθ
  exact ⟨t, ht, fixpt, fun y hy hf ↦ hu y ⟨hy, (D.fixed_iff_theta r hβ hy hr).mp hf⟩,
    D.shift_bounds r hβ ht fixpt, positive_minimizer r hr ht fixpt⟩

end
end GaussNewtonJMLR.Spectral.Diagonalization
