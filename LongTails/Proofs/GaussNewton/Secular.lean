import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace GaussNewtonJMLR.Secular
open Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι]

def moment (a d : ι → ℝ) (k : ℕ) (x : ℝ) : ℝ := ∑ i, a i ^ 2 / (d i + x) ^ k

def theta (a d : ι → ℝ) (x : ℝ) : ℝ := (Real.sqrt (moment a d 2 x))⁻¹

def slope (a d : ι → ℝ) (x : ℝ) : ℝ := moment a d 3 x / (Real.sqrt (moment a d 2 x)) ^ 3

def curvature (a d : ι → ℝ) (x : ℝ) : ℝ :=
  3 * (moment a d 3 x ^ 2 - moment a d 2 x * moment a d 4 x) /
    (Real.sqrt (moment a d 2 x)) ^ 5

theorem moment_pos {a d : ι → ℝ} {x : ℝ} (h : ∀ i, 0 < d i + x)
    (ha : ∃ i, a i ≠ 0) (k : ℕ) : 0 < moment a d k x := by
  obtain ⟨i, hi⟩ := ha
  exact Finset.sum_pos' (fun j _ ↦ div_nonneg (sq_nonneg _) (pow_pos (h j) _).le)
    ⟨i, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero hi) (pow_pos (h i) _)⟩

theorem moment_deriv (a d : ι → ℝ) (k : ℕ) {x : ℝ} (h : ∀ i, 0 < d i + x) :
    HasDerivAt (moment a d k) (-(k : ℝ) * moment a d (k+1) x) x := by
  unfold moment
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hp := ((hasDerivAt_id x).const_add (d i)).pow k
  convert (hasDerivAt_const x (a i ^ 2)).div hp (pow_ne_zero _ (h i).ne') using 1 <;> try rfl
  cases k with
  | zero => simp
  | succ k =>
    simp [pow_succ, Nat.cast_succ]
    field_simp [(h i).ne']
    ring

theorem moment_cauchy (a d : ι → ℝ) (x : ℝ) :
    moment a d 3 x ^ 2 ≤ moment a d 2 x * moment a d 4 x := by
  unfold moment
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _; positivity
  · intro i _; positivity
  · intro i _
    apply le_of_eq
    simp only [div_pow, div_mul_div_comm, ← pow_add, ← pow_mul]

theorem theta_deriv {a d : ι → ℝ} {x : ℝ} (h : ∀ i, 0 < d i + x) (ha : ∃ i, a i ≠ 0) :
    HasDerivAt (theta a d) (slope a d x) x := by
  have hp := moment_pos h ha 2
  have hs := (moment_deriv a d 2 h).sqrt hp.ne'
  convert hs.inv (Real.sqrt_pos.2 hp).ne' using 1 <;> try rfl
  unfold slope
  norm_num
  field_simp [(Real.sqrt_pos.2 hp).ne']

theorem slope_deriv {a d : ι → ℝ} {x : ℝ} (h : ∀ i, 0 < d i + x) (ha : ∃ i, a i ≠ 0) :
    HasDerivAt (slope a d) (curvature a d x) x := by
  have hp := moment_pos h ha 2
  have hq := (Real.sqrt_pos.2 hp).ne'
  have hs := (moment_deriv a d 2 h).sqrt hp.ne'
  convert (moment_deriv a d 3 h).div (hs.pow 3) (pow_ne_zero 3 hq) using 1 <;> try rfl
  unfold curvature
  norm_num
  field_simp [hq]
  have hsq := Real.sq_sqrt hp.le
  generalize Real.sqrt (moment a d 2 x) = y at hsq ⊢
  rw [← hsq]
  ring

theorem increasing_concave {a d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (ha : ∃ i, a i ≠ 0) :
    StrictMonoOn (theta a d) (Ioi 0) ∧ ConcaveOn ℝ (Ioi 0) (theta a d) := by
  have pos {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) (i : ι) := add_pos_of_nonneg_of_pos (hd i) hx
  have h₁ (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) := theta_deriv (pos hx) ha
  have h₂ (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) := slope_deriv (pos hx) ha
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun x hx ↦ (h₁ x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(h₁ x hx).deriv]
      exact div_pos (moment_pos (pos hx) ha 3) (pow_pos (Real.sqrt_pos.2 (moment_pos (pos hx) ha 2)) _)
  · apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi _) (f' := slope a d)
      (f'' := curvature a d)
    · exact fun x hx ↦ (h₁ x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (h₁ x (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx ↦ (h₂ x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (moment_cauchy a d x)))
        (pow_nonneg (Real.sqrt_nonneg _) _)

end
end GaussNewtonJMLR.Secular
