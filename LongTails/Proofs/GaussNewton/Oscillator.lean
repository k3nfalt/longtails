import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

open scoped BigOperators RealInnerProductSpace
open Finset Real
namespace GaussNewtonJMLR.Oscillator
noncomputable section
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

def shift {n : ℕ} (w : Fin n → ℝ) : Module.End ℝ (V n) where
  toFun x := WithLp.toLp 2 (Fin.cases 0 fun i ↦ w i * x i.castSucc)
  map_add' x y := by ext i; cases i using Fin.cases <;> simp [PiLp.add_apply, mul_add]
  map_smul' c x := by ext i; cases i using Fin.cases <;> simp [PiLp.smul_apply, mul_left_comm]

@[simp] theorem shift_zero {n} (w : Fin n → ℝ) (v : V n) : shift w v 0 = 0 := rfl

@[simp] theorem shift_succ {n} (w : Fin n → ℝ) (v : V n) (i : Fin n) :
    shift w v i.succ = w i * v i.castSucc := rfl

theorem shift_bound {n} {w : Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ i, |w i| ≤ K) (v : V n) :
    ‖shift w v‖ ≤ K * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_succ]
  simp only [shift_zero, zero_pow (by decide : 2 ≠ 0), zero_add, shift_succ, mul_pow]
  rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (by simpa using (sq_le_sq₀ (abs_nonneg (w i)) hK).mpr (hw i)) (sq_nonneg _)

theorem shift_nilpotent {n} (w : Fin n → ℝ) : shift w ^ (n+1) = 0 := by
  have cut (k : ℕ) (v : V n) (i : Fin (n+1)) (hi : i.val < k) : ((shift w ^ k) v) i = 0 := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rw [shift_succ, ih j.castSucc (by simpa using hi), mul_zero]
  apply LinearMap.ext
  intro v
  ext i
  exact cut (n+1) v i i.isLt

theorem inverse_bound {n} {w : Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ i, |w i| ≤ K) (x : V n) :
    ‖x‖ ≤ (∑ j ∈ range (n+1), K^j) * ‖x - shift w x‖ := by
  let B := shift w
  let y := x - B x
  have hp (j : ℕ) : ‖(B^j) y‖ ≤ K^j * ‖y‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ']
      exact (shift_bound hK hw _).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left ih hK)
  have he := congrArg (fun T : Module.End ℝ (V n) ↦ T x) (geom_sum_mul_neg B (n+1))
  rw [show B^(n+1) = 0 from shift_nilpotent w, sub_zero, Module.End.one_apply,
    Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply] at he
  calc
    ‖x‖ = ‖∑ j ∈ range (n+1), (B^j) y‖ := congrArg norm he.symm
    _ ≤ ∑ j ∈ range (n+1), ‖(B^j) y‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range (n+1), K^j * ‖y‖ := Finset.sum_le_sum fun j _ ↦ hp j
    _ = _ := by rw [Finset.sum_mul]

theorem trig_bound {n} (x v : V n) :
    ‖v‖ ≤ (∑ j ∈ range (n+1), π^j) *
      ‖v - shift (fun i : Fin n ↦ π * sin (π * x i.castSucc)) v‖ := by
  apply inverse_bound pi_pos.le
  intro i
  rw [abs_mul,abs_of_pos pi_pos]
  exact mul_le_of_le_one_right pi_pos.le (abs_sin_le_one _)

end
end GaussNewtonJMLR.Oscillator
