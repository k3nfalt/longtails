import LongTails.Proofs.OracleLowerBounds
import LongTails.Setups.UndampedGaussNewtonCycle
import LongTails.Algorithms.ScalarRegularizedGaussNewton
import LongTails.Proofs.Execution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

open MeasureTheory

namespace LongTails.Proofs.UndampedGaussNewtonCycle

open OracleTemplate LongTails.Setups.UndampedGaussNewtonCycle

noncomputable def baseResidual (x : ℝ) : ℝ := x + 2 * x / (1 + x ^ 2)

noncomputable def baseJacobian (x : ℝ) : ℝ := 1 + 2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2

noncomputable def baseSecond (x : ℝ) : ℝ := 4 * x * (x ^ 2 - 3) / (1 + x ^ 2) ^ 3

lemma denominator_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

lemma base_derivative (x : ℝ) : HasDerivAt baseResidual (baseJacobian x) x := by
  have hd := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)
  have hn := (hasDerivAt_id x).const_mul 2
  have h := (hasDerivAt_id x).add (hn.div hd (ne_of_gt (denominator_pos x)))
  convert h using 1
  · rfl
  · dsimp [baseJacobian]
    field_simp
    ring

lemma base_second_derivative (x : ℝ) : HasDerivAt baseJacobian (baseSecond x) x := by
  have hd := ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)).pow 2
  have hn := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).const_mul 2
  have h := (hasDerivAt_const x (1 : ℝ)).add
    (hn.div hd (pow_ne_zero 2 (ne_of_gt (denominator_pos x))))
  convert h using 1
  · rfl
  · dsimp [baseSecond]
    field_simp
    ring

lemma base_jacobian_lower (x : ℝ) : 3 / 4 ≤ baseJacobian x := by
  have hd := sq_pos_of_pos (denominator_pos x)
  have hs := sq_nonneg (x ^ 2 - 3)
  dsimp [baseJacobian]
  have h : -(1 / 4 : ℝ) ≤ 2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  linarith

lemma base_jacobian_upper (x : ℝ) : baseJacobian x ≤ 3 := by
  have hd := sq_pos_of_pos (denominator_pos x)
  dsimp [baseJacobian]
  have h : 2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2 ≤ 2 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  linarith

lemma base_second_bound (x : ℝ) : |baseSecond x| ≤ 6 := by
  have hd := denominator_pos x
  have hx : 2 * |x| ≤ 1 + x ^ 2 := by
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hnum : |x ^ 2 - 3| ≤ 3 * (1 + x ^ 2) := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg x]
  have hmul := mul_le_mul hx hnum (abs_nonneg (x ^ 2 - 3)) (by positivity)
  have hden : (1 + x ^ 2) ^ 2 ≤ (1 + x ^ 2) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (1 + x ^ 2))]
  dsimp [baseSecond]
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos hd 3)]
  norm_num
  apply (div_le_iff₀ (pow_pos hd 3)).mpr
  nlinarith

lemma base_jacobian_lipschitz (x y : ℝ) :
    |baseJacobian x - baseJacobian y| ≤ 6 * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (f := baseJacobian) (s := Set.univ) (C := 6)
    (fun z _ ↦ (base_second_derivative z).differentiableAt)
    (fun z _ ↦ by
      rw [(base_second_derivative z).deriv, Real.norm_eq_abs]
      exact base_second_bound z)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h


noncomputable def hardInstance : Instance :=
  ⟨fun x ↦ baseResidual (x + 1), fun x ↦ baseJacobian (x + 1)⟩

noncomputable def hardOracle : Oracle ℝ (ℝ × ℝ) where
  answer _ query _ := (hardInstance.residual query.2, hardInstance.jacobian query.2)

lemma hard_derivative (x : ℝ) :
    HasDerivAt hardInstance.residual (hardInstance.jacobian x) x := by
  have h := (base_derivative (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
  simpa only [hardInstance, Function.comp_def, id_eq, mul_one] using h

lemma hard_jacobian_lower (x : ℝ) : 3 / 4 ≤ hardInstance.jacobian x :=
  base_jacobian_lower (x + 1)

lemma hard_root : hardInstance.residual (-1) = 0 ∧ hardInstance.jacobian (-1) = 3 := by
  norm_num [hardInstance, baseResidual, baseJacobian]

lemma hard_cycle_values :
    hardInstance.residual 0 = 2 ∧ hardInstance.jacobian 0 = 1 ∧
      hardInstance.residual (-2) = -2 ∧ hardInstance.jacobian (-2) = 1 := by
  norm_num [hardInstance, baseResidual, baseJacobian]

lemma hard_admissible (ε : ℝ) : spec.admissible ε hardInstance hardOracle := by
  refine ⟨hard_derivative, ?_, ?_, ?_, ?_, ⟨-1, hard_root.1⟩, ?_, fun _ _ _ ↦ rfl⟩
  · intro x y
    simpa only [hardInstance, add_sub_add_right_eq_sub] using
      base_jacobian_lipschitz (x + 1) (y + 1)
  · intro x
    exact (hard_jacobian_lower x).trans (le_abs_self _)
  · intro x
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (hard_jacobian_lower x))]
    exact base_jacobian_upper (x + 1)
  · intro x
    have hj := hard_jacobian_lower x
    have hsq : (9 / 16 : ℝ) ≤ (hardInstance.jacobian x) ^ 2 := by nlinarith
    simpa only [sq_abs, mul_pow] using
      mul_le_mul_of_nonneg_right hsq (sq_nonneg (hardInstance.residual x))
  · rw [hard_cycle_values.1]
    norm_num

lemma undamped_method_allowed : UndampedAlgorithm
    (LongTails.Algorithms.ScalarRegularizedGaussNewton.method (fun _ _ _ ↦ 0)) := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  intro state reply
  simp only [LongTails.Algorithms.ScalarRegularizedGaussNewton.method, add_zero]

lemma execution_formula (A : Algorithm ℝ (ℝ × ℝ) ℝ) (hA : UndampedAlgorithm A)
    (K : ℕ) (seed : A.Seed) (oracleSeed : (k : ℕ) → hardOracle.Seed k) :
    execute hardOracle A (fun _ ↦ K) seed oracleSeed = (-1 : ℝ) ^ K - 1 := by
  let reply : ℝ → ℝ × ℝ := fun x ↦ (hardInstance.residual x, hardInstance.jacobian x)
  rw [execute_eq_of_answer_eq hardOracle reply (fun _ _ _ ↦ rfl), execute_iterate]
  have hgen : ∀ n, A.output ((fun state ↦ A.update state (reply (A.query state).2))^[n]
      (A.initial seed)) = (-1 : ℝ) ^ n - 1 := by
    intro n
    induction n with
    | zero => simpa using hA.1 seed
    | succ n ih =>
      rw [Function.iterate_succ_apply', hA.2.2, hA.2.1, ih]
      rcases neg_one_pow_eq_or ℝ n with hn | hn
      · norm_num [reply, hn, pow_succ, hard_cycle_values.1, hard_cycle_values.2.1]
      · norm_num [reply, hn, pow_succ, hard_cycle_values.2.2.1, hard_cycle_values.2.2.2]
  exact hgen K

lemma execution_cycle (A : Algorithm ℝ (ℝ × ℝ) ℝ) (hA : UndampedAlgorithm A)
    (K : ℕ) (seed : A.Seed) (oracleSeed : (k : ℕ) → hardOracle.Seed k) :
    execute hardOracle A (fun _ ↦ K) seed oracleSeed = 0 ∨
      execute hardOracle A (fun _ ↦ K) seed oracleSeed = -2 := by
  rw [execution_formula A hA K seed oracleSeed]
  rcases neg_one_pow_eq_or ℝ K with h | h
  · left
    norm_num [h]
  · right
    norm_num [h]

lemma execution_residual (A : Algorithm ℝ (ℝ × ℝ) ℝ) (hA : UndampedAlgorithm A)
    (K : ℕ) (seed : A.Seed) (oracleSeed : (k : ℕ) → hardOracle.Seed k) :
    |hardInstance.residual (execute hardOracle A (fun _ ↦ K) seed oracleSeed)| = 2 := by
  rcases execution_cycle A hA K seed oracleSeed with h | h
  · rw [h, hard_cycle_values.1]
    norm_num
  · rw [h, hard_cycle_values.2.2.1]
    norm_num

lemma fixed_no_finite_budget (ε : ℝ) (hε : spec.valid ε) (K : ℕ) :
    LowerBound (fixedSpec ε) (fun _ _ ↦ K) := by
  rintro ⟨make, hmake, hallowed⟩
  have hs := hmake () hε hardInstance hardOracle (hard_admissible ε)
  have ha := hallowed () hε
  change ∀ᵐ ω ∂(((make ε).law : Measure _).prod (hardOracle.law : Measure _)),
    |hardInstance.residual (execute hardOracle (make ε) (fun _ ↦ K) ω.1 ω.2)| ≤ ε at hs
  obtain ⟨ω, hω⟩ := hs.exists
  erw [execution_residual (make ε) ha K ω.1 ω.2] at hω
  exact (not_le_of_gt hε.2) hω

lemma no_finite_budget (K : ℕ) : LowerBound spec (fun _ _ ↦ K) := by
  intro h
  have hp : spec.valid 1 := by
    change 0 < (1:ℝ) ∧ (1:ℝ) < 2
    norm_num
  have hf : Convergence (fixedSpec 1) (fun _ _ ↦ K) :=
    convergence_fixed (S := spec) (budget := fun _ _ ↦ K) 1 h
  exact fixed_no_finite_budget 1 hp K hf

end LongTails.Proofs.UndampedGaussNewtonCycle
