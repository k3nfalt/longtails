module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section

open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeBlocks

noncomputable section

abbrev D (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Space (n m : ℕ) := PiLp 2 (fun _ : Fin n => D m)

variable {n m : ℕ} {δ : ℝ}

def shrink (t a : ℝ) := max (a - t) 0 - max (-a - t) 0

lemma shrink_err {t : ℝ} (ht : 0 ≤ t) (a : ℝ) : |shrink t a - a| ≤ t := by
  unfold shrink
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma shrink_zero {t a : ℝ} (h : |a| ≤ t) : shrink t a = 0 := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  unfold shrink
  rw [max_eq_right (by linarith : a - t ≤ 0), max_eq_right (by linarith : -a - t ≤ 0), sub_self]

lemma shrink_lip (t s a b : ℝ) :
    |shrink t a - shrink s b| ≤ 2 * (|a - b| + |t - s|) := by
  have hh : ∀ x y : ℝ, |max x 0 - max y 0| ≤ |x - y| := by
    intro x y
    have := le_abs_self (x - y)
    have := neg_le_abs (x - y)
    rw [abs_le]
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  unfold shrink
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  have h₁ := hh (a - t) (b - s)
  have h₂ := hh (-a - t) (-b - s)
  have he : -a - t - (-b - s) = -(a - b) - (t - s) := by ring
  rw [he] at h₂
  have he' : a - t - (b - s) = (a - b) - (t - s) := by ring
  rw [he'] at h₁
  have h₃ := abs_sub (-(a - b)) (t - s)
  rw [abs_neg] at h₃
  linarith [abs_sub (a - b) (t - s)]

def liftVec (v : Fin n → D m) : D n →ₗ[ℝ] Space n m where
  toFun x := WithLp.toLp 2 fun i => x i • v i
  map_add' x y := by ext i; simp [add_smul]
  map_smul' t x := by ext i; simp [mul_smul]

def project (v : Fin n → D m) : Space n m →ₗ[ℝ] D n where
  toFun x := WithLp.toLp 2 fun i => ⟪v i, x i⟫
  map_add' x y := by ext i; simp [inner_add_right]
  map_smul' t x := by ext i; simp [real_inner_smul_right]

def perp (v : Fin n → D m) : Module.End ℝ (Space n m) :=
  LinearMap.id - (liftVec v).comp (project v)

def soft (v : Fin n → D m) (δ : ℝ) (x : Space n m) : D n :=
  WithLp.toLp 2 fun i => shrink (δ * ‖perp v x i‖) (project v x i)

variable (v : Fin n → D m) (hv : ∀ i, ‖v i‖ = 1)

@[simp] lemma lift_apply (x : D n) (i : Fin n) : liftVec v x i = x i • v i := rfl
@[simp] lemma project_apply (x : Space n m) (i : Fin n) :
    project v x i = ⟪v i, x i⟫ := rfl
lemma perp_apply (x : Space n m) : perp v x = x - liftVec v (project v x) := rfl

lemma adjoint (x : D n) (y : Space n m) : ⟪liftVec v x, y⟫ = ⟪x, project v y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lift_apply, real_inner_smul_left, project_apply, Real.inner_apply, mul_comm]

include hv

lemma retract (x : D n) : project v (liftVec v x) = x := by
  ext i
  simp [real_inner_smul_right, hv]

lemma lift_norm (x : D n) : ‖liftVec v x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, adjoint, retract v hv, real_inner_self_eq_norm_sq]

lemma orth (x : D n) (y : Space n m) : ⟪liftVec v x, perp v y⟫ = 0 := by
  rw [adjoint, perp_apply, map_sub, retract v hv, sub_self, inner_zero_right]

lemma split_norm (x : D n) (y : Space n m) (a : ℝ) :
    ‖liftVec v x + a • perp v y‖ ^ 2 = ‖x‖ ^ 2 + (a * ‖perp v y‖) ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, orth v hv, lift_norm v hv, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma decompose (x : Space n m) :
    ‖x‖ ^ 2 = ‖project v x‖ ^ 2 + ‖perp v x‖ ^ 2 := by
  have h := split_norm v hv (project v x) x 1
  have he : liftVec v (project v x) + perp v x = x := by rw [perp_apply]; abel
  simpa only [one_smul, one_mul, he] using h

lemma project_bound (x : Space n m) : ‖project v x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [decompose v hv x]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma perp_bound (x : Space n m) : ‖perp v x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [decompose v hv x]
  exact le_add_of_nonneg_left (sq_nonneg _)

omit hv in
lemma soft_error (hδ : 0 ≤ δ) (x : Space n m) :
    ‖soft v δ x - project v x‖ ≤ δ * ‖perp v x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (shrink_err
    (mul_nonneg hδ (norm_nonneg (perp v x i))) (project v x i)) _

lemma soft_zero (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (x : Space n m) (i : Fin n)
    (hi : |⟪v i, x i⟫| ≤ δ / 2 * ‖x i‖) : soft v δ x i = 0 := by
  apply shrink_zero
  have he : x i = perp v x i + (project v x i) • v i := by
    change x i = (x i - project v x i • v i) + project v x i • v i
    abel
  have h := norm_add_le (perp v x i) (project v x i • v i)
  rw [← he, norm_smul, hv i, mul_one, Real.norm_eq_abs] at h
  change |project v x i| ≤ δ / 2 * ‖x i‖ at hi
  nlinarith [norm_nonneg (x i), mul_le_mul_of_nonneg_left h hδ,
    mul_le_of_le_one_left (abs_nonneg (project v x i)) hδ1]

lemma soft_lip (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (x y : Space n m) :
    ‖soft v δ x - soft v δ y‖ ≤ 4 * ‖x - y‖ := by
  have hc : ∀ i, |soft v δ x i - soft v δ y i| ^ 2 ≤
      8 * (project v (x - y) i ^ 2 + ‖perp v (x - y) i‖ ^ 2) := by
    intro i
    have h := shrink_lip (δ * ‖perp v x i‖) (δ * ‖perp v y i‖)
      (project v x i) (project v y i)
    rw [← mul_sub, abs_mul, abs_of_nonneg hδ] at h
    have hh := (mul_le_of_le_one_left (abs_nonneg (‖perp v x i‖ - ‖perp v y i‖))
      hδ1).trans (abs_norm_sub_norm_le (perp v x i) (perp v y i))
    have hh' : |soft v δ x i - soft v δ y i| ≤
        2 * (|project v (x - y) i| + ‖perp v (x - y) i‖) := by
      rw [map_sub, map_sub, PiLp.sub_apply, PiLp.sub_apply]
      exact h.trans (by linarith)
    refine (pow_le_pow_left₀ (abs_nonneg _) hh' 2).trans ?_
    rw [← sq_abs (project v (x - y) i)]
    nlinarith [sq_nonneg (|project v (x - y) i| - ‖perp v (x - y) i‖)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow]
  calc
    _ ≤ ∑ i, 8 * (project v (x - y) i ^ 2 + ‖perp v (x - y) i‖ ^ 2) := by
      exact Finset.sum_le_sum fun i _ => by simpa only [sq_abs, PiLp.sub_apply] using hc i
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq,
        ← PiLp.norm_sq_eq_of_L2, ← decompose v hv]
      nlinarith [sq_nonneg ‖x - y‖]

end

end LongTails.Proofs.RelativeBlocks
