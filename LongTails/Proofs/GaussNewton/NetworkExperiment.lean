import Mathlib

open scoped BigOperators RealInnerProductSpace
open Finset Real
namespace GaussNewtonJMLR.NetworkExperiment
noncomputable section

abbrev Index (d h : ℕ) := (Fin h × Fin d) ⊕ Fin h ⊕ Fin h ⊕ Unit
abbrev P (d h : ℕ) := EuclideanSpace ℝ (Index d h)
abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)

theorem parameter_count (d h : ℕ) : Fintype.card (Index d h) = h*(d+2)+1 := by
  simp [Index]; ring

theorem tested_widths :
    Fintype.card (Index 10 4) = 49 ∧ Fintype.card (Index 10 48) = 577 := by
  norm_num [parameter_count]

def proj {d h} (i : Index d h) : P d h →L[ℝ] ℝ := PiLp.proj 2 _ i

def pre {d h} (a : Fin d → ℝ) (u : Fin h) : P d h →L[ℝ] ℝ :=
  (∑ l : Fin d, a l • proj (.inl (u,l))) + proj (.inr (.inl u))

def outputWeight {d h} (u : Fin h) : P d h →L[ℝ] ℝ := proj (.inr (.inr (.inl u)))
def outputBias (d h) : P d h →L[ℝ] ℝ := proj (.inr (.inr (.inr ())))

def row {d h} (a : Fin d → ℝ) (b : ℝ) (w : P d h) : ℝ :=
  (∑ u, outputWeight u w * tanh (pre a u w)) + outputBias d h w - b

def rowJac {d h} (a : Fin d → ℝ) (w : P d h) : P d h →L[ℝ] ℝ :=
  (∑ u : Fin h, (outputWeight u w • ((1-tanh (pre a u w)^2) • pre a u) +
    tanh (pre a u w) • outputWeight u)) + outputBias d h

theorem tanh_deriv (x : ℝ) : HasDerivAt tanh (1-tanh x^2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  convert h using 1
  · funext t; exact tanh_eq_sinh_div_cosh t
  · rw [tanh_eq_sinh_div_cosh]
    field_simp [(cosh_pos x).ne']

theorem row_deriv {d h} (a : Fin d → ℝ) (b : ℝ) (w : P d h) :
    HasFDerivAt (row a b) (rowJac a w) w := by
  apply HasFDerivAt.sub_const
  apply HasFDerivAt.add _ (outputBias d h).hasFDerivAt
  apply HasFDerivAt.fun_sum
  intro u _
  exact (outputWeight u).hasFDerivAt.mul
    ((tanh_deriv _).comp_hasFDerivAt w (pre a u).hasFDerivAt)

theorem rowJac_apply {d h} (a : Fin d → ℝ) (w v : P d h) :
    rowJac a w v =
      (∑ u : Fin h, ((w (.inr (.inr (.inl u))) * (1-tanh (pre a u w)^2)) *
          ((∑ l, a l * v (.inl (u,l))) + v (.inr (.inl u))) +
        tanh (pre a u w) * v (.inr (.inr (.inl u))))) + v (.inr (.inr (.inr ()))) := by
  simp [rowJac,outputWeight,outputBias,proj,pre,mul_assoc,mul_add]

def residual {m d h} (A : Fin m → Fin d → ℝ) (b : Fin m → ℝ) (w : P d h) : V m :=
  WithLp.toLp 2 (fun j ↦ row (A j) (b j) w)

def jac {m d h} (A : Fin m → Fin d → ℝ) (w : P d h) : P d h →L[ℝ] V m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j ↦ rowJac (A j) w))

theorem residual_deriv {m d h} (A : Fin m → Fin d → ℝ) (b : Fin m → ℝ) (w : P d h) :
    HasFDerivAt (residual A b) (jac A w) w := by
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp w (hasFDerivAt_pi.mpr (fun j ↦
    row_deriv (A j) (b j) w))

theorem adam_gradient {m d h} (A : Fin m → Fin d → ℝ) (b : Fin m → ℝ) (w : P d h) :
    HasGradientAt (fun z : P d h ↦ (1 / (2 * m : ℝ)) * ‖residual A b z‖^2)
      ((m:ℝ)⁻¹ • (jac A w).adjoint (residual A b w)) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert ((residual_deriv A b w).norm_sq.const_mul (1 / (2 * m : ℝ))) using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply,ContinuousLinearMap.adjoint_inner_left]
  ring

theorem rms_squared {m} (r : V m) :
    (‖r‖ / sqrt m)^2 = (∑ j, r j^2) / m := by
  rw [div_pow, EuclideanSpace.real_norm_sq_eq,Real.sq_sqrt (Nat.cast_nonneg _)]

end
end GaussNewtonJMLR.NetworkExperiment
