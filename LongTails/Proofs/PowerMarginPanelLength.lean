import LongTails.Proofs.PowerMarginPanelDeviation

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Gram

noncomputable def length (k d : ℕ) := √(k*(d:ℝ))

lemma length_sq : length k d ^ 2 = (k:ℝ)*d :=
  sq_sqrt (by positivity)

lemma length_pos [NeZero k] [NeZero d] : 0 < length k d :=
  sqrt_pos_of_pos (mul_pos (by exact_mod_cast NeZero.pos k) (by exact_mod_cast NeZero.pos d))

variable [NeZero k]

lemma axis_sq (G : Grid k d) :
    ‖axis G‖^2 ≤ length k d^2 + k*deviation G := by
  have he (i) : ⟪axis G,G i⟫ ≤ d + deviation G := by
    linarith [(abs_le.mp (row_dev G i)).2]
  have hh := sum_le_sum (s:=univ) fun i _ => he i
  rw [←inner_sum,show (∑ i, G i) = axis G from rfl,real_inner_self_eq_norm_sq] at hh
  rw [length_sq]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add] using hh

lemma row_norm (G : Grid k d) (i : Fin k) (h : deviation G ≤ d) :
    ‖G i‖ ≤ 2*√d := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hh : edge G ≤ deviation G := le_mul_of_one_le_left (edge_pos G)
    (by linarith [one_le_sqrt.mpr hk])
  have ht := (self_bound G i).trans hh
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,sq_sqrt (Nat.cast_nonneg d)]
  linarith [(abs_le.mp ht).2,Nat.cast_nonneg (α:=ℝ) d]

end Gram

end LongTails.Proofs.PowerMarginPanel
open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Gram

variable [NeZero k] [NeZero d] (G : Grid k d)

noncomputable def unit (G : Grid k d) : Point d :=
  -((length k d*(1+deviation G/d))⁻¹) • axis G

lemma inside : unit G ∈ Ball d := by
  have h₁ := length_pos (k:=k) (d:=d)
  have h₂ := dpos G
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [mem_closedBall_zero_iff,unit,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity),mul_one,←sq_le_sq₀ (norm_nonneg _) (by positivity)]
  refine (axis_sq G).trans ?_
  rw [mul_pow,length_sq]
  have he : (d:ℝ)*(1+deviation G/d)^2 ≥ d + deviation G := by
    have ht := one_le_pow₀ (n:=1) (show 1 ≤ 1+deviation G/d by
      exact le_add_of_nonneg_right (by positivity))
    rw [pow_one] at ht
    have hy := mul_le_mul_of_nonneg_left (le_self_pow₀ ht (show 2 ≠ 0 by decide)) hd.le
    rwa [mul_add,mul_one,mul_div_cancel₀ _ hd.ne'] at hy
  simpa only [mul_add,←mul_assoc] using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) k)

end Gram

end LongTails.Proofs.PowerMarginPanel
