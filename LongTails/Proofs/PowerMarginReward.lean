import LongTails.Proofs.PowerMarginPrivate
import LongTails.Proofs.PowerMarginCentered

namespace LongTails.Proofs.PowerMarginReward

open Finset Real PowerMarginRectangle PowerMarginFacets PowerMarginCentered PowerMarginPrivate
open LongTails.Algorithms.HeavyTailedEnergyProbe (initialVector)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)
open scoped RealInnerProductSpace

variable {k d : ℕ}

noncomputable def score (x : Frame k d) (i : Fin k) (z : Ball d) :=
  (d:ℝ)/16*(⟪target x+vec x.1 i,z.val⟫ - 1/8)

lemma terminal_bound (x : Frame k d) (i : Fin k) (z : Ball d) :
    ∑ θ, exp (score (rotate i θ x) i z) ≤ (Fintype.card (Fin d → Bool):ℝ) := by
  let v := (1/8:ℝ) • z.val
  let g (s : Fin d → Bool) := (d:ℝ)/2*(2*⟪initialVector s,v⟫-‖v‖^2)
  have he (s : Fin d → Bool) : ∑ θ, exp (g (twist θ s)) ≤ 2^d := by
    let e : Equiv.Perm (Fin d → Bool) :=
      ⟨fun θ => twist θ s,fun θ => twist θ s,by
        intro θ; funext j; simp only [twist]; cases θ j <;> cases s j <;> rfl,by
        intro θ; funext j; simp only [twist]; cases θ j <;> cases s j <;> rfl⟩
    exact (Equiv.sum_comp e (fun t => exp (g t))).trans_le (mgf v)
  have hh (θ) : exp (score (rotate i θ x) i z) ≤
      (1/2:ℝ)*exp (g (twist θ x.2))+(1/2:ℝ)*exp (g (twist θ (x.1 i))) := by
    apply le_trans _ (convexOn_exp.2 (Set.mem_univ (g (twist θ x.2)))
      (Set.mem_univ (g (twist θ (x.1 i)))) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    apply exp_le_exp.mpr
    have ht : ‖v‖ ≤ 1/8 := by
      rw [show v = (1/8:ℝ) • z.val from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) (mem_closedBall_zero_iff.mp z.property)
    simp only [score,(paired i θ x).1,inner_add_left,g,smul_eq_mul,
      show ∀ w : Point d, ⟪w,v⟫ = (1/8)*⟪w,z.val⟫ from fun _ => real_inner_smul_right _ _ _]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2)
      (Nat.cast_nonneg d)]
  apply le_trans (sum_le_sum fun θ _ => hh θ)
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [he x.2,he (x.1 i)]

noncomputable def income (x : Frame k d) (z : Ball d) := ∑ i, score x i z

lemma small (hd : 0 < d) (x : Frame k d) (z : Ball d) :
    |income x z| ≤ (d:ℝ)*k := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ : Fin k, (d:ℝ)) _ (by simp [mul_comm])
  apply sum_le_sum
  intro i _
  have ht : ‖target x+vec x.1 i‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    simp only [target,vec,initialVector_norm hd]; norm_num
  have hh := (abs_real_inner_le_norm (target x+vec x.1 i) z.val).trans
    (mul_le_mul ht (mem_closedBall_zero_iff.mp z.property) (norm_nonneg _) (by norm_num))
  rw [score,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ d/16)]
  have hv := (abs_sub _ (1/8:ℝ)).trans (add_le_add hh (le_refl _))
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/8)] at hv
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg d),Nat.cast_nonneg (α:=ℝ) d]

lemma full [NeZero k] (x : Frame k d) (z : Ball d) :
    (d:ℝ)/16*(k*(k*level x z.val) - ‖agg x.1‖ - k/8) ≤ income x z := by
  simp only [income,score,inner_add_left,← mul_sum,sum_sub_distrib,sum_add_distrib,
    ← sum_inner,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Nat.cast_smul_eq_nsmul ℝ k (target x),real_inner_smul_left]
  have hh := (abs_real_inner_le_norm (agg x.1) z.val).trans (mul_le_of_le_one_right
    (norm_nonneg _) (mem_closedBall_zero_iff.mp z.property))
  unfold agg at *
  linarith only [(abs_le.mp hh).1,mul_le_mul_of_nonneg_left (upper x z.val) (Nat.cast_nonneg k)]

end LongTails.Proofs.PowerMarginReward
