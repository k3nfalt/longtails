import LongTails.Proofs.PowerMarginPanelLength
import LongTails.Proofs.PowerMarginPanelRead

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Gram

variable [NeZero k] [NeZero d] (G : Grid k d)

lemma upper_unit : length k d * peak (unit G) G ≤ -(d:ℝ) + 2*deviation G := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have hq := length_pos (k:=k) (d:=d)
  have hd' := dpos G
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun j => ⟪embed j (unit G),G⟫)
  rw [peak,hi,embed_inner,unit,real_inner_smul_left,←mul_assoc]
  have he : length k d * -((length k d*(1+deviation G/d))⁻¹) =
      -((1+deviation G/d)⁻¹) := by field_simp
  rw [he,neg_mul,neg_le,le_inv_mul_iff₀ (by positivity)]
  have ht := (abs_le.mp (row_dev G i)).1
  have hv : (deviation G/d)*d = deviation G := div_mul_cancel₀ _ hd.ne'
  linarith only [ht,hv,show 0 ≤ (deviation G/d)*deviation G by positivity]

noncomputable def guess (k : ℕ) (x : Point d) := -(length k d) • x

lemma error_bound (x : Ball d) :
    ‖axis G - guess k x.val‖^2 ≤ 5*k*deviation G +
      2*k*length k d*(peak x.val G - peak (unit G) G) := by
  have hq := length_pos (k:=k) (d:=d)
  have hi (i : Fin k) : ⟪G i,x.val⟫ ≤ peak x.val G := by
    rw [real_inner_comm,←embed_inner]
    exact le_sup' (fun j => ⟪embed j x.val,G⟫) (mem_univ i)
  have ht := sum_le_sum (s:=univ) fun i _ => hi i
  rw [←sum_inner,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    show (∑ i, G i) = axis G from rfl] at ht
  have hu : ‖length k d • x.val‖^2 ≤ length k d ^ 2 := by
    rw [norm_smul,Real.norm_of_nonneg hq.le]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right hq.le (mem_closedBall_zero_iff.mp x.property)) _
  rw [guess,neg_smul,sub_neg_eq_add,norm_add_sq_real,real_inner_smul_right]
  linarith only [axis_sq G,hu,length_sq (k:=k) (d:=d),
    mul_le_mul_of_nonneg_left ht hq.le,
    mul_le_mul_of_nonneg_left (upper_unit G) (Nat.cast_nonneg (α:=ℝ) k)]

end Gram

end LongTails.Proofs.PowerMarginPanel
