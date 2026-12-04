import LongTails.Proofs.SeparableLogisticTrajectory
import Mathlib.Tactic

namespace LogisticRenewal.Information
noncomputable section
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

def jump (w : ℕ→E) (j : ℕ) : E := w (j+1)-w j

lemma work_block (w : ℕ→E) (z : E) (s l : ℕ) :
    ∑ j ∈ Finset.range l, ⟪z-(2:ℝ) • w (s+j),jump w (s+j)⟫=
    ⟪z,w (s+l)-w s⟫+‖w s‖^2-‖w (s+l)‖^2+∑ j ∈ Finset.range l,‖jump w (s+j)‖^2 := by
  induction l with
  | zero=>simp
  | succ l ih=>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,Nat.add_succ]
    have e : w (s+l+1)=w (s+l)+jump w (s+l) := by unfold jump;abel
    have v : w (s+l+1)-w s=(w (s+l)-w s)+jump w (s+l) := by rw [e];abel
    rw [v,inner_add_right,e,norm_add_sq_real,inner_sub_left,real_inner_smul_left]
    ring

lemma symmetric (w : ℕ→E) (s l : ℕ) :
    ∑ j ∈ Finset.range l,⟪w (s+l)+w s-(2:ℝ) • w (s+j),jump w (s+j)⟫=
    ∑ j ∈ Finset.range l, ‖jump w (s+j)‖^2 := by
  rw [work_block,inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm (w s) (w (s+l))]
  ring

def odds (x : ι→E) (B : ℝ) (t : ℕ) (i : ι) := Real.exp (-(B*⟪point x B t,x i⟫))

lemma jump_sum (x : ι→E) (B : ℝ) (j : ℕ) :
    jump (point x B) j=∑ i,weight x B j i • x i := by
  unfold jump
  change (point x B j+_)-point x B j=_
  abel

lemma odds_weight (x : ι→E) (B : ℝ) (j : ℕ) (i : ι) :
    weight x B j i=odds x B j i/(1+odds x B j i) := by
  unfold weight odds
  rw [Real.sigmoid_def,neg_neg,Real.exp_neg]
  have p := Real.exp_pos (B*⟪point x B j,x i⟫)
  field_simp
  ring

lemma penalty (x : ι→E) (B : ℝ) (j : ℕ) (i : ι) :
    Real.log (odds x B j i/weight x B j i) = -Real.log (1-weight x B j i) := by
  rw [odds_weight]
  have hp : 0<odds x B j i := Real.exp_pos _
  have a : 1-odds x B j i/(1+odds x B j i)=(1+odds x B j i)⁻¹ := by field_simp; ring
  rw [a,Real.log_inv,neg_neg,div_div_eq_mul_div, mul_div_cancel_left₀ _ hp.ne']

lemma row_identity (x : ι→E) (B : ℝ) (a t j : ℕ) :
    ∑ i, weight x B j i*(Real.log (weight x B j i / odds x B a i)+
      Real.log (weight x B j i / odds x B t i)+2*Real.log (odds x B j i / weight x B j i)) =
    B*⟪point x B t+point x B a-(2:ℝ) • point x B j,jump (point x B) j⟫ := by
  rw [jump_sum,inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have wp : 0<weight x B j i := Real.sigmoid_pos _
  have op (v : ℕ) : 0<odds x B v i := Real.exp_pos _
  rw [Real.log_div wp.ne' (op a).ne',Real.log_div wp.ne' (op t).ne',Real.log_div (op j).ne' wp.ne']
  simp only [odds,Real.log_exp,real_inner_smul_right,inner_sub_left,inner_add_left,real_inner_smul_left]
  ring

theorem exact (x : ι→E) (B : ℝ) (a l : ℕ) :
    ∑ j ∈ Finset.range l, ∑ i, weight x B (a+j) i*(Real.log (weight x B (a+j) i / odds x B a i)+
      Real.log (weight x B (a+j) i / odds x B (a+l) i)-2*Real.log (1-weight x B (a+j) i)) =
    B * ∑ j ∈ Finset.range l, ‖jump (point x B) (a+j)‖^2 := by
  calc
    _ = ∑ j ∈ Finset.range l,B*⟪point x B (a+l)+point x B a-(2:ℝ) • point x B (a+j),jump (point x B) (a+j)⟫ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [←row_identity]
      apply Finset.sum_congr rfl
      intro i _
      rw [penalty]; ring
    _ = _ := by
      rw [←Finset.mul_sum,symmetric]

end
end LogisticRenewal.Information
