import LongTails.Proofs.SeparableLogisticMixedRows
import LongTails.Proofs.SeparableLogisticShadow

namespace LongTails.Proofs.SeparableLogisticMixedWalk

open SeparableLogisticMixedEpoch SeparableLogisticMixedRows

def scores (f : Frame) (p : State) : Fin 3 → ℝ := ![p.x,f.score₂ p,f.score₃ p]

def amounts (x y z : ℝ) : Fin 3 → ℝ := ![x,y,z]

lemma scores_add (f : Frame) (p : State) (x y z : ℝ) (i : Fin 3) :
    scores f (f.advance p x y z) i =
      scores f p i+∑ j,amounts x y z j*gram f j i := by
  obtain ⟨a,b,c⟩ := f.observed p x y z
  fin_cases i
  · change (f.advance p x y z).x=_
    simp [scores,amounts,gram,Fin.sum_univ_three,a];ring
  · change f.score₂ (f.advance p x y z)=_
    simp [scores,amounts,gram,Fin.sum_univ_three,b];ring
  · change f.score₃ (f.advance p x y z)=_
    simp [scores,amounts,gram,Fin.sum_univ_three,c];ring

noncomputable def sigmoidAt (B : ℝ) (x : Fin 3→ℝ) (i : Fin 3) := Real.sigmoid (-(B*x i))

noncomputable def exactStep (f : Frame) (B : ℝ) (x : Fin 3→ℝ) (i : Fin 3) :=
  x i+∑ j,sigmoidAt B x j*gram f j i

lemma cold_tail {B d x : ℝ} (hB : 0≤B) (hd : d≤x) :
    |Real.sigmoid (-(B*x))-0| ≤ Real.exp (-(B*d)) := by
  rw [sub_zero,abs_of_nonneg (Real.sigmoid_nonneg _)]
  apply le_trans _ (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd hB)))
  rw [Real.sigmoid_def,neg_neg,inv_eq_one_div,div_le_iff₀ (by positivity),mul_add,mul_one,←Real.exp_add]
  simp only [neg_add_cancel,Real.exp_zero]
  linarith only [Real.exp_pos (-(B*x))]

end LongTails.Proofs.SeparableLogisticMixedWalk
