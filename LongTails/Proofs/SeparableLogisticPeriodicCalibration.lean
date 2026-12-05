import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticPeriodicCalibration

variable {ι κ:Type*}

abbrev Row (ι κ:Type*) (r:ℕ) := ι ⊕ (Fin r ⊕ κ)

noncomputable def change {r:ℕ} (a:Fin r→ℝ) (p:ℕ→ι→ℝ) (j:Fin r) (i:ι) := (p (j+1) i-p j i)/a j

noncomputable def cross {r:ℕ} (a:Fin r→ℝ) (p:ℕ→ι→ℝ) : Row ι κ r→Row ι κ r→ℝ
  | .inl i,.inr (.inl j) => change a p j i
  | .inr (.inl j),.inl i => change a p j i
  | _,_ => 0

lemma symmetric {r:ℕ} (a:Fin r→ℝ) (p:ℕ→ι→ℝ) (i j:Row ι κ r) :
    cross a p i j=cross a p j i := by
  rcases i with i|i <;> rcases j with j|j <;> first | rfl | cases i <;> rfl | cases j <;> rfl | cases i <;> cases j <;>rfl

lemma telescope {r m:ℕ} (d:ℕ→ℝ) (mr:m≤r) :
    (∑ j:Fin r,if (j:ℕ)<m then d (j+1)-d j else 0)=d m-d 0 := by
  induction r generalizing m with
  | zero => have mz:m=0:=by omega
            simp [mz]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases h:m≤r
    · simp only [Fin.val_castSucc,Fin.val_last,show ¬r<m by omega,ite_false,add_zero]
      exact ih h
    · have eq:m=r+1:=by omega
      subst m
      simp only [Fin.val_castSucc,Fin.val_last,Nat.lt_succ_self,ite_true]
      have exactr : (∑ j:Fin r,(d ((j:ℕ)+1)-d j))=d r-d 0 := by
        have old:=ih (m:=r) (le_refl r)
        simpa only [Fin.is_lt,ite_true] using old
      simp only [show ∀j:Fin r,(j:ℕ)<r+1 from fun j=>by omega,ite_true]
      linarith only [exactr]

lemma interpolation [Fintype ι] [Fintype κ] {r m:ℕ} (a:Fin r→ℝ) (p:ℕ→ι→ℝ) (ap:∀j,0<a j) (mr:m≤r)
    (P:Row ι κ r→ℝ) (past:∀j:Fin r,P (.inr (.inl j))=if (j:ℕ)<m then a j else 0) (i:ι) :
    p 0 i+(∑j,P j*cross a p j (.inl i))=p m i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [cross,mul_zero,Finset.sum_const_zero,zero_add,add_zero]
  have term (j:Fin r):P (.inr (.inl j))*change a p j i=if (j:ℕ)<m then p (j+1) i-p j i else 0 := by
    rw [past];split
    next _=>dsimp only [change];field_simp [(ap j).ne']
    next _=>ring
  simp_rw [term]
  rw [telescope (fun t=>p t i) mr];ring

lemma size {r:ℕ} (a:Fin r→ℝ) (p:ℕ→ι→ℝ) {A d:ℝ} (anz:0<A) (low:∀j,A≤a j) (dn:0≤d)
    (box:∀m i,|p m i|≤d) (i j:Row ι κ r) : |cross a p i j|≤2*d/A := by
  have cost (k:Fin r) (v:ι) : |change a p k v|≤2*d/A := by
    dsimp only [change];rw [abs_div,abs_of_pos (anz.trans_le (low k))]
    apply (div_le_div_of_nonneg_right ((abs_sub _ _).trans (show |p (k+1) v|+|p k v|≤2*d by linarith only [box (k+1) v,box k v])) (le_of_lt (anz.trans_le (low k)))).trans
    exact div_le_div_of_nonneg_left (by positivity) anz (low k)
  have zero: |(0:ℝ)|≤2*d/A:=by rw [abs_zero];positivity
  rcases i with i|(i|i) <;> rcases j with j|(j|j) <;> first | exact zero | exact cost _ _

end LongTails.Proofs.SeparableLogisticPeriodicCalibration
