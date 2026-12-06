import LongTails.Proofs.SeparableLogisticPairedClock.Index
open LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Proofs.SeparableLogisticPairedClock
namespace LongTails.Proofs.SeparableLogisticDimer
noncomputable section
variable {r:ℕ}

def rows (mate port:Fin r→Fin r) (c:ℝ) (i j:Fin r):ℝ:=
  (if i=j then 1+1/c else 0)-1/c-(if mate i=j then 1-(4*(r:ℝ)-1)/c else 0)-
    (if port i=j then r/c else 0)

lemma network (mate port:Fin r→Fin r)(M:Function.Involutive mate)(P:Function.Involutive port)
    (MN:∀i,mate i≠i)(PN:∀i,port i≠i){c:ℝ}(rp:1≤(r:ℝ))(size:8*(r:ℝ)≤c):
    Network (rows mate port c) (1/c) (2*(r:ℝ)/c) ∧
      (∀i,rows mate port c i (mate i)≤ -(1-4*(r:ℝ)/c)) ∧
      (∀i,rows mate port c i (port i)≤ -((r:ℝ)/c)):=by
  have cp:0<c:=by linarith
  have fee:0≤1-(4*(r:ℝ)-1)/c:=sub_nonneg.mpr ((div_le_one cp).mpr (by linarith))
  have d:0≤(r:ℝ)/c:=by positivity
  have cons (a:Fin r→Fin r)(ih:Function.Involutive a)(i j:Fin r): a i=j ↔ a j=i:=⟨fun h=>by rw [←h,ih],fun h=>by rw [←h,ih]⟩
  have diag i:rows mate port c i i=1:=by simp [rows,MN,PN]
  have off i j (ne:i≠j): rows mate port c i j≤ -(1/c):=by
    dsimp [rows]; rw [ite_eq_right ne];split_ifs <;> linarith only [fee,d]
  refine ⟨⟨?_,diag,?_,fun i j ne=>off i j ne.symm,?_,by positivity,by positivity⟩,?_,?_⟩
  · intro i j
    by_cases ij:i=j
    · subst j;rfl
    by_cases ab:mate i=j <;> by_cases bd:port i=j <;>
      simp [rows,ij,Ne.symm ij,ab,bd,←cons mate M i j,←cons port P i j]
  · intro i;simp only [rows,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  · intro i j;by_cases ne:i=j
    · subst j;rw [diag];norm_num
    · rw [abs_of_nonpos ((off i j ne).trans (neg_nonpos.mpr (by positivity)))]
      dsimp [rows];rw [ite_eq_right ne];split_ifs <;> field_simp <;> linarith only [rp,size]
  · intro i;dsimp [rows];rw [ite_eq_right (Ne.symm (MN i)),ite_eq_left rfl]
    split_ifs <;> field_simp <;> linarith only [rp]
  · intro i;dsimp [rows];rw [ite_eq_right (Ne.symm (PN i)),ite_eq_left rfl];split_ifs <;> linarith only [fee,show 0≤1/c by positivity]

def flip {k:ℕ} [NeZero k] : Fin k×Bool→Fin k×Bool
 | (i,false) => (i-1,true)
 | (i,true) => (i+1,false)

lemma flip_inv {k:ℕ} [NeZero k]:Function.Involutive (flip (k:=k)):=by rintro ⟨i,b⟩;cases b <;> simp [flip]

lemma flip_ne {k:ℕ} [NeZero k](v:Fin k×Bool):flip v≠v:=by rcases v with ⟨i,b⟩;cases b <;> simp [flip]

end
end LongTails.Proofs.SeparableLogisticDimer
