import LongTails.Proofs.SeparableLogisticIsotonic.PeriodFine
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodDiscard
namespace LogisticRenewal.Motif.Segments.Division
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal
variable {a:ℕ→ℝ} {T:ℕ} {b:ℝ} (D:Division a b T)
def base (r:Fin D.J) (i:ℕ):ℝ:=
  if i<D.k r then a (D.u r+i) else if i=D.k r then 3*D.F r else 1
def fee (r:Fin D.J):ℝ:=past a (D.u r) (1/b)
lemma initial (r:Fin D.J) (ap:∀i<T,1≤a i):
    (∑i∈Finset.range (D.k r),D.base r i)=D.F r ∧ (D.k r:ℝ)≤D.F r:=by
  have eq:(∑i∈Finset.range (D.k r),D.base r i)=D.F r:=by
    apply Finset.sum_congr rfl;intro i hi;simp [base,Finset.mem_range.mp hi]
  have le:=Finset.sum_le_sum (s:=Finset.range (D.k r)) (fun i hi=>ap (D.u r+i) (by have l:=D.index r.isLt;have k:=Finset.mem_range.mp hi;omega))
  exact ⟨eq,by simpa [total,F] using le⟩

lemma baseBounds {A c:ℝ} (r:Fin D.J) (pos:0<D.k r) (b1:1≤b) (ba:b≤A) (cn:0≤c)
    (bd:∀i<T,1≤a i ∧ a i≤A)
    (cert:∀j≤T,∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→∑i∈Finset.range j,contact (a i*v i)≤c):
    1≤D.F r ∧ D.F r≤c*b ∧ 0≤D.fee r ∧ D.fee r≤c ∧
    (∀i,1≤D.base r i ∧ D.base r i≤max b (3*D.F r)) ∧
    tests (D.base r) (fun i=>(D.base r i)^2) 0 (D.k r+1) (c-D.fee r):=by
  have idx:=D.index r.isLt
  have bp:=zero_lt_one.trans_le b1
  have ap i hi:=(bd i hi).1
  have fp:1≤D.F r:=(by exact_mod_cast pos: (1:ℝ)≤D.k r).trans (D.initial r ap).2
  have nn i hi:0≤a i ∧ a i≤A:=⟨zero_le_one.trans (ap i hi),(bd i hi).2⟩
  have localFee:=local_sum bp ba cn nn cert (s:=D.u r) (n:=D.k r) idx.le (fun i hi=>(D.small _ r.isLt i hi).le)
  have prior:=past_cap (U:=1/b) cn (cert (D.u r) (by omega))
  refine ⟨fp,localFee,prior.1,prior.2,?_,?_⟩
  · intro i;unfold base;split
    · rename_i hi;exact ⟨ap _ (by omega),(D.small _ r.isLt i hi).le.trans (le_max_left ..)⟩
    · split <;> constructor <;> first | linarith only [fp] | exact le_max_right .. | exact b1.trans (le_max_left ..)
  · intro j jb v vp vm
    have jle:j≤D.k r:=Nat.le_of_lt_succ jb
    have good:=past_fine (D.u r) j v bp ba (fun i hi=>nn i (by omega)) (fun i hi=>⟨(nn _ (by omega)).1,(D.small _ r.isLt i (by omega)).le⟩) vm (cert _ (by omega))
    apply le_trans _ good
    apply Finset.sum_le_sum;intro i hi
    have small:i<D.k r:=(Finset.mem_range.mp hi).trans_le jle
    simp only [Nat.zero_add,base,ite_eq_left small,value,contact];exact le_of_eq (by ring)

end
end LogisticRenewal.Motif.Segments.Division
